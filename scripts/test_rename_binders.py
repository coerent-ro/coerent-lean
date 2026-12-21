# ABOUTME: Tests parameter and constructor_argument renaming in rename_lean.py with real Lean elaboration.
# ABOUTME: Covers shadowing, named calls and patterns, defaults, terms/types mapping, and numeric-change failure.
import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts import rename_lean  # noqa: E402


# Small Lean helper that elaborates a temporary `.lean` file and emits the same
# declaration fields that `scripts/export_lean_types.lean` exports (`kind`, `module`,
# `type_pp`, `used_consts`, `binders`, `is_struct_ctor`, `value`, `value_layout`,
# `value_consts`, `value_strings`, `value_numbers`).
EXPORT_TEMP_HARNESS = r"""
import Lean
open Lean Meta Elab

def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

def levelStr (params : List Name) : Level → String
  | .zero => "0"
  | .succ u => "s" ++ levelStr params u
  | .max u v => "max(" ++ levelStr params u ++ "," ++ levelStr params v ++ ")"
  | .imax u v => "imax(" ++ levelStr params u ++ "," ++ levelStr params v ++ ")"
  | .param n => "u" ++ toString (params.idxOf n)
  | .mvar _ => unreachable!

def stableName (n : Name) : String := n.eraseMacroScopes.toString

def fingerprint (params : List Name) (e : Expr) (out : String) : String :=
  match e with
  | .bvar i => out ++ " #" ++ toString i
  | .sort u => out ++ " sort:" ++ levelStr params u
  | .const n us =>
    let s := out ++ " @" ++ (Json.str (stableName n)).compress
    if us.isEmpty then s else s ++ ".{" ++ String.intercalate "," (us.map (levelStr params)) ++ "}"
  | .app f a => fingerprint params a (fingerprint params f (out ++ " app"))
  | .forallE _ d b bi => fingerprint params b (fingerprint params d (out ++ " forall:" ++ binderKind bi))
  | .lam _ d b bi => fingerprint params b (fingerprint params d (out ++ " lambda:" ++ binderKind bi))
  | .letE _ t v b _ => fingerprint params b (fingerprint params v (fingerprint params t (out ++ " let")))
  | .lit (.natVal n) => out ++ " " ++ toString n
  | .lit (.strVal s) => out ++ " " ++ (Json.str s).compress
  | .proj n i b => fingerprint params b (out ++ " proj:" ++ toString i ++ " @" ++ (Json.str (stableName n)).compress)
  | .mdata _ b => fingerprint params b out
  | .fvar _ | .mvar _ => unreachable!

structure BodyShape where
  hash : UInt64
  layout : UInt64
  consts : Array Name
  strings : Array String
  numbers : Array Nat

def bodyShape (params : List Name) (e : Expr) : CoreM BodyShape := do
  let e := e.instantiateLevelParams params (params.mapIdx fun i _ => Level.param (.num `u i))
  let number (n : Name) : StateT (Std.HashMap Name Nat × Array Name × Array String) CoreM Name := do
    let (seen, order, strings) ← get
    match seen[n]? with
    | some i => return .num `c i
    | none =>
      set (seen.insert n order.size, order.push n, strings)
      return .num `c order.size
  let (shaped, (_, order, strings)) ← (Core.transform e (post := fun e => do
    match e with
    | .const n us => return .done (.const (← number n) us)
    | .proj n i b => return .done (.proj (← number n) i b)
    | .lit (.strVal s) =>
      let (seen, order, strings) ← get
      set (seen, order, strings.push s)
      return .done (.const (.num `s strings.size) [])
    | _ => return .done e)).run ({}, #[], #[])
  let (blank, numbers) ← (Core.transform shaped (post := fun e => do
    match e with
    | .lit (.natVal n) =>
      modify (·.push n)
      return .done (.const `n [])
    | _ => return .done e) : StateT (Array Nat) CoreM Expr).run #[]
  return { hash := shaped.hash, layout := blank.hash, consts := order, strings, numbers }

def declKindOf (env : Environment) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo d =>
    if isInstanceCore env ci.name then "instance"
    else if (env.getProjectionFnInfo? ci.name).isSome then "field"
    else if d.hints.isAbbrev then "abbrev" else "def"
  | .inductInfo _ => if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

def topBinders (e : Expr) : List String :=
  match e with
  | .forallE n _ b _ => n.eraseMacroScopes.toString :: topBinders b
  | _ => []

partial def describeType (e : Expr) : MetaM String := do
  if ← isProp e then return "Proof"
  if e.isForall then return "Function"
  let n := e.getAppFn.constName?.getD .anonymous
  if n == ``optParam || n == ``autoParam then return ← describeType e.getAppArgs[0]!
  let args ← e.getAppArgs.mapM describeType
  return if args.isEmpty then n.toString else n.toString ++ "[" ++ String.intercalate "," args.toList ++ "]"

def inspectSig (e : Expr) : MetaM Json := do
  forallTelescope e fun xs ret => do
    let mut fields := #[]
    let mut defaults := #[]
    for x in xs do
      let info ← x.fvarId!.getDecl
      if info.type.isAppOf ``optParam then
        let term ← ppExpr info.type.getAppArgs[1]!
        defaults := defaults.push (info.userName.eraseMacroScopes.toString, toJson term.pretty)
      fields := fields.push (toJson (info.userName.eraseMacroScopes.toString, ← describeType info.type))
    let sig := [("args", Json.arr fields), ("out", toJson (← describeType ret))]
    return Json.mkObj (if defaults.isEmpty then sig else ("defaults", Json.mkObj defaults.toList) :: sig)

def runExport : IO Unit := do
  unsafe enableInitializersExecution
  let some srcPath ← IO.getEnv "TEST_LEAN_SRC" | throw <| IO.userError "missing TEST_LEAN_SRC"
  let contents ← IO.FS.readFile srcPath
  let inputCtx := Parser.mkInputContext contents srcPath
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let commandState := Command.mkState env messages {}
  let s ← IO.processCommands inputCtx parserState commandState
  let errors := s.commandState.messages.toList.filter (·.severity == .error)
  if !errors.isEmpty then
    let mut lines := #[]
    for msg in errors do lines := lines.push (← msg.toString)
    throw <| IO.userError (String.intercalate "\n" lines.toList)
  let env := s.commandState.env
  let stdout ← IO.FS.Handle.mk "/dev/stdout" .append
  let ctx : Core.Context := { fileName := srcPath, fileMap := inputCtx.fileMap }
  let state : Core.State := { env := env }
  let (_, _) ← (Meta.MetaM.run' do
    for (n, ci) in env.constants.map₂.toList do
      let name := privateToUserName n
      unless (`RoFiscal).isPrefixOf name do continue
      let dk := declKindOf env ci
      let mut used := ci.type.getUsedConstantsAsSet
      if let some body := ci.value? (allowOpaque := true) then
        used := used ++ body.getUsedConstantsAsSet
      let deps := used.toArray.filter fun d => (`RoFiscal).isPrefixOf (privateToUserName d)
      let ty := fingerprint ci.levelParams ci.type ("universes:" ++ toString ci.numLevelParams)
      let mut fields : List (String × Json) := [
        ("name", toJson (stableName name)),
        ("kind", toJson dk),
        ("module", toJson "RoFiscal.BinderTest"),
        ("type_pp", toJson ty),
        ("used_consts", toJson ((deps.map stableName).qsort (· < ·)))
      ]
      if n != name then fields := ("kernel_name", toJson (stableName n)) :: fields
      match ci with
      | .ctorInfo c =>
        fields := ("binders", toJson ((topBinders ci.type).drop c.numParams)) :: fields
        if isStructure env c.induct then
          fields := ("is_struct_ctor", toJson true) :: fields
        fields := ("sig", ← inspectSig ci.type) :: fields
      | .defnInfo d =>
        if dk == "def" || dk == "abbrev" || dk == "instance" || dk == "opaque" then
          fields := ("binders", toJson (topBinders ci.type)) :: fields
          fields := ("sig", ← inspectSig ci.type) :: fields
        let shape ← bodyShape ci.levelParams d.value
        fields := ("value", toJson (toString shape.hash)) :: ("value_layout", toJson (toString shape.layout))
          :: ("value_consts", toJson (shape.consts.map stableName)) :: ("value_strings", toJson shape.strings)
          :: ("value_numbers", toJson shape.numbers) :: fields
      | _ => pure ()
      stdout.putStrLn (Json.mkObj fields).compress
  ).toIO ctx state
  stdout.flush

#eval runExport
"""


def compile_and_export(lean_path: Path, harness_path: Path) -> tuple[dict, dict]:
    """Elaborates `lean_path` with Lean 4 and returns (declarations, signatures_by_name)."""
    env = {**dict(**__import__("os").environ), "TEST_LEAN_SRC": str(lean_path)}
    proc = subprocess.run(
        ["lake", "env", "lean", str(harness_path)],
        cwd=rename_lean.LEAN,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        raise AssertionError(f"Lean elaboration failed for {lean_path}:\n{proc.stderr}\n{proc.stdout}")
    decls = {}
    sigs = {}
    for line in proc.stdout.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        key = row.pop("kernel_name", row["name"])
        user = row.pop("name")
        if "sig" in row:
            sigs[user] = row.pop("sig")
        decls[key] = row
    return decls, sigs


def apply_binder_plan(
    lean_path: Path,
    decls: dict,
    names: rename_lean.Names,
    *,
    extra_files=None,
    positions=None,
    const_files=None,
    pre_edits=None,
):
    """Runs problems + production plan_binders + plan_json/write_plan on temporary files."""
    world = rename_lean.World(names, decls)
    world.module_files = {"RoFiscal.BinderTest": lean_path}
    faults = list(rename_lean.problems(names, world))
    if faults:
        return world, None, faults
    plan = rename_lean.Plan()
    for path, span, replacement in pre_edits or ():
        plan.edits[path][span] = replacement
    rename_lean.plan_binders(names, world, plan, const_files or {})
    if positions is not None:
        world.public = rename_lean.public_names(positions, names)
    for extra in extra_files or ():
        extra_text = extra.read_text(encoding="utf-8")
        rename_lean.plan_json(extra, extra.name, extra_text, world, plan, "catalog table")
    if not plan.hits:
        rename_lean.write_plan(plan)
    return world, plan, faults


def build_snapshot(decls: dict, sigs: dict, *, rule_names=(), ctor_types=(), terms=None, defaults=None, positions=None):
    """Builds a minimal rename_lean snapshot dict from real compiled Lean declarations and signatures."""
    def_users = {
        rename_lean.user_name(kernel)
        for kernel, row in decls.items()
        if row["kind"] in ("def", "abbrev", "opaque")
    }
    nodes = {}
    for kernel, row in decls.items():
        if row["kind"] in ("def", "abbrev", "opaque", "structure", "inductive", "theorem"):
            user = rename_lean.user_name(kernel)
            if ".match_" in user or ".noConfusion" in user or user.endswith((".rec", ".recOn", ".casesOn", ".ctorIdx", ".ctorElim", ".ctorElimType", ".below", ".brecOn")):
                continue
            # Lean lifts `where` helpers under `<enclosing_def>.<helper>`, which proof_layer() does not emit.
            if user.rpartition(".")[0] in def_users:
                continue
            nodes[f"{row['module']}:{user}"] = [row["kind"], row["module"], user]
    rules_sigs = []
    for r in sorted(rule_names):
        sig = sigs[r]
        rules_sigs.append(["rule", r, sig["args"], sorted([k, v] for k, v in sig.get("defaults", {}).items()), sig["out"]])
    ctor_sigs = []
    for type_name, ctor_list in sorted(ctor_types):
        for ctor_name in sorted(ctor_list):
            ctor_sigs.append(["ctor", type_name, ctor_name, sigs[ctor_name]["args"]])
    catalog = {
        "entries.tsv": sorted(rule_names),
        "exports.tsv": [],
        "terms.json": sorted(terms or []),
        "defaults.json": sorted(defaults or []),
        "types.json": [],
        "types.json:modules": [[r, "RoFiscal.BinderTest"] for r in sorted(rule_names)],
        "types.json:signatures": rules_sigs + ctor_sigs,
        "dependencies.tsv": [],
    }
    return {
        "version": 7,
        "declarations": decls,
        "graph": {"nodes": nodes, "edges": []},
        "mutants": {},
        "catalog": catalog,
        "public": positions or [],
    }


class TestRenameBinders(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmpdir = tempfile.TemporaryDirectory()
        cls.tmp = Path(cls._tmpdir.name)
        cls.harness = cls.tmp / "export_temp.lean"
        cls.harness.write_text(EXPORT_TEMP_HARNESS, encoding="utf-8")

    @classmethod
    def tearDownClass(cls):
        cls._tmpdir.cleanup()

    def test_function_parameter_rename_respects_shadowing_and_named_calls(self):
        src = """import Init
namespace RoFiscal.BinderTest

structure Box where
  x : Nat
  tag : Nat

def evalFoo (x : Nat) (k : Nat := x + 1) : Nat :=
  let a := x + k
  let box : Box := { x, tag := 7 }
  let x := x + 2
  let b := x + 3
  let c := (fun x => x + 4) 5
  let d := match (some 9) with | some x => x | none => 0
  a + box.x + box.tag + b + c + d + helper
where
  helper := x + 10

def evalOther (x : Nat) : Nat := x + 100

def caller : Nat :=
  evalFoo (x := 10) + (evalFoo (k := 5)) 20 + evalOther (x := 3)

theorem caller_ok : evalFoo (x := 10) = 10 + 11 + 10 + 7 + 15 + 9 + 9 + 20 := by
  decide

end RoFiscal.BinderTest
"""
        lean_path = self.tmp / "param_shadow.lean"
        lean_path.write_text(src, encoding="utf-8")
        decls_before, sigs_before = compile_and_export(lean_path, self.harness)
        names = rename_lean.Names([
            rename_lean.Row("parameter", "RoFiscal.BinderTest.evalFoo.x", "grossIncome"),
        ])
        snap_before = build_snapshot(
            decls_before,
            sigs_before,
            rule_names=("RoFiscal.BinderTest.evalFoo",),
        )
        _, plan, faults = apply_binder_plan(lean_path, decls_before, names)
        self.assertEqual(faults, [])
        self.assertEqual(plan.hits, [])

        rewritten = lean_path.read_text(encoding="utf-8")
        # Renamed binder, default self-ref, body ref, struct pun expansion, RHS of shadowing let, where ref, named calls.
        self.assertIn("def evalFoo (grossIncome : Nat) (k : Nat := grossIncome + 1) : Nat :=", rewritten)
        self.assertIn("let a := grossIncome + k", rewritten)
        self.assertIn("let box : Box := { x := grossIncome, tag := 7 }", rewritten)
        self.assertIn("let x := grossIncome + 2", rewritten)
        self.assertIn("helper := grossIncome + 10", rewritten)
        self.assertIn("evalFoo (grossIncome := 10)", rewritten)
        self.assertIn("theorem caller_ok : evalFoo (grossIncome := 10) =", rewritten)
        # Shadowed inner bindings and sibling function MUST stay untouched.
        self.assertIn("let b := x + 3", rewritten)
        self.assertIn("let c := (fun x => x + 4) 5", rewritten)
        self.assertIn("match (some 9) with | some x => x | none => 0", rewritten)
        self.assertIn("def evalOther (x : Nat) : Nat := x + 100", rewritten)
        self.assertIn("evalOther (x := 3)", rewritten)

        decls_after, sigs_after = compile_and_export(lean_path, self.harness)
        snap_after = build_snapshot(
            decls_after,
            sigs_after,
            rule_names=("RoFiscal.BinderTest.evalFoo",),
        )
        self.assertEqual(list(rename_lean.compare(snap_before, snap_after, names)), [])

    def test_constructor_argument_rename_and_types_signature(self):
        src = """import Init
namespace RoFiscal.BinderTest

structure RecBox where
  y : Nat

inductive Payout
  | lumpSum (y : Nat) (h : y = y)
  | periodic (y : Nat)

def usePayout (p : Payout) : Nat :=
  let a := Payout.lumpSum (y := 25) rfl
  let b : Payout := .lumpSum (y := 30) rfl
  let c := Payout.periodic (y := 40)
  let r1 := match p with
    | .lumpSum (y := v) .. => v
    | .periodic (y := u) => u
  let r2 := match a, b, c with
    | .lumpSum y _, .lumpSum z _, .periodic w => y + z + w
    | _, _, _ => 0
  r1 + r2

end RoFiscal.BinderTest
"""
        lean_path = self.tmp / "ctor_arg.lean"
        lean_path.write_text(src, encoding="utf-8")
        terms_path = self.tmp / "ctor_terms.json"
        terms_path.write_text(
            json.dumps(
                {
                    "RoFiscal.BinderTest.Payout.lumpSum.y": ["Gross payout", "Plată brută", "bani"],
                    "RoFiscal.BinderTest.Payout.periodic.y": ["Periodic amount", "Sumă periodică", "bani"],
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        web_payload = self.tmp / "ctor_web.json"
        web_payload.write_text(
            json.dumps({"usePayout_p_lumpSum_y": 2500, "usePayout_p_lumpSum_y_lei": 25}),
            encoding="utf-8",
        )
        decls_before, sigs_before = compile_and_export(lean_path, self.harness)

        # Negative validation: constructor_argument on a structure constructor is refused.
        bad_names = rename_lean.Names([
            rename_lean.Row("constructor_argument", "RoFiscal.BinderTest.RecBox.mk.y", "amount"),
        ])
        bad_world = rename_lean.World(bad_names, decls_before)
        bad_faults = list(rename_lean.problems(bad_names, bad_world))
        self.assertTrue(any("structure constructor" in f and "field row" in f for f in bad_faults), bad_faults)

        names = rename_lean.Names([
            rename_lean.Row("constructor_argument", "RoFiscal.BinderTest.Payout.lumpSum.y", "grossPayout"),
        ])
        positions_before = [
            {
                "parts": [
                    ["usePayout", "RoFiscal.BinderTest.usePayout"],
                    ["p", "RoFiscal.BinderTest.usePayout.p"],
                    ["lumpSum", "RoFiscal.BinderTest.Payout.lumpSum"],
                    ["y", "RoFiscal.BinderTest.Payout.lumpSum.y"],
                ],
                "unit": "_lei",
                "tags": [],
                "type": "Nat",
            }
        ]
        snap_before = build_snapshot(
            decls_before,
            sigs_before,
            rule_names=("RoFiscal.BinderTest.usePayout",),
            ctor_types=(("RoFiscal.BinderTest.Payout", ["RoFiscal.BinderTest.Payout.lumpSum", "RoFiscal.BinderTest.Payout.periodic"]),),
            terms=list(json.loads(terms_path.read_text(encoding="utf-8"))),
            positions=positions_before,
        )
        _, plan, faults = apply_binder_plan(
            lean_path,
            decls_before,
            names,
            extra_files=[terms_path, web_payload],
            positions=positions_before,
        )
        self.assertEqual(faults, [])
        self.assertEqual(plan.hits, [])

        rewritten = lean_path.read_text(encoding="utf-8")
        self.assertIn("| lumpSum (grossPayout : Nat) (h : grossPayout = grossPayout)", rewritten)
        self.assertIn("Payout.lumpSum (grossPayout := 25) rfl", rewritten)
        self.assertIn(".lumpSum (grossPayout := 30) rfl", rewritten)
        self.assertIn("| .lumpSum (grossPayout := v) .. => v", rewritten)
        # Positional pattern var and sibling constructor stay untouched.
        self.assertIn("| .lumpSum y _, .lumpSum z _, .periodic w => y + z + w", rewritten)
        self.assertIn("| periodic (y : Nat)", rewritten)
        self.assertIn("Payout.periodic (y := 40)", rewritten)
        self.assertIn("| .periodic (y := u) => u", rewritten)

        terms_after = json.loads(terms_path.read_text(encoding="utf-8"))
        self.assertIn("RoFiscal.BinderTest.Payout.lumpSum.grossPayout", terms_after)
        self.assertNotIn("RoFiscal.BinderTest.Payout.lumpSum.y", terms_after)
        self.assertIn("RoFiscal.BinderTest.Payout.periodic.y", terms_after)
        web_after = json.loads(web_payload.read_text(encoding="utf-8"))
        self.assertEqual(web_after, {"usePayout_p_lumpSum_grossPayout": 2500, "usePayout_p_lumpSum_grossPayout_lei": 25})

        decls_after, sigs_after = compile_and_export(lean_path, self.harness)
        positions_after = [
            {
                "parts": [
                    ["usePayout", "RoFiscal.BinderTest.usePayout"],
                    ["p", "RoFiscal.BinderTest.usePayout.p"],
                    ["lumpSum", "RoFiscal.BinderTest.Payout.lumpSum"],
                    ["grossPayout", "RoFiscal.BinderTest.Payout.lumpSum.grossPayout"],
                ],
                "unit": "_lei",
                "tags": [],
                "type": "Nat",
            }
        ]
        snap_after = build_snapshot(
            decls_after,
            sigs_after,
            rule_names=("RoFiscal.BinderTest.usePayout",),
            ctor_types=(("RoFiscal.BinderTest.Payout", ["RoFiscal.BinderTest.Payout.lumpSum", "RoFiscal.BinderTest.Payout.periodic"]),),
            terms=list(terms_after),
            positions=positions_after,
        )
        self.assertEqual(list(rename_lean.compare(snap_before, snap_after, names)), [])

        # Stale constructor signature in types.json must be caught by compare().
        stale_snap = copy.deepcopy(snap_after)
        stale_snap["catalog"]["types.json:signatures"] = snap_before["catalog"]["types.json:signatures"]
        stale_diffs = list(rename_lean.compare(snap_before, stale_snap, names))
        self.assertTrue(any("types.json signatures" in d for d in stale_diffs), stale_diffs)

    def test_default_value_parameter_rename_updates_defaults_and_terms(self):
        src = """import Init
namespace RoFiscal.BinderTest

def evalDividend (mw : Nat := 4050) (gross : Nat) : Nat :=
  mw + gross + 1

def callDividend : Nat :=
  evalDividend (mw := 4050) 100

end RoFiscal.BinderTest
"""
        lean_path = self.tmp / "defaults_param.lean"
        lean_path.write_text(src, encoding="utf-8")
        defaults_path = self.tmp / "defaults.json"
        defaults_path.write_text(json.dumps({"RoFiscal.BinderTest.evalDividend.mw": 4050}, indent=2), encoding="utf-8")
        terms_path = self.tmp / "terms.json"
        terms_path.write_text(
            json.dumps(
                {
                    "RoFiscal.BinderTest.evalDividend.mw": ["Minimum wage", "Salariu minim", "bani"],
                    "RoFiscal.BinderTest.evalDividend.gross": ["Gross dividend", "Dividend brut", "bani"],
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        web_path = self.tmp / "web_case.json"
        web_path.write_text(
            json.dumps({"evalDividend_mw": 4050, "evalDividend_mw_lei": 40.5, "evalDividend_gross": 100}),
            encoding="utf-8",
        )
        decls_before, sigs_before = compile_and_export(lean_path, self.harness)
        names = rename_lean.Names([
            rename_lean.Row("parameter", "RoFiscal.BinderTest.evalDividend.mw", "minimumWage"),
        ])
        positions_before = [
            {
                "parts": [
                    ["evalDividend", "RoFiscal.BinderTest.evalDividend"],
                    ["mw", "RoFiscal.BinderTest.evalDividend.mw"],
                ],
                "unit": "_lei",
                "tags": [],
                "type": "Nat",
            },
            {
                "parts": [
                    ["evalDividend", "RoFiscal.BinderTest.evalDividend"],
                    ["gross", "RoFiscal.BinderTest.evalDividend.gross"],
                ],
                "unit": "_lei",
                "tags": [],
                "type": "Nat",
            },
        ]
        # Verify public_names marks evalDividend as affected so golden replay covers it.
        pub = rename_lean.public_names(positions_before, names)
        self.assertIn("evalDividend", pub.affected)
        self.assertEqual(pub.keys["evalDividend_mw"], "evalDividend_minimumWage")
        self.assertEqual(pub.keys["evalDividend_mw_lei"], "evalDividend_minimumWage_lei")

        snap_before = build_snapshot(
            decls_before,
            sigs_before,
            rule_names=("RoFiscal.BinderTest.evalDividend",),
            terms=list(json.loads(terms_path.read_text(encoding="utf-8"))),
            defaults=list(json.loads(defaults_path.read_text(encoding="utf-8"))),
            positions=positions_before,
        )
        _, plan, faults = apply_binder_plan(
            lean_path,
            decls_before,
            names,
            extra_files=[defaults_path, terms_path, web_path],
            positions=positions_before,
        )
        self.assertEqual(faults, [])
        self.assertEqual(plan.hits, [])

        self.assertEqual(json.loads(defaults_path.read_text(encoding="utf-8")), {"RoFiscal.BinderTest.evalDividend.minimumWage": 4050})
        terms_after = json.loads(terms_path.read_text(encoding="utf-8"))
        self.assertIn("RoFiscal.BinderTest.evalDividend.minimumWage", terms_after)
        self.assertNotIn("RoFiscal.BinderTest.evalDividend.mw", terms_after)
        self.assertEqual(
            json.loads(web_path.read_text(encoding="utf-8")),
            {"evalDividend_minimumWage": 4050, "evalDividend_minimumWage_lei": 40.5, "evalDividend_gross": 100},
        )

        decls_after, sigs_after = compile_and_export(lean_path, self.harness)
        self.assertEqual(sigs_after["RoFiscal.BinderTest.evalDividend"]["defaults"], {"minimumWage": "4050"})
        positions_after = copy.deepcopy(positions_before)
        positions_after[0]["parts"][1] = ["minimumWage", "RoFiscal.BinderTest.evalDividend.minimumWage"]
        snap_after = build_snapshot(
            decls_after,
            sigs_after,
            rule_names=("RoFiscal.BinderTest.evalDividend",),
            terms=list(terms_after),
            defaults=list(json.loads(defaults_path.read_text(encoding="utf-8"))),
            positions=positions_after,
        )
        self.assertEqual(list(rename_lean.compare(snap_before, snap_after, names)), [])

    def test_negative_control_changed_number_fails_verify(self):
        src = """import Init
namespace RoFiscal.BinderTest

def evalRate (mw : Nat := 4050) (gross : Nat) : Nat :=
  mw + gross + 1

end RoFiscal.BinderTest
"""
        lean_path = self.tmp / "neg_control.lean"
        lean_path.write_text(src, encoding="utf-8")
        decls_before, sigs_before = compile_and_export(lean_path, self.harness)
        names = rename_lean.Names([
            rename_lean.Row("parameter", "RoFiscal.BinderTest.evalRate.mw", "minimumWage"),
        ])
        snap_before = build_snapshot(decls_before, sigs_before, rule_names=("RoFiscal.BinderTest.evalRate",))

        # 1. Deliberately change a numeric literal in the function body (+ 1 -> + 2).
        lean_path.write_text(
            src.replace("(mw : Nat := 4050)", "(minimumWage : Nat := 4050)").replace("mw + gross + 1", "minimumWage + gross + 2"),
            encoding="utf-8",
        )
        decls_body_mut, sigs_body_mut = compile_and_export(lean_path, self.harness)
        snap_body_mut = build_snapshot(decls_body_mut, sigs_body_mut, rule_names=("RoFiscal.BinderTest.evalRate",))
        diffs_body = list(rename_lean.compare(snap_before, snap_body_mut, names))
        self.assertTrue(
            any("compiled body changed in more than names" in d for d in diffs_body),
            f"expected body change failure, got: {diffs_body}",
        )

        # 2. Deliberately change the numeric literal in the default value (4050 -> 4051).
        lean_path.write_text(
            src.replace("(mw : Nat := 4050)", "(minimumWage : Nat := 4051)").replace("mw + gross + 1", "minimumWage + gross + 1"),
            encoding="utf-8",
        )
        decls_def_mut, sigs_def_mut = compile_and_export(lean_path, self.harness)
        snap_def_mut = build_snapshot(decls_def_mut, sigs_def_mut, rule_names=("RoFiscal.BinderTest.evalRate",))
        diffs_def = list(rename_lean.compare(snap_before, snap_def_mut, names))
        self.assertTrue(
            any("elaborated type changed" in d for d in diffs_def),
            f"expected default-value type change failure, got: {diffs_def}",
        )

        # 3. Deliberately fail to rename the binder in Lean source.
        lean_path.write_text(src, encoding="utf-8")
        decls_unrenamed, sigs_unrenamed = compile_and_export(lean_path, self.harness)
        snap_unrenamed = build_snapshot(decls_unrenamed, sigs_unrenamed, rule_names=("RoFiscal.BinderTest.evalRate",))
        diffs_unrenamed = list(rename_lean.compare(snap_before, snap_unrenamed, names))
        self.assertTrue(
            any("binders changed" in d for d in diffs_unrenamed),
            f"expected binder mismatch failure, got: {diffs_unrenamed}",
        )

    def test_positional_numeric_comparison_and_repr_only_exception(self):
        names = rename_lean.Names([
            rename_lean.Row("field", "RoFiscal.BinderTest.TaxBox.tax", "taxValue"),
        ])

        def make_snap(decl_name, value_hash, layout_hash, strings, numbers):
            decl = {
                "kind": "def",
                "module": "RoFiscal.BinderTest",
                "type_pp": 'universes:0 @"Nat"',
                "used_consts": [],
                "value": value_hash,
                "value_layout": layout_hash,
                "value_consts": [],
                "value_strings": strings,
                "value_numbers": numbers,
            }
            return {
                "version": 7,
                "declarations": {decl_name: decl},
                "graph": {"nodes": {f"RoFiscal.BinderTest:{decl_name}": ["def", "RoFiscal.BinderTest", decl_name]}, "edges": []},
                "mutants": {},
                "catalog": {
                    "entries.tsv": [],
                    "exports.tsv": [],
                    "terms.json": [],
                    "defaults.json": [],
                    "types.json": [],
                    "types.json:modules": [],
                    "types.json:signatures": [],
                    "dependencies.tsv": [],
                },
                "public": [],
            }

        # 1. Non-Repr function printing ("tax", 1, 2) -> ("taxValue", 2, 1) MUST fail.
        before_fn = make_snap("RoFiscal.BinderTest.evalTax", "111", "999", ["tax"], [1, 2])
        after_fn = make_snap("RoFiscal.BinderTest.evalTax", "222", "999", ["taxValue"], [2, 1])
        diffs_fn = [d for d in rename_lean.compare(before_fn, after_fn, names) if not d.startswith("note: ")]
        self.assertTrue(any("outside a generated Repr helper" in d for d in diffs_fn), diffs_fn)
        self.assertTrue(any("compiled body changed in more than names" in d for d in diffs_fn), diffs_fn)

        # 2. Generated Repr helper with reordered numbers [1, 2] -> [2, 1] MUST fail positional check.
        repr_name = "RoFiscal.BinderTest.instReprTaxBox.repr"
        before_repr = make_snap(repr_name, "111", "999", ["{ ", "tax", " := "], [1, 2])
        after_repr_swap = make_snap(repr_name, "222", "999", ["{ ", "taxValue", " := "], [2, 1])
        diffs_swap = [d for d in rename_lean.compare(before_repr, after_repr_swap, names) if not d.startswith("note: ")]
        self.assertTrue(any("compiled body changed in more than names" in d for d in diffs_swap), diffs_swap)

        # 3. Generated Repr helper where field indent grows positionally by len("taxValue") - len("tax") = 5 passes.
        before_repr_ok = make_snap(repr_name, "111", "999", ["{ ", "tax", " := "], [7, 14])
        after_repr_ok = make_snap(repr_name, "222", "999", ["{ ", "taxValue", " := "], [12, 14])
        diffs_ok = [d for d in rename_lean.compare(before_repr_ok, after_repr_ok, names) if not d.startswith("note: ")]
        self.assertEqual(diffs_ok, [])

    def test_proof_graph_edge_checks_callee_module(self):
        names = rename_lean.Names([])
        decls = {
            "RoFiscal.ModA.caller": {
                "kind": "def",
                "module": "RoFiscal.ModA",
                "type_pp": 'universes:0 @"Nat"',
                "used_consts": ["_private.RoFiscal.ModA.0.RoFiscal.Shared.helper"],
                "value": "1",
                "value_layout": "1",
                "value_consts": ["_private.RoFiscal.ModA.0.RoFiscal.Shared.helper"],
                "value_strings": [],
                "value_numbers": [],
            },
            "_private.RoFiscal.ModA.0.RoFiscal.Shared.helper": {
                "kind": "def",
                "module": "RoFiscal.ModA",
                "type_pp": 'universes:0 @"Nat"',
                "used_consts": [],
                "value": "2",
                "value_layout": "2",
                "value_consts": [],
                "value_strings": [],
                "value_numbers": [],
            },
            "_private.RoFiscal.ModB.0.RoFiscal.Shared.helper": {
                "kind": "def",
                "module": "RoFiscal.ModB",
                "type_pp": 'universes:0 @"Nat"',
                "used_consts": [],
                "value": "3",
                "value_layout": "3",
                "value_consts": [],
                "value_strings": [],
                "value_numbers": [],
            },
        }
        nodes = {
            "RoFiscal.ModA:RoFiscal.ModA.caller": ["def", "RoFiscal.ModA", "RoFiscal.ModA.caller"],
            "RoFiscal.ModA:RoFiscal.Shared.helper": ["def", "RoFiscal.ModA", "RoFiscal.Shared.helper"],
            "RoFiscal.ModB:RoFiscal.Shared.helper": ["def", "RoFiscal.ModB", "RoFiscal.Shared.helper"],
        }
        base_catalog = {
            "entries.tsv": [],
            "exports.tsv": [],
            "terms.json": [],
            "defaults.json": [],
            "types.json": [],
            "types.json:modules": [],
            "types.json:signatures": [],
            "dependencies.tsv": [],
        }
        before = {
            "version": 7,
            "declarations": decls,
            "graph": {"nodes": nodes, "edges": []},
            "mutants": {},
            "catalog": base_catalog,
            "public": [],
        }
        # Added edge redirected to same-named private helper in ModB MUST fail.
        after_wrong_mod = copy.deepcopy(before)
        after_wrong_mod["graph"]["edges"] = [
            [["RoFiscal.ModA", "RoFiscal.ModA.caller"], ["RoFiscal.ModB", "RoFiscal.Shared.helper"]]
        ]
        diffs_wrong = [d for d in rename_lean.compare(before, after_wrong_mod, names) if not d.startswith("note: ")]
        self.assertTrue(any("graph edge added" in d and "RoFiscal.ModB" in d for d in diffs_wrong), diffs_wrong)

        # Added edge pointing to the true compiled callee in ModA is accepted as a note.
        after_right_mod = copy.deepcopy(before)
        after_right_mod["graph"]["edges"] = [
            [["RoFiscal.ModA", "RoFiscal.ModA.caller"], ["RoFiscal.ModA", "RoFiscal.Shared.helper"]]
        ]
        diffs_right = list(rename_lean.compare(before, after_right_mod, names))
        self.assertEqual([d for d in diffs_right if not d.startswith("note: ")], [])
        self.assertTrue(any(d.startswith("note: the source graph gains the edge") for d in diffs_right), diffs_right)

    def test_product_descendant_binder_paths(self):
        names = rename_lean.Names([
            rename_lean.Row("parameter", "RoFiscal.BinderTest.countedIcaTurnover.xs", "acquisitions"),
        ])
        self.assertEqual(
            names.binder("RoFiscal.BinderTest.countedIcaTurnover.xs"),
            "RoFiscal.BinderTest.countedIcaTurnover.acquisitions",
        )
        self.assertEqual(
            names.binder("RoFiscal.BinderTest.countedIcaTurnover.xs.first"),
            "RoFiscal.BinderTest.countedIcaTurnover.acquisitions.first",
        )
        self.assertEqual(
            names.binder("RoFiscal.BinderTest.countedIcaTurnover.xs.second"),
            "RoFiscal.BinderTest.countedIcaTurnover.acquisitions.second",
        )
        self.assertEqual(
            names.binder("RoFiscal.BinderTest.countedIcaTurnover.xs.second.first"),
            "RoFiscal.BinderTest.countedIcaTurnover.acquisitions.second.first",
        )
        # Verify plan_json rewrites product descendants in terms.json.
        terms_path = self.tmp / "prod_terms.json"
        terms_path.write_text(
            json.dumps(
                {
                    "RoFiscal.BinderTest.countedIcaTurnover.xs": ["Acquisitions", "Achiziții", "lei"],
                    "RoFiscal.BinderTest.countedIcaTurnover.xs.first": ["Category", "Categorie", "plain"],
                    "RoFiscal.BinderTest.countedIcaTurnover.xs.second": ["Net value", "Valoare netă", "bani"],
                    "RoFiscal.BinderTest.countedIcaTurnover.xs.second.first": ["Inner", "Interior", "plain"],
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        world = rename_lean.World(names, {})
        plan = rename_lean.Plan()
        rename_lean.plan_json(terms_path, terms_path.name, terms_path.read_text(encoding="utf-8"), world, plan, "catalog table")
        self.assertEqual(plan.hits, [])
        rename_lean.write_plan(plan)
        updated = json.loads(terms_path.read_text(encoding="utf-8"))
        self.assertEqual(
            set(updated),
            {
                "RoFiscal.BinderTest.countedIcaTurnover.acquisitions",
                "RoFiscal.BinderTest.countedIcaTurnover.acquisitions.first",
                "RoFiscal.BinderTest.countedIcaTurnover.acquisitions.second",
                "RoFiscal.BinderTest.countedIcaTurnover.acquisitions.second.first",
            },
        )

    def test_case_only_module_move_handling(self):
        # 1. problems() accepts a case-only move on the same file (ANAF.lean -> Anaf.lean)
        #    while still rejecting a collision with a distinct existing file.
        anaf_path = rename_lean.LEAN / "RoFiscal/Examples/ANAF.lean"
        self.assertTrue(anaf_path.is_file(), f"expected {anaf_path} to exist")
        case_names = rename_lean.Names([
            rename_lean.Row("module", "RoFiscal.Examples.ANAF", "RoFiscal.Examples.Anaf"),
        ])
        world = rename_lean.World(case_names, {})
        faults = list(rename_lean.problems(case_names, world))
        self.assertFalse(any("already exists" in f for f in faults), faults)

        # Distinct existing file collision must still be refused.
        other_mod = next(m for m in world.module_files if m != "RoFiscal.Examples.ANAF")
        collide_names = rename_lean.Names([
            rename_lean.Row("module", other_mod, "RoFiscal.Examples.ANAF"),
        ])
        collide_world = rename_lean.World(collide_names, {})
        collide_faults = list(rename_lean.problems(collide_names, collide_world))
        self.assertTrue(any("already exists" in f for f in collide_faults), collide_faults)

        # 2. Two-step git mv handles case-only rename on case-insensitive macOS APFS.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=repo, check=True)
            subprocess.run(["git", "config", "user.name", "Test"], cwd=repo, check=True)
            old_file = repo / "RoFiscal/Examples/ANAF.lean"
            old_file.parent.mkdir(parents=True)
            old_file.write_text("-- test\n", encoding="utf-8")
            subprocess.run(["git", "add", "RoFiscal/Examples/ANAF.lean"], cwd=repo, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, check=True)

            new_file = repo / "RoFiscal/Examples/Anaf.lean"
            rename_lean.move_module_file(old_file, new_file, root=repo)
            tracked = subprocess.check_output(["git", "ls-files"], cwd=repo, text=True).splitlines()
            self.assertEqual(tracked, ["RoFiscal/Examples/Anaf.lean"])
            self.assertEqual(os.listdir(old_file.parent), ["Anaf.lean"])

    def test_opaque_and_instance_binder_renames_rejected(self):
        decls = {
            "RoFiscal.BinderTest.secretFn": {
                "kind": "opaque",
                "module": "RoFiscal.BinderTest",
                "type_pp": 'universes:0 forall:explicit @"Nat" @"Nat"',
                "used_consts": [],
                "binders": ["x"],
            },
            "RoFiscal.BinderTest.instFoo": {
                "kind": "instance",
                "module": "RoFiscal.BinderTest",
                "type_pp": 'universes:0 forall:explicit @"Nat" @"Nat"',
                "used_consts": [],
                "binders": ["x"],
                "value": "1",
                "value_layout": "1",
                "value_consts": [],
                "value_strings": [],
                "value_numbers": [],
            },
        }
        for target_name, kind_label in (
            ("RoFiscal.BinderTest.secretFn.x", "opaque"),
            ("RoFiscal.BinderTest.instFoo.x", "instance"),
        ):
            names = rename_lean.Names([rename_lean.Row("parameter", target_name, "amount")])
            world = rename_lean.World(names, decls)
            faults = list(rename_lean.problems(names, world))
            self.assertTrue(
                any(f"cannot rename parameter of {kind_label}" in f for f in faults),
                f"expected problems() to reject {kind_label} binder rename, got {faults}",
            )
            snap = {
                "version": 7,
                "declarations": decls,
                "graph": {"nodes": {}, "edges": []},
                "mutants": {},
                "catalog": {
                    "entries.tsv": [],
                    "exports.tsv": [],
                    "terms.json": [],
                    "defaults.json": [],
                    "types.json": [],
                    "types.json:modules": [],
                    "types.json:signatures": [],
                    "dependencies.tsv": [],
                },
                "public": [],
            }
            diffs = [d for d in rename_lean.compare(snap, snap, names) if not d.startswith("note: ")]
            self.assertTrue(
                any(f"binder rename on {kind_label} is rejected" in d for d in diffs),
                f"expected compare() to reject {kind_label} binder rename, got {diffs}",
            )

    def test_cross_file_calls_and_simultaneous_field_binder_rename(self):
        # 1. Cross-file named call using production plan_binders() against real compiled RoFiscal.Core.RatUtil.
        caller_path = self.tmp / "cross_file_caller.lean"
        caller_path.write_text(
            "import RoFiscal.Core.RatUtil\n"
            "namespace RoFiscal.BinderTest\n"
            "def callBps : Rat := RoFiscal.Core.RatUtil.bpsToRat (bps := 500)\n"
            "end RoFiscal.BinderTest\n",
            encoding="utf-8",
        )
        rat_util_path = rename_lean.LEAN / "RoFiscal/Core/RatUtil.lean"
        cross_decls = {
            "RoFiscal.Core.RatUtil.bpsToRat": {
                "kind": "def",
                "module": "RoFiscal.Core.RatUtil",
                "type_pp": "",
                "used_consts": [],
                "binders": ["bps"],
            }
        }
        cross_names = rename_lean.Names([
            rename_lean.Row("parameter", "RoFiscal.Core.RatUtil.bpsToRat.bps", "basisPoints"),
        ])
        cross_world = rename_lean.World(cross_names, cross_decls)
        cross_plan = rename_lean.Plan()
        rename_lean.plan_binders(
            cross_names,
            cross_world,
            cross_plan,
            {"RoFiscal.Core.RatUtil.bpsToRat": {caller_path}},
        )
        self.assertEqual(cross_plan.hits, [])
        self.assertIn(rat_util_path, cross_plan.edits)
        self.assertIn(caller_path, cross_plan.edits)
        self.assertEqual(list(cross_plan.edits[caller_path].values()), ["basisPoints"])

        # 2. Simultaneous field + binder rename on struct-literal pun `{ x, tag := 7 }`.
        src = """import Init
namespace RoFiscal.BinderTest

structure Box where
  x : Nat
  tag : Nat

def evalPun (x : Nat) : Nat :=
  let box : Box := { x, tag := 7 }
  box.x + box.tag

end RoFiscal.BinderTest
"""
        # Case A: field Box.x -> amount, parameter evalPun.x -> grossIncome (different new names).
        lean_a = self.tmp / "sim_field_binder_diff.lean"
        lean_a.write_text(src, encoding="utf-8")
        decls_a, _ = compile_and_export(lean_a, self.harness)
        names_a = rename_lean.Names([
            rename_lean.Row("field", "RoFiscal.BinderTest.Box.x", "amount"),
            rename_lean.Row("parameter", "RoFiscal.BinderTest.evalPun.x", "grossIncome"),
        ])
        pun_offset = src.index("{ x, tag") + 2
        field_decl_offset = src.index("  x : Nat") + 2
        proj_offset = src.index("box.x") + 4
        _, plan_a, faults_a = apply_binder_plan(
            lean_a,
            decls_a,
            names_a,
            pre_edits=[
                (lean_a, (field_decl_offset, field_decl_offset + 1), "amount"),
                (lean_a, (pun_offset, pun_offset + 1), "amount"),
                (lean_a, (proj_offset, proj_offset + 1), "amount"),
            ],
        )
        self.assertEqual(faults_a, [])
        self.assertEqual(plan_a.hits, [])
        rewritten_a = lean_a.read_text(encoding="utf-8")
        self.assertIn("def evalPun (grossIncome : Nat) : Nat :=", rewritten_a)
        self.assertIn("let box : Box := { amount := grossIncome, tag := 7 }", rewritten_a)
        self.assertIn("box.amount + box.tag", rewritten_a)
        compile_and_export(lean_a, self.harness)

        # Case B: field Box.x -> amount, parameter evalPun.x -> amount (same new name -> stays punned).
        lean_b = self.tmp / "sim_field_binder_same.lean"
        lean_b.write_text(src, encoding="utf-8")
        decls_b, _ = compile_and_export(lean_b, self.harness)
        names_b = rename_lean.Names([
            rename_lean.Row("field", "RoFiscal.BinderTest.Box.x", "amount"),
            rename_lean.Row("parameter", "RoFiscal.BinderTest.evalPun.x", "amount"),
        ])
        _, plan_b, faults_b = apply_binder_plan(
            lean_b,
            decls_b,
            names_b,
            pre_edits=[
                (lean_b, (field_decl_offset, field_decl_offset + 1), "amount"),
                (lean_b, (pun_offset, pun_offset + 1), "amount"),
                (lean_b, (proj_offset, proj_offset + 1), "amount"),
            ],
        )
        self.assertEqual(faults_b, [])
        self.assertEqual(plan_b.hits, [])
        rewritten_b = lean_b.read_text(encoding="utf-8")
        self.assertIn("def evalPun (amount : Nat) : Nat :=", rewritten_b)
        self.assertIn("let box : Box := { amount, tag := 7 }", rewritten_b)
        compile_and_export(lean_b, self.harness)


if __name__ == "__main__":
    unittest.main()
