-- ABOUTME: Exports elaborated RoFiscal signatures and direct dependencies from the compiled Lean environment.
-- ABOUTME: Encodes binder kinds and bound indices so implicit parameters cannot disappear behind notation.
import Lean
import RoFiscal
open Lean Meta

namespace RenameCheck

def binder : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

def level (params : List Name) : Level → String
  | .zero => "0"
  | .succ u => "s" ++ level params u
  | .max u v => "max(" ++ level params u ++ "," ++ level params v ++ ")"
  | .imax u v => "imax(" ++ level params u ++ "," ++ level params v ++ ")"
  | .param n => "u" ++ toString (params.idxOf n)
  | .mvar _ => unreachable!

-- Derived DecidableEq helpers retain the enclosing type and helper path.
-- Their macro scope contains a hash of the declaration being renamed.
def stableName (n : Name) : String := n.eraseMacroScopes.toString

-- Prefix notation with fixed arities. Only @"..." tokens are renameable.
-- Ignore source annotations and alpha-renaming, including universe parameter names.
def fingerprint (params : List Name) (e : Expr) (out : String) : String :=
  match e with
  | .bvar i => out ++ " #" ++ toString i
  | .sort u => out ++ " sort:" ++ level params u
  | .const n us =>
    let s := out ++ " @" ++ (Json.str (stableName n)).compress
    if us.isEmpty then s else s ++ ".{" ++ String.intercalate "," (us.map (level params)) ++ "}"
  | .app f a => fingerprint params a (fingerprint params f (out ++ " app"))
  | .forallE _ d b bi =>
    fingerprint params b (fingerprint params d (out ++ " forall:" ++ binder bi))
  | .lam _ d b bi =>
    fingerprint params b (fingerprint params d (out ++ " lambda:" ++ binder bi))
  | .letE _ t v b _ =>
    fingerprint params b (fingerprint params v (fingerprint params t (out ++ " let")))
  | .lit (.natVal n) => out ++ " " ++ toString n
  | .lit (.strVal s) => out ++ " " ++ (Json.str s).compress
  | .proj n i b => fingerprint params b (out ++ " proj:" ++ toString i ++ " @" ++ (Json.str (stableName n)).compress)
  | .mdata _ b => fingerprint params b out
  | .fvar _ | .mvar _ => unreachable! -- Kernel declarations are closed.

structure BodyShape where
  hash : UInt64
  layout : UInt64
  consts : Array Name
  strings : Array String
  numbers : Array Nat

-- Numbers each constant and each string of a body by first occurrence, and each universe parameter by position.
-- Two bodies then have the same `hash` exactly when they differ only in names and in the strings they print,
-- and the constants and strings in that order say which. `layout` is the hash with every number literal blanked
-- and `numbers` lists the literals: a derived Repr instance holds the width of each field name it prints.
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

def kind (env : Environment) (ci : ConstantInfo) : String :=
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

-- Demangle only for selection. Kernel references must still distinguish
-- private definitions with identical source names in separate modules.
def inScope (env : Environment) (includeModules : Bool) (n : Name) : Bool := Id.run do
  if (`RoFiscal).isPrefixOf (privateToUserName n) then return true
  if !includeModules then return false
  let some idx := env.getModuleIdxFor? n | return false
  return (`RoFiscal).isPrefixOf env.allImportedModuleNames[idx.toNat]!

def topBinders (e : Expr) : List String :=
  match e with
  | .forallE n _ b _ => n.eraseMacroScopes.toString :: topBinders b
  | _ => []

def exportTypes : MetaM Unit := do
  let env ← getEnv
  let includeModules := (← IO.getEnv "ROFISCAL_MODULE_DECLS") == some "1"
  let ownersOnly := (← IO.getEnv "ROFISCAL_OWNERS_ONLY") == some "1"
  -- run_meta captures IO.println as one diagnostic. Stream rows directly to the
  -- caller to avoid pretty-printing the entire environment as a single message.
  let stdout ← IO.FS.Handle.mk "/dev/stdout" .append
  for (n, ci) in env.constants do
    unless inScope env includeModules n do continue
    let name := privateToUserName n
    let declKind := kind env ci
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.allImportedModuleNames[idx.toNat]!
    let mut fields :=
      [("name", toJson (stableName name)), ("kind", toJson declKind), ("module", toJson modName.toString)]
    if n != name then fields := ("kernel_name", toJson (stableName n)) :: fields
    if ownersOnly then
      unless ci.isDefinition || ci.isInductive do continue
      stdout.putStrLn (Json.mkObj fields).compress
      continue
    let mut used := ci.type.getUsedConstantsAsSet
    if let some body := ci.value? (allowOpaque := true) then
      used := used ++ body.getUsedConstantsAsSet
    let deps := used.toArray.filter (inScope env includeModules)
    let ty := fingerprint ci.levelParams ci.type ("universes:" ++ toString ci.numLevelParams)
    fields := ("type_pp", toJson ty) :: ("used_consts", toJson ((deps.map stableName).qsort (· < ·))) :: fields
    match ci with
    | .ctorInfo c =>
      fields := ("binders", toJson ((topBinders ci.type).drop c.numParams)) :: fields
      if isStructure env c.induct then
        fields := ("is_struct_ctor", toJson true) :: fields
    | _ =>
      if declKind == "def" || declKind == "abbrev" || declKind == "instance" || declKind == "opaque" then
        fields := ("binders", toJson (topBinders ci.type)) :: fields
    -- A proof may be found another way after a rename and still prove the same statement, so only bodies
    -- that compute are compared.
    if let .defnInfo d := ci then
      let shape ← bodyShape ci.levelParams d.value
      fields := ("value", toJson (toString shape.hash)) :: ("value_layout", toJson (toString shape.layout))
        :: ("value_consts", toJson (shape.consts.map stableName)) :: ("value_strings", toJson shape.strings)
        :: ("value_numbers", toJson shape.numbers) :: fields
    stdout.putStrLn (Json.mkObj fields).compress
  stdout.flush

set_option maxHeartbeats 0 in
run_meta exportTypes

end RenameCheck
