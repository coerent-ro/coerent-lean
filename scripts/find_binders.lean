-- ABOUTME: Locates exact byte spans of function parameters and constructor arguments via Lean's InfoTree.
-- ABOUTME: Resolves binders, shadowed local references, struct punning, and named call or pattern arguments.
import Lean
open Lean Elab Frontend

namespace FindBinders

structure Target where
  owner : String
  arg : String
  kind : String
  deriving FromJson

structure FileSpec where
  module : String
  path : String
  deriving FromJson

structure Request where
  targets : Array Target
  files : Array FileSpec
  deriving FromJson

abbrev Span := Nat × Nat

structure TreeData where
  constBinders : Std.HashMap Span Name := {}
  fvarBinders : Std.HashMap Span (Array FVarId) := {}
  fvarRefs : Array (FVarId × Span × Name) := #[]
  fieldSpans : Std.HashMap Span Name := {}
  namedArgs : Array (Name × Name × Span) := #[]

partial def unwrapHead (e : Expr) : Name :=
  match e with
  | .lam _ _ b _ => unwrapHead b
  | .letE _ _ _ b _ => unwrapHead b
  | .mdata _ b => unwrapHead b
  | _ => e.getAppFn.constName?.getD .anonymous

def stxSpan? (stx : Syntax) : Option Span :=
  stx.getRange? true |>.map fun r => (r.start.byteIdx, r.stop.byteIdx)

partial def collectTree (t : InfoTree) (acc : TreeData) : TreeData :=
  match t with
  | .context _ t' => collectTree t' acc
  | .hole _ => acc
  | .node info children =>
    let acc :=
      match info with
      | .ofTermInfo ti =>
        let stx := ti.stx
        let acc :=
          match stxSpan? stx with
          | some span =>
            let acc :=
              if ti.isBinder then
                match ti.expr with
                | .const n _ =>
                  { acc with constBinders := acc.constBinders.insert span (privateToUserName n) }
                | .fvar id =>
                  let prev := acc.fvarBinders.getD span #[]
                  let next := if prev.contains id then prev else prev.push id
                  { acc with fvarBinders := acc.fvarBinders.insert span next }
                | _ => acc
              else acc
            if stx.isIdent then
              match ti.expr with
              | .fvar id =>
                { acc with fvarRefs := acc.fvarRefs.push (id, span, stx.getId.eraseMacroScopes) }
              | _ => acc
            else acc
          | none => acc
        if stx.getKind == ``Lean.Parser.Term.app then
          let fnName := privateToUserName (unwrapHead ti.expr)
          if fnName != .anonymous then
            stx[1].getArgs.foldl (init := acc) fun acc arg =>
              if arg.getKind == ``Lean.Parser.Term.namedArgument then
                let idStx := arg[1]
                match stxSpan? idStx with
                | some span =>
                  { acc with namedArgs := acc.namedArgs.push (fnName, idStx.getId.eraseMacroScopes, span) }
                | none => acc
              else acc
          else acc
        else acc
      | .ofFieldInfo fi =>
        match stxSpan? fi.stx with
        | some span => { acc with fieldSpans := acc.fieldSpans.insert span (privateToUserName fi.projName) }
        | none => acc
      | _ => acc
    children.foldl (init := acc) fun acc child => collectTree child acc

def collectBinderIdents (stx : Syntax) (out : Array (Name × Span)) : Array (Name × Span) :=
  let pushIdent (s : Syntax) (out : Array (Name × Span)) : Array (Name × Span) :=
    if s.isIdent then
      match stxSpan? s with
      | some span => out.push (s.getId.eraseMacroScopes, span)
      | none => out
    else out
  let k := stx.getKind
  if stx.isIdent then
    pushIdent stx out
  else if k == ``Lean.Parser.Term.explicitBinder
      || k == ``Lean.Parser.Term.implicitBinder
      || k == ``Lean.Parser.Term.strictImplicitBinder then
    stx[1].getArgs.foldl (init := out) fun out child =>
      if child.getKind == ``Lean.Parser.Term.binderIdent then pushIdent child[0] out
      else pushIdent child out
  else if k == ``Lean.Parser.Term.instBinder then
    let namePart := stx[1].getArgs
    if namePart.size > 0 then pushIdent namePart[0]! out else out
  else if k == ``Lean.Parser.Term.binderIdent then
    pushIdent stx[0] out
  else if k == ``Lean.Parser.Term.bracketedBinder then
    stx.getArgs.foldl (init := out) fun out child =>
      if child.isIdent then pushIdent child out else out
  else
    out

partial def collectTypeBinders (stx : Syntax) (out : Array (Name × Span)) : Array (Name × Span) :=
  let k := stx.getKind
  if k == ``Lean.Parser.Term.depArrow then
    let out := collectBinderIdents stx[0] out
    collectTypeBinders stx[2] out
  else if k == ``Lean.Parser.Term.arrow then
    collectTypeBinders stx[2] out
  else if k == ``Lean.Parser.Term.forall then
    let out := stx[1].getArgs.foldl (init := out) fun out b => collectBinderIdents b out
    collectTypeBinders stx[3] out
  else if k == ``Lean.Parser.Term.paren then
    collectTypeBinders stx[1] out
  else
    out

def collectSigBinders (sigStx : Syntax) : Array (Name × Span) :=
  let k := sigStx.getKind
  if k == ``Lean.Parser.Command.optDeclSig then
    let out := sigStx[0].getArgs.foldl (init := #[]) fun out b => collectBinderIdents b out
    let typeOpt := sigStx[1].getArgs
    if typeOpt.size > 0 && typeOpt[0]!.getKind == ``Lean.Parser.Term.typeSpec then
      collectTypeBinders typeOpt[0]![1] out
    else out
  else if k == ``Lean.Parser.Command.declSig then
    let out := sigStx[0].getArgs.foldl (init := #[]) fun out b => collectBinderIdents b out
    if sigStx[1].getKind == ``Lean.Parser.Term.typeSpec then
      collectTypeBinders sigStx[1][1] out
    else out
  else #[]

-- Collects (ownerIdSpan, sigStx) pairs for top-level declarations and inductive constructors in a command AST.
partial def collectDeclSigs (stx : Syntax) (out : Array (Span × Syntax)) : Array (Span × Syntax) :=
  let k := stx.getKind
  if k == ``Lean.Parser.Command.definition
      || k == ``Lean.Parser.Command.abbrev
      || k == ``Lean.Parser.Command.opaque then
    match stxSpan? stx[1][0] with
    | some idSpan => out.push (idSpan, stx[2])
    | none => out
  else if k == ``Lean.Parser.Command.instance then
    let idOpt := stx[3].getArgs
    if idOpt.size > 0 then
      match stxSpan? idOpt[0]![0] with
      | some idSpan => out.push (idSpan, stx[4])
      | none => out
    else out
  else if k == ``Lean.Parser.Command.ctor then
    match stxSpan? stx[3] with
    | some idSpan => out.push (idSpan, stx[4])
    | none => out
  else if k == ``Lean.Parser.Command.declaration
      || k == ``Lean.Parser.Command.mutual
      || k == ``Lean.Parser.Command.inductive
      || k == `null then
    stx.getArgs.foldl (init := out) fun out child => collectDeclSigs child out
  else
    out

partial def collectDeclCommands (t : InfoTree) (out : Array (Syntax × InfoTree)) : Array (Syntax × InfoTree) :=
  match t with
  | .context _ t' => collectDeclCommands t' out
  | .hole _ => out
  | .node info children =>
    match info with
    | .ofCommandInfo ci =>
      if ci.elaborator == ``Lean.Elab.Command.elabDeclaration
          || ci.elaborator == ``Lean.Elab.Command.elabMutual then
        out.push (ci.stx, t)
      else
        children.foldl (init := out) fun out c => collectDeclCommands c out
    | _ =>
      children.foldl (init := out) fun out c => collectDeclCommands c out

def emitJson (stdout : IO.FS.Handle) (fields : List (String × Json)) : IO Unit :=
  stdout.putStrLn (Json.mkObj fields).compress

def processFile (stdout : IO.FS.Handle) (targetSet : Std.HashMap (String × String) String) (spec : FileSpec) : IO Unit := do
  unsafe enableInitializersExecution
  let contents ← IO.FS.readFile spec.path
  let inputCtx := Parser.mkInputContext contents spec.path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let commandState := Command.mkState env messages {}
  let commandState := { commandState with infoState.enabled := true }
  let s ← IO.processCommands inputCtx parserState commandState
  let errors := s.commandState.messages.toList.filter (·.severity == .error)
  if !errors.isEmpty then
    let mut errLines := #[]
    for msg in errors do
      errLines := errLines.push (← msg.toString)
    throw <| IO.userError (s!"elaboration errors in {spec.path}:\n" ++ String.intercalate "\n" errLines.toList)
  let mut emitted : Std.HashSet (String × String × Nat × Nat × String) := {}
  for tree in s.commandState.infoState.trees do
    -- Named arguments can appear anywhere (defs, theorems, examples, #eval).
    let fullData := collectTree tree {}
    for (fnName, argName, (startByte, stopByte)) in fullData.namedArgs do
      let key := (fnName.toString, argName.toString)
      if targetSet.contains key then
        let dedup := (key.1, key.2, startByte, stopByte, "named_arg")
        if !emitted.contains dedup then
          emitted := emitted.insert dedup
          emitJson stdout [
            ("path", toJson spec.path),
            ("owner", toJson key.1),
            ("arg", toJson key.2),
            ("start", toJson startByte),
            ("stop", toJson stopByte),
            ("role", toJson "named_arg")
          ]
    -- Parameter and constructor argument binders + their resolved local references.
    for (cmdStx, subTree) in collectDeclCommands tree #[] do
      let data := collectTree subTree {}
      for (idSpan, sigStx) in collectDeclSigs cmdStx #[] do
        let some ownerName := data.constBinders[idSpan]? | continue
        let ownerStr := ownerName.toString
        for (argName, bSpan) in collectSigBinders sigStx do
          let argStr := argName.toString
          let key := (ownerStr, argStr)
          if targetSet.contains key then
            let (bStart, bStop) := bSpan
            let dedup := (ownerStr, argStr, bStart, bStop, "binder")
            if !emitted.contains dedup then
              emitted := emitted.insert dedup
              emitJson stdout [
                ("path", toJson spec.path),
                ("owner", toJson ownerStr),
                ("arg", toJson argStr),
                ("start", toJson bStart),
                ("stop", toJson bStop),
                ("role", toJson "binder")
              ]
            let fids := data.fvarBinders.getD bSpan #[]
            for (fid, (rStart, rStop), rIdent) in data.fvarRefs do
              if fids.contains fid && (rStart, rStop) != bSpan && rIdent == argName then
                let dedup := (ownerStr, argStr, rStart, rStop, "local")
                if !emitted.contains dedup then
                  emitted := emitted.insert dedup
                  let mut fields : List (String × Json) := [
                    ("path", toJson spec.path),
                    ("owner", toJson ownerStr),
                    ("arg", toJson argStr),
                    ("start", toJson rStart),
                    ("stop", toJson rStop),
                    ("role", toJson "local")
                  ]
                  if let some proj := data.fieldSpans[(rStart, rStop)]? then
                    fields := fields ++ [("punned_field", toJson proj.toString)]
                  emitJson stdout fields

def run : IO Unit := do
  let some reqPath ← IO.getEnv "ROFISCAL_BINDER_REQUEST"
    | throw <| IO.userError "expected ROFISCAL_BINDER_REQUEST"
  let raw ← IO.FS.readFile reqPath
  let json ← IO.ofExcept (Json.parse raw)
  let req : Request ← IO.ofExcept (FromJson.fromJson? json)
  let mut targetSet : Std.HashMap (String × String) String := {}
  for t in req.targets do
    targetSet := targetSet.insert (t.owner, t.arg) t.kind
  let stdout ← IO.FS.Handle.mk "/dev/stdout" .append
  for spec in req.files do
    processFile stdout targetSet spec
  stdout.flush

#eval run

end FindBinders
