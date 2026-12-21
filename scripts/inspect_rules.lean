-- ABOUTME: Reads type signatures and public dependencies of compiled fiscal rules from the Lean environment.
-- ABOUTME: Emits ordered arguments and constructors so adapters can be checked against the real declarations.
import Lean
import RoFiscal
open Lean Meta

def preservedAbbrevs : Array Name := #[
  `RoFiscal.Core.Day,
  `RoFiscal.Core.Bani,
  `RoFiscal.Articles.TitleII_III.EntityId,
  `RoFiscal.Procedure.ProcSanctions.MemberStateId
]

partial def describe (e : Expr) : MetaM String := do
  if ← isProp e then return "Proof"
  if e.isForall then return "Function"
  let n := e.getAppFn.constName?.getD .anonymous
  if n == ``optParam || n == ``autoParam then return ← describe e.getAppArgs[0]!
  if !preservedAbbrevs.contains n && (← isReducible n) then
    if let some e' ← unfoldDefinition? e then
      return ← describe e'
  let args ← e.getAppArgs.mapM describe
  return if args.isEmpty then n.toString else n.toString ++ "[" ++ String.intercalate "," args.toList ++ "]"

def signature (e : Expr) : MetaM Json := do
  forallTelescope e fun xs ret => do
    let mut fields := #[]
    let mut defaults := #[]
    for x in xs do
      let info ← x.fvarId!.getDecl
      if info.type.isAppOf ``optParam then
        let term ← ppExpr info.type.getAppArgs[1]!
        defaults := defaults.push (info.userName.eraseMacroScopes.toString, toJson term.pretty)
      fields := fields.push (toJson (info.userName.eraseMacroScopes.toString, ← describe info.type))
    let sig := [("args", Json.arr fields), ("out", toJson (← describe ret))]
    return Json.mkObj (if defaults.isEmpty then sig else ("defaults", Json.mkObj defaults.toList) :: sig)

-- Public calculators sometimes delegate to a private definition before calling another
-- public rule. Keep those edges without persisting compiler-generated private names.
def publicDependencies (env : Environment) (body : Expr) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut found := #[]
  let mut pending := body.getUsedConstants
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if (`RoFiscal).isPrefixOf name then
      found := found.push name
    else if let some visible := privateToUserName? name then
      if (`RoFiscal).isPrefixOf visible then
        if let some (.defnInfo helper) := env.find? name then
          pending := pending ++ helper.value.getUsedConstants
  return found

run_meta do
  let env ← getEnv
  let some path ← IO.getEnv "ROFISCAL_DECLARATIONS" | throwError "expected declaration list"
  let names ← IO.FS.readFile path
  for name in names.splitOn "\n" do
    let n := name.toName
    let some ci := env.find? n | continue
    let name := n.toString
    match ci with
    | .inductInfo val =>
      let mut ctors := #[]
      for c in val.ctors do
        let sig ← signature (← getConstInfo c).type
        ctors := ctors.push (toJson (c.toString, sig))
      IO.println (Json.mkObj [("type",toJson name), ("ctors", Json.arr ctors)]).compress
    | .defnInfo val =>
      let deps := publicDependencies env val.value
      IO.println (Json.mkObj [("name",toJson name), ("signature",← signature val.type), ("deps",toJson (deps.map Name.toString))]).compress
    | _ => pure ()
