import RevisionSearch
import RoadRouting
import WindowJoins
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Inspect every safe declaration from the three research modules, including
private helpers. Stop on an unapproved axiom anywhere in its dependencies. -/
elab "#audit_research" : command => do
  let env ← getEnv
  let modules := #[`RevisionSearch, `RoadRouting, `WindowJoins]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError m!"Research module is missing: {moduleName}"
    let names := env.constants.fold (init := #[]) fun found name info =>
      if env.getModuleIdxFor? name == some moduleIndex && !info.isUnsafe then found.push name
      else found
    if names.isEmpty then
      throwError m!"No declarations found in {moduleName}"
    for name in names do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError m!"{name} depends on unsupported axiom {axiomName}"
    logInfo m!"Audited {names.size} declarations in {moduleName}"

#audit_research
