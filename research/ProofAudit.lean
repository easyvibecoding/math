import RevisionSearch
import RoadRouting
import WindowJoins
import SudokuGirth
import Residues
import LeafCapResidues
import CorridorMerge
import BiconnectedRecovery
import PatchRank
import PatchReferences
import PatchTemplates
import SparseEdits
import SparseEditReduction
import NeuralInterventions
import SharedInterventions
import SilentQueries
import OrthogonalEmbeddability
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Inspect safe declarations in each research library and its submodules,
including private helpers. -/
elab "#audit_research" : command => do
  let env ← getEnv
  let libraries := #[`RevisionSearch, `RoadRouting, `WindowJoins, `SudokuGirth, `Residues, `LeafCapResidues,
    `CorridorMerge, `BiconnectedRecovery, `PatchRank, `PatchReferences, `PatchTemplates, `SparseEdits,
    `SparseEditReduction, `NeuralInterventions, `SharedInterventions, `SilentQueries,
    `OrthogonalEmbeddability]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for library in libraries do
    let names := env.constants.fold (init := #[]) fun found name info =>
      let belongs := (env.getModuleIdxFor? name).any fun index =>
        library.isPrefixOf env.header.moduleNames[index.toNat]!
      if belongs && !info.isUnsafe then found.push name
      else found
    if names.isEmpty then
      throwError m!"No declarations found in {library}"
    for name in names do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError m!"{name} depends on unsupported axiom {axiomName}"
    logInfo m!"Audited {names.size} declarations in {library}"

#audit_research
