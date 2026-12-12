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
import ApproximateSparseEdits
import NonSymmetricSparseEdits
import SchlafliGap
import HiddenPairRealizations
import SparseRealizationComplexity
import RankTwoPSDCompletion
import NeuralInterventions
import SharedInterventions
import SilentQueries
import OrthogonalEmbeddability
import CycleClosure
import FourCut
import FiveCut
import CubicLabels
import QuadrilateralPorts
import CycleSign
import CycleFlex
import AxisLinearPatches
import RepresentationCollisions
import BagPhases
import TokenOrder
import DirectionalDiameter
import ReflectPlaquette
import FiveLineObstruction
import TwoSeparator
import TriangleCuts
import AdjacentPair
import OrthogonalGuards
import ProjectiveArithmetic
import ProjectiveChart
import BoundedOrthogonality
import SparseEditHardness
import HardnessFeasibility
import PhysicalAffine
import PositiveStar
import MatroidOrthogonality
import OrthogonalConventions
import DawarShahCounterexamples
import OrthogonalRealizationSpaces
import CountableOrthogonality
import OrthogonalChain
import DegreeFourChain
import BoundedArithmetic
import DegreeFourCells
import IncidenceCompilation
import SharedIncidenceGeometry
import OrthogonalGluing
import SquareFreeCanonicity
import HermitianOrthogonality
import QutritContexts
import QutritSatisfiability
import BasisBound
import OrthogonalCycleObstructions
import OrthogonalCycleStability
import SharedPerturbation
import WidthThreeFixedAlphabet
import GramGap
import PerlesOrthogonality
import ForcedExtra
import PriorityCapacity
import PlanarElimination
import StrictSegmentDegree
import CommonSupports
import GapBase
import GapDefs
import SimultaneousGaps
import GapSeparation
import PlanarGap
import ListThresholds
import GapArithmetic
import GapTheorem
import RowCovers
import HyperGap
import K4nConflict
import K8Conflict
import DegreeFourPSD
import VerificationBounds
import RankTwoTheta
import ActivationCertificates
import WidthTwoReLU
import CollisionFloor
import SyntheticAxis
import GroundedResidual
import CoupledAttention
import AttentionMinimum
import CertifiedEditDistance
import OptionalCycles
import RangeSpanningForest
import CraigDobrushin
import OnsiteQuartic
import CraigGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Inspect safe declarations in each research library and its submodules,
including private helpers. -/
elab "#audit_research" : command => do
  let env ← getEnv
  let libraries := #[`RevisionSearch, `RoadRouting, `WindowJoins, `SudokuGirth, `Residues, `LeafCapResidues,
    `CorridorMerge, `BiconnectedRecovery, `PatchRank, `PatchReferences, `PatchTemplates, `SparseEdits,
    `SparseEditReduction, `ApproximateSparseEdits, `NonSymmetricSparseEdits, `SchlafliGap,
    `HiddenPairRealizations, `SparseRealizationComplexity, `RankTwoPSDCompletion,
    `NeuralInterventions,
    `SharedInterventions, `SilentQueries,
    `OrthogonalEmbeddability,
    `CycleClosure, `FourCut, `FiveCut, `CubicLabels, `QuadrilateralPorts, `CycleSign, `CycleFlex,
    `AxisLinearPatches, `RepresentationCollisions,
    `BagPhases, `TokenOrder, `DirectionalDiameter, `ReflectPlaquette, `FiveLineObstruction, `TwoSeparator, `TriangleCuts, `AdjacentPair,
    `OrthogonalGuards, `ProjectiveArithmetic, `ProjectiveChart, `BoundedOrthogonality,
    `SparseEditHardness, `HardnessFeasibility, `PhysicalAffine, `PositiveStar,
    `MatroidOrthogonality, `OrthogonalConventions, `DawarShahCounterexamples,
    `OrthogonalRealizationSpaces,
    `CountableOrthogonality, `OrthogonalChain, `DegreeFourChain, `BoundedArithmetic, `DegreeFourCells,
    `IncidenceCompilation, `SharedIncidenceGeometry, `OrthogonalGluing, `SquareFreeCanonicity,
    `HermitianOrthogonality, `QutritContexts, `QutritSatisfiability, `BasisBound, `DegreeFourPSD,
    `OrthogonalCycleObstructions,
    `OrthogonalCycleStability,
    `SharedPerturbation,
    `WidthThreeFixedAlphabet,
    `GramGap,
    `PerlesOrthogonality,
    `ForcedExtra,
    `PriorityCapacity,
    `PlanarElimination,
    `StrictSegmentDegree, `CommonSupports, `GapBase, `GapDefs, `SimultaneousGaps, `GapSeparation, `PlanarGap, `ListThresholds,
    `GapArithmetic, `GapTheorem, `RowCovers, `HyperGap,
    `K4nConflict, `K8Conflict,
    `VerificationBounds, `RankTwoTheta, `ActivationCertificates, `WidthTwoReLU, `CollisionFloor, `SyntheticAxis,
    `GroundedResidual,
    `CoupledAttention, `AttentionMinimum,
    `CertifiedEditDistance,
    `OptionalCycles,
    `RangeSpanningForest,
    `CraigDobrushin, `OnsiteQuartic, `CraigGeometry]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let owners := env.header.moduleNames.map fun module =>
    libraries.findIdx? (·.isPrefixOf module)
  let declarations := env.constants.fold
      (init := Array.replicate libraries.size (#[] : Array Name)) fun groups name info =>
    if info.isUnsafe then groups
    else
      match (env.getModuleIdxFor? name).bind (fun index => owners[index.toNat]!) with
      | some owner => groups.modify owner (·.push name)
      | none => groups
  -- Every reused dependency has already passed the same allowlist.
  let mut visited : CollectAxioms.State := {}
  for (library, names) in libraries.zip declarations do
    if names.isEmpty then
      throwError m!"No declarations found in {library}"
    for name in names do
      let (_, checked) := ((CollectAxioms.collect name).run env).run visited
      for axiomName in checked.axioms do
        unless allowed.contains axiomName do
          throwError m!"{name} depends on unsupported axiom {axiomName}"
      visited := checked
    logInfo m!"Audited {names.size} declarations in {library}"

#audit_research
