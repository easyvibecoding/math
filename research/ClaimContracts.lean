import WidthTwoReLU
import WidthThreeFixedAlphabet
import CollisionFloor
import SyntheticAxis
import Lean

open Lean Elab Command
open WidthTwoReLU
open scoped BigOperators

set_option autoImplicit false

private def resolveTheorem (decl : Syntax) : CoreM TheoremVal := do
  let name ← realizeGlobalConstNoOverloadWithInfo decl
  let .thmInfo info ← getConstInfo name
    | throwErrorAt decl "claim contract requires a theorem declaration"
  return info

/-- Check the type of an exported theorem and report its claim ID for the index checker. -/
elab "#claim " id:str decl:ident " : " signature:term : command => do
  let name ← liftTermElabM do
    let info ← resolveTheorem decl
    let expected ← Term.elabType signature
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then
      throwErrorAt signature "claim contract has unresolved metavariables"
    -- Rename universes by occurrence, preserving independence of distinct levels.
    let actualParams := (collectLevelParams {} info.type).params
    let expectedParams := (collectLevelParams {} expected).params
    let actual := info.type.instantiateLevelParams actualParams.toList
      (expectedParams.toList.map Level.param)
    unless actualParams.size == expectedParams.size && (← Meta.isDefEq actual expected) do
      throwErrorAt signature m!"contract for {info.name} disagrees with theorem type\n{info.type}"
    pure info.name
  logInfoAt id m!"claim-contract {id.getString} {name}"

private def usesAcrossBoundary (env : Environment) (sourceModule : ModuleIdx)
    (source target : Name) : Bool := Id.run do
  let mut pending := [source]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name :: rest := pending | return false
    pending := rest
    if name == target then return true
    if seen.contains name || env.getModuleIdxFor? name != some sourceModule then continue
    seen := seen.insert name
    if let some value := (env.find? name).bind (·.value? (allowOpaque := true)) then
      pending := value.getUsedConstants.toList ++ pending
  return false

/-- Check a proof-term dependency across modules, following helpers in the source module. -/
elab "#claim_uses " source:ident target:ident : command => do
  let (sourceName, targetName) ← liftTermElabM do
    pure ((← resolveTheorem source).name, (← resolveTheorem target).name)
  let env ← getEnv
  let some sourceModule := env.getModuleIdxFor? sourceName
    | throwErrorAt source "claim dependency must start at an imported theorem"
  if env.getModuleIdxFor? targetName == some sourceModule then
    throwErrorAt target "claim dependency must cross a module boundary"
  unless usesAcrossBoundary env sourceModule sourceName targetName do
    throwErrorAt target m!"proof of {sourceName} does not use {targetName} through local definitions"
  logInfoAt source m!"claim-uses {sourceName} {targetName}"

universe u v w

#claim "RELU2.CARRIERS" WidthTwoReLU.carrier_count :
  ∀ (C : Carrier) (layers : List AffineLayer),
    (carriers C layers).length = 1 + 2 * layers.length

#claim "RELU2.CARRIERS" WidthTwoReLU.evaluate_on_carrier :
  ∀ (C : Carrier) (t : ℝ) (layers : List AffineLayer),
    ∃ K ∈ carriers C layers, ∃ s, evaluate C t layers = K.at s

#claim "RELU2.CARRIERS" WidthTwoReLU.interval_image_preconnected :
  ∀ (C : Carrier) (layers : List AffineLayer),
    IsPreconnected ((fun t => evaluate C t layers) '' Set.Icc (0 : ℝ) 1)

#claim "RELU2.CARRIERS" WidthTwoReLU.closed_piece_count :
  ∀ {X : Type u} {I : Type v} {L : Type w} [TopologicalSpace X] [Fintype I] [Fintype L]
    [Nontrivial I] (piece : I → Set X) (line : L → Set X) (support : I → L),
    (∀ i, IsClosed (piece i)) → (∀ i, (piece i).Nonempty) → IsPreconnected (⋃ i, piece i) →
    (∀ i, piece i ⊆ line (support i)) →
    (∀ i j, i ≠ j → support i = support j → Disjoint (piece i) (piece j)) →
    (∀ l m, l ≠ m → (line l ∩ line m).Subsingleton) →
    Fintype.card I ≤ Fintype.card L * Fintype.card L

#claim "RELU2.FIRST-EXIT" WidthTwoReLU.all_active_or_first_exit :
  ∀ (p : Point) (layers : List AffineLayer), AllActive p layers ∨
    ∃ pre A post, layers = pre ++ A :: post ∧ AllActive p pre ∧
      (let q := A.affine (pre.foldl (fun y B => B.affine y) p)
       q.1 < 0 ∨ q.2 < 0)

#claim "RELU2.FIRST-EXIT" WidthTwoReLU.run_through_first_exit :
  ∀ (p : Point) (pre post : List AffineLayer) (A : AffineLayer), AllActive p pre →
    (pre ++ A :: post).foldl (fun q B => B.eval q) p =
      post.foldl (fun q B => B.eval q) (A.eval (pre.foldl (fun q B => B.affine q) p))

#claim "RELU2.FIRST-EXIT" WidthTwoReLU.affineLayer_eval_on_axis :
  ∀ {p : Point} {A : AffineLayer},
    ((A.affine p).1 ≤ 0 ∨ (A.affine p).2 ≤ 0) →
    (A.eval p).1 = 0 ∨ (A.eval p).2 = 0

#claim "RELU2.DIGIT-ACCUMULATOR" WidthTwoReLU.runDigits_correct :
  ∀ (ds : List (Bool × ℝ)) (charge : ℝ), (∀ d ∈ ds, 0 ≤ d.2) →
    0 ≤ charge → charge + weightSum ds ≤ 1 →
    runDigits (ds.map Prod.snd) (digits ds + charge / digitScale ds.length) =
      charge + chosenSum ds

#claim "RELU2.DIGIT-ACCUMULATOR" WidthTwoReLU.digit_zero_iff :
  ∀ (ds : List (Bool × ℝ)) (target : ℝ), (∀ d ∈ ds, 0 ≤ d.2) →
    weightSum ds ≤ 1 →
    (runDigits (ds.map Prod.snd) (digits ds) - target = 0 ↔ chosenSum ds = target)

#claim "RELU3.FIXED-ALPHABET" WidthThreeFixedAlphabet.compile_uses_alphabet :
  ∀ (weights : List (List Bool)) (target : List Bool),
    (WidthThreeFixedAlphabet.compile weights target).all WidthThreeFixedAlphabet.layerOK = true ∧
      WidthThreeFixedAlphabet.rowOK WidthThreeFixedAlphabet.readout = true

#claim "RELU3.FIXED-ALPHABET" WidthThreeFixedAlphabet.network_zero_iff_unique_word :
  ∀ (weights : List (List Bool)) (target : List Bool) {x : ℝ}, 0 ≤ x →
    (WidthThreeFixedAlphabet.network weights target x = 0 ↔
      ∃! word : List Bool, word.length = weights.length ∧
        WidthThreeFixedAlphabet.selectedSum (weights.map WidthThreeFixedAlphabet.littleEndian) word =
          WidthThreeFixedAlphabet.bigEndian target ∧ WidthThreeFixedAlphabet.encode word (1 / 2) = x)

#claim "RELU3.FIXED-ALPHABET" WidthThreeFixedAlphabet.network_constant_one_of_no_word :
  ∀ (weights : List (List Bool)) (target : List Bool) {x : ℝ}, 0 ≤ x →
    (∀ word : List Bool, word.length = weights.length →
      WidthThreeFixedAlphabet.selectedSum (weights.map WidthThreeFixedAlphabet.littleEndian) word ≠
        WidthThreeFixedAlphabet.bigEndian target) →
    WidthThreeFixedAlphabet.network weights target x = 1

#claim "QUANT.FLOOR" CollisionFloor.empirical_floor_le :
  ∀ {Code : Type u} (codes : Finset Code) (negative positive : Code → ℕ)
    (prediction : Code → Bool),
    (∑ code ∈ codes, min (negative code) (positive code)) ≤
      ∑ code ∈ codes, CollisionFloor.groupErrors (prediction code) (negative code) (positive code)

#claim "QUANT.FLOOR" CollisionFloor.empirical_floor_attained :
  ∀ {Code : Type u} (codes : Finset Code) (negative positive : Code → ℕ),
    (∑ code ∈ codes,
      CollisionFloor.groupErrors (CollisionFloor.majority (negative code) (positive code))
        (negative code) (positive code)) =
      ∑ code ∈ codes, min (negative code) (positive code)

#claim "QUANT.COARSEN" CollisionFloor.map_floor_le :
  ∀ {Fine : Type u} {Coarse : Type v} [DecidableEq Coarse] (fine : Finset Fine)
    (coarsen : Fine → Coarse) (negative positive : Fine → ℕ),
    (∑ code ∈ fine, min (negative code) (positive code)) ≤
      ∑ bin ∈ fine.image coarsen, min (∑ code ∈ fine with coarsen code = bin, negative code)
        (∑ code ∈ fine with coarsen code = bin, positive code)

#claim "BRIDGE.AXIS-THRESHOLD" SyntheticAxis.zero_reachable_iff :
  ∀ r : ℝ, 0 ≤ r → r ≤ 3 / 2 →
    ((∃ u : ℝ, 1 - r ≤ u ∧ u ≤ 1 + r ∧ SyntheticAxis.score u = 0) ↔ 1 ≤ r)

#claim_uses SyntheticAxis.zero_reachable_iff WidthTwoReLU.run_through_first_exit
#claim_uses SyntheticAxis.zero_reachable_iff WidthTwoReLU.affineLayer_eval_on_axis
