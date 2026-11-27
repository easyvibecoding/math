import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! Structural girth arguments, independent of the colors used by the paths. -/

namespace SudokuGirth

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def LongCycles (k : Nat) : Prop := ∀ v (p : G.Walk v v), p.IsCycle → k ≤ p.length

theorem small_induced_forest {k : Nat} (h : LongCycles G k) (s : Finset V)
    (hs : s.card < k) : (G.induce (s : Set V)).IsAcyclic := by
  classical
  intro v p hp
  let incl : G.induce (s : Set V) →g G := ⟨Subtype.val, fun e => e⟩
  have hm := h v.val (p.map incl) (hp.map (show Function.Injective incl from Subtype.val_injective))
  rw [Walk.length_map] at hm
  have len := hp.support_nodup.length_le_card
  have : p.length ≤ s.card := by simpa using len
  omega

theorem induced_acyclic_of_subset {s t : Set V} (h : s ⊆ t)
    (ht : (G.induce t).IsAcyclic) : (G.induce s).IsAcyclic := by
  intro v p hp
  let incl := G.induceHomOfLE h
  exact ht (p.map incl.toHom) (hp.map incl.injective)

def AtMostOneNeighbor (v : V) : Prop := ∀ ⦃u w⦄, G.Adj v u → G.Adj v w → u = w

theorem adjacent_on_path_eq_snd (hG : G.IsAcyclic) {u v w : V} {p : G.Walk u v}
    (hp : p.IsPath) (adj : G.Adj u w) (mem : w ∈ p.support) : w = p.snd := by
  classical
  have short : (Walk.cons adj Walk.nil).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨by simp, by simpa using G.ne_of_adj adj⟩
  have q : p.takeUntil w mem = Walk.cons adj Walk.nil :=
    congrArg Subtype.val (hG.path_unique ⟨_, hp.takeUntil mem⟩ ⟨_, short⟩)
  have spec := p.take_spec mem
  rw [q] at spec
  simpa using congrArg (fun f : G.Walk u v => f.snd) spec

theorem longest_path_start_is_leaf (hG : G.IsAcyclic) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (maximal : ∀ x y (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    AtMostOneNeighbor G u := by
  have mem : ∀ w, G.Adj u w → w ∈ p.support := by
    intro w hw
    by_contra hn
    have hq : (p.cons (G.symm hw)).IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hp, hn⟩
    have hm := maximal w v _ hq
    simp at hm
  intro x y hx hy
  exact (adjacent_on_path_eq_snd G hG hp hx (mem x hx)).trans
    (adjacent_on_path_eq_snd G hG hp hy (mem y hy)).symm

theorem acyclic_leaf_away_from [Fintype V] (hG : G.IsAcyclic) (root : V)
    (other : ∃ v, v ≠ root) : ∃ v, v ≠ root ∧ AtMostOneNeighbor G v := by
  classical
  by_cases anEdge : ∃ a b, G.Adj a b
  · obtain ⟨a, b, hab⟩ := anEdge
    let attainable : Nat → Prop := fun l => ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧ p.length = l
    letI : DecidablePred attainable := Classical.decPred _
    have unit : (Walk.cons hab Walk.nil).IsPath := by
      exact (Walk.cons_isPath_iff _ _).mpr ⟨by simp, by simpa using G.ne_of_adj hab⟩
    have size : 1 ≤ Fintype.card V := by
      have l := unit.length_lt
      simpa using Nat.le_of_lt l
    obtain ⟨x, y, p, hp, len⟩ := Nat.findGreatest_spec (P := attainable) size
      ⟨a, b, _, unit, rfl⟩
    have maximal : ∀ s t (q : G.Walk s t), q.IsPath → q.length ≤ p.length := by
      intro s t q hq
      rw [len]
      exact Nat.le_findGreatest (P := attainable) (Nat.le_of_lt hq.length_lt) ⟨s,t,q,hq,rfl⟩
    have positive : 0 < p.length := by
      have h := maximal a b _ unit
      simpa using h
    have distinct : x ≠ y := by
      rintro rfl
      have nil : p = Walk.nil := (hG.path_unique ⟨p,hp⟩ ⟨Walk.nil, by simp⟩ |> congrArg Subtype.val)
      simp [nil] at positive
    by_cases hx : x = root
    · refine ⟨y, by rintro rfl; exact distinct hx, ?_⟩
      exact longest_path_start_is_leaf G hG hp.reverse (fun s t q hq => by simpa using maximal s t q hq)
    · exact ⟨x, hx, longest_path_start_is_leaf G hG hp maximal⟩
  · obtain ⟨v, hv⟩ := other
    exact ⟨v, hv, fun {u _} hu _ => (anEdge ⟨v,u,hu⟩).elim⟩

theorem cycle_two_neighbors [DecidableEq V] {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) (x : V) (hx : x ∈ p.support) :
    ∃ a b, a ∈ p.support ∧ b ∈ p.support ∧ G.Adj x a ∧ G.Adj x b ∧ a ≠ b := by
  let q := p.rotate hx
  have hq : q.IsCycle := hp.rotate hx
  have nz : ¬ q.Nil := by
    rw [Walk.not_nil_iff_lt_length]
    exact lt_of_lt_of_le (by decide : 0 < 3) hq.three_le_length
  have supp : ∀ z ∈ q.support, z ∈ p.support := by
    intro z hz
    rw [q.support_eq_cons] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact List.mem_of_mem_tail (((p.support_rotate hx).perm.mem_iff).mp hz)
  exact ⟨q.snd, q.penultimate, supp _ (q.getVert_mem_support 1),
    supp _ (q.getVert_mem_support _), Walk.adj_snd nz, G.symm (Walk.adj_penultimate nz),
    hq.snd_ne_penultimate⟩

/-- Every internal path vertex has just its immediate predecessor and successor
    as possible neighbors. `vertices` is injective on the specified segment. -/
def IsStretchPath (vertices : Nat → V) (len : Nat) : Prop :=
  Set.InjOn vertices {i | i ≤ len} ∧
    ∀ i, 0 < i → i < len → ∀ w, G.Adj (vertices i) w →
      w = vertices (i - 1) ∨ w = vertices (i + 1)

theorem stretch_path_on_cycle [DecidableEq V] {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) {vertices : Nat → V} {len t : Nat} (path : IsStretchPath G vertices len)
    (pos : 0 < t) (inside : t < len) (visit : vertices t ∈ p.support) : len ≤ p.length := by
  have around : ∀ i, 0 < i → i < len → vertices i ∈ p.support →
      vertices (i - 1) ∈ p.support ∧ vertices (i + 1) ∈ p.support := by
    intro i it il hi
    obtain ⟨a,b,ha,hb,adjA,adjB,ne⟩ := cycle_two_neighbors G hp (vertices i) hi
    rcases path.2 i it il a adjA with ea | ea <;> rcases path.2 i it il b adjB with eb | eb
    · exact (ne (ea.trans eb.symm)).elim
    · exact ⟨ea ▸ ha, eb ▸ hb⟩
    · exact ⟨eb ▸ hb, ea ▸ ha⟩
    · exact (ne (ea.trans eb.symm)).elim
  have forward : ∀ d, t + d ≤ len → vertices (t + d) ∈ p.support := by
    intro d
    induction d with
    | zero => intro _; simpa using visit
    | succ d ih =>
      intro hd
      have hn := (around (t + d) (by omega) (by omega) (ih (by omega))).2
      simpa [Nat.add_assoc] using hn
  have backward : ∀ d, d ≤ t → vertices (t - d) ∈ p.support := by
    intro d
    induction d with
    | zero => simpa using visit
    | succ d ih =>
      intro hd
      have hn := (around (t - d) (by omega) (by omega) (ih (by omega))).1
      rwa [show t - d - 1 = t - (d + 1) by omega] at hn
  let f : Fin (len + 1) → V := fun i => vertices i.val
  have injective : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    exact path.1 (by change i.val ≤ len; have := i.isLt; omega)
      (by change j.val ≤ len; have := j.isLt; omega) eq
  have card : (Finset.univ.image f).card = len + 1 := by
    rw [Finset.card_image_of_injective _ injective]
    simp
  have sub : Finset.univ.image f ⊆ p.support.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply List.mem_toFinset.mpr
    change vertices i.val ∈ p.support
    have ih := i.isLt
    by_cases h : t ≤ i.val
    · have hmem := forward (i.val - t) (by omega)
      rwa [show t + (i.val - t) = i.val by omega] at hmem
    · have hmem := backward (t - i.val) (by omega)
      rwa [show t - (t - i.val) = i.val by omega] at hmem
  have h := Finset.card_le_card sub
  rw [card] at h
  have h' := List.toFinset_card_le p.support
  rw [Walk.length_support] at h'
  omega

theorem stretch_girth [DecidableEq V] (internal : V → Prop) (k : Nat)
    (matching : ∀ v a b, ¬ internal v → ¬ internal a → ¬ internal b →
      G.Adj v a → G.Adj v b → a = b)
    (segment : ∀ v, internal v → ∃ vertices len t, k ≤ len ∧ 0 < t ∧ t < len ∧
      vertices t = v ∧ IsStretchPath G vertices len) : LongCycles G k := by
  intro v p hp
  have hit : ∃ x ∈ p.support, internal x := by
    by_contra no
    have old : ∀ x ∈ p.support, ¬ internal x := fun x hx hi => no ⟨x,hx,hi⟩
    obtain ⟨a,b,ha,hb,va,vb,ne⟩ := cycle_two_neighbors G hp v p.start_mem_support
    exact ne (matching v a b (old v p.start_mem_support) (old a ha) (old b hb) va vb)
  obtain ⟨x,hx,inside⟩ := hit
  obtain ⟨vertices,len,t,hk,ht,ht',eq,path⟩ := segment x inside
  exact hk.trans (stretch_path_on_cycle G hp path ht ht' (eq.symm ▸ hx))

/- Per-path closing of the pins. Predecessors are a permutation with no contact
   with a free path edge, whose right index could be `i` or `i+1`. -/
def cyclicPrevious (r i : Nat) : Nat := if i = 0 then r - 1 else i - 1

theorem previous_pin_valid (r i : Nat) (hr : 3 ≤ r) (hi : i < r) :
    cyclicPrevious r i < r ∧ cyclicPrevious r i ≠ i ∧ cyclicPrevious r i ≠ i + 1 := by
  unfold cyclicPrevious
  split <;> omega

theorem previous_pin_injective (r : Nat) :
    Set.InjOn (cyclicPrevious r) {i | i < r} := by
  intro i hi j hj eq
  change i < r at hi
  change j < r at hj
  unfold cyclicPrevious at eq
  split at eq <;> split at eq <;> omega

end SudokuGirth
