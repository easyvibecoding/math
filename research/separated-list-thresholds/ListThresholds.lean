import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic for separated-list thresholds. The rational variables are sizes of
support classes after the intersection graph has been put in the stated form.
The results apply to nonnegative rational sizes, including zero.
-/

namespace ListThresholds

/-- Weights in order on ac, bd, abr, ads, ars, pqrs, bcq.
The upper bounds are precisely the disjoint pairs used by these covers. -/
def CyclePacking (Q a b c d p q r s : ℚ) : Prop :=
  ∃ A B C D w u v : ℚ,
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ w ∧ 0 ≤ u ∧ 0 ≤ v ∧
    A ≤ a*c ∧ B ≤ b*d ∧ C ≤ b*r ∧ D ≤ d*s ∧
    C+w ≤ a*r ∧ D+w ≤ a*s ∧ w+u ≤ r*s ∧
    u ≤ p*q ∧ u ≤ p*r ∧ u ≤ p*s ∧ u ≤ q*r ∧ u ≤ q*s ∧
    v ≤ b*q ∧ v ≤ c*q ∧ Q^2/2 ≤ A+B+C+D+w+u+v

/-- A lower bound for the weight on pqrs and bcq, in the small-a case. -/
private lemma extras {Q a b c d p q r s : ℚ}
    (ha : 2*a ≤ Q) (hb : b ≤ a) (hc : c ≤ a) (hd : d ≤ b)
    (hd0 : 0 ≤ d) (hc0 : 0 ≤ c)
    (hp : p = Q-a-b) (hq : q = Q-a-d) (hr : r = Q-c-d) (hs : s = Q-c-b) :
    (Q-a)*(Q-2*a) ≤ d*(Q-a-c) +
      min (p*q) (min (p*s) (r*(Q-a-c))) + min b c*q := by
  let X := Q-2*a
  have hx : 0 ≤ X := sub_nonneg.mpr ha
  have px : X ≤ p := by unfold X; linarith
  have qx : X ≤ q := by unfold X; linarith
  have rx : X ≤ r := by unfold X; linarith
  have sx : X ≤ s := by unfold X; linarith
  have tx : X ≤ Q-a-c := by unfold X; linarith
  have p0 := hx.trans px
  have q0 := hx.trans qx
  have s0 := hx.trans sx
  have t0 := hx.trans tx
  rcases le_total b c with h | h
  · rw [min_eq_left h]
    have hu : p*X ≤ min (p*q) (min (p*s) (r*(Q-a-c))) := by
      exact le_min (mul_le_mul_of_nonneg_left qx p0) (le_min
        (mul_le_mul_of_nonneg_left sx p0)
        (mul_le_mul (by linarith : p ≤ r) tx hx (hx.trans rx)))
    have hv := mul_le_mul_of_nonneg_left qx (hd0.trans hd)
    have htotal : (Q-a)*(Q-2*a) = p*X + b*X := by rw [hp]; unfold X; ring
    linarith only [htotal, hu, hv, mul_nonneg hd0 t0]
  · rw [min_eq_right h]
    have hu : X*(Q-a-c-d) ≤ min (p*q) (min (p*s) (r*(Q-a-c))) := by
      refine le_min ?_ (le_min ?_ ?_)
      · exact (mul_le_mul_of_nonneg_left (by linarith : Q-a-c-d ≤ q) hx).trans
          (mul_le_mul_of_nonneg_right px q0)
      · exact (mul_le_mul_of_nonneg_left (by linarith : Q-a-c-d ≤ s) hx).trans
          (mul_le_mul_of_nonneg_right px s0)
      · exact (mul_le_mul_of_nonneg_left (by linarith : Q-a-c-d ≤ Q-a-c) hx).trans
          (mul_le_mul_of_nonneg_right rx t0)
    have hv := mul_le_mul_of_nonneg_left qx hc0
    linarith only [hu, hv, mul_le_mul_of_nonneg_left tx hd0,
      show (Q-a)*(Q-2*a) = d*X + X*(Q-a-c-d) + c*X by unfold X; ring]

/-- For the four-cycle normal form, including missing edges, the packing has
weight at least half the square of the common list size. -/
theorem cycle_weights {Q a b c d p q r s : ℚ}
    (hb : b ≤ a) (hc : c ≤ a) (hd : d ≤ b) (hd0 : 0 ≤ d) (hc0 : 0 ≤ c)
    (hp0 : 0 ≤ p) (hp : p = Q-a-b) (hq : q = Q-a-d)
    (hr : r = Q-c-d) (hs : s = Q-c-b) : CyclePacking Q a b c d p q r s := by
  have hb0 := hd0.trans hd
  have ha0 := hb0.trans hb
  have hQ : 0 ≤ Q := by linarith
  have pq : p ≤ q := by linarith
  have ps : p ≤ s := by linarith
  have qr : q ≤ r := by linarith
  have sr : s ≤ r := by linarith
  have hq0 := hp0.trans pq
  have hr0 := hq0.trans qr
  have hs0 := hp0.trans ps
  have build (w u v : ℚ)
      (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (war : w ≤ (a-b)*r) (was : w ≤ (a-d)*s) (wrs : w+u ≤ r*s)
      (upq : u ≤ p*q) (ups : u ≤ p*s) (vbq : v ≤ b*q) (vcq : v ≤ c*q)
      (mass : Q^2/2 ≤ a*c+b*d+b*r+d*s+w+u+v) : CyclePacking Q a b c d p q r s := by
    refine ⟨a*c, b*d, b*r, d*s, w, u, v, mul_nonneg ha0 hc0, mul_nonneg hb0 hd0,
      mul_nonneg hb0 hr0, mul_nonneg hd0 hs0, hw, hu, hv, le_rfl, le_rfl, le_rfl, le_rfl,
      ?_, ?_, wrs, upq, ?_, ups, ?_, ?_, vbq, vcq, mass⟩
    · linarith only [war]
    · linarith only [was]
    · exact upq.trans (mul_le_mul_of_nonneg_left qr hp0)
    · exact ups.trans (mul_le_mul pq sr hs0 hq0)
    · exact ups.trans (mul_le_mul_of_nonneg_right pq hs0)
  rcases le_total Q (a+c) with h | h
  · refine build (r*s) 0 0 (mul_nonneg hr0 hs0) le_rfl le_rfl ?_ ?_ (by simp)
      (mul_nonneg hp0 hq0) (mul_nonneg hp0 hs0) (mul_nonneg hb0 hq0)
      (mul_nonneg hc0 hq0) ?_
    · rw [mul_comm r s]
      exact mul_le_mul_of_nonneg_right (by linarith) hr0
    · exact mul_le_mul_of_nonneg_right (by linarith) hs0
    · rw [hr, hs]
      linarith only [sq_nonneg (Q-2*c), mul_le_mul_of_nonneg_right hc hc0]
  · have t0 : 0 ≤ Q-a-c := by linarith
    have war := mul_nonneg (sub_nonneg.mpr hb) hr0
    have was : (a-b)*r ≤ (a-d)*s := by
      rw [hr, hs]
      linarith only [mul_nonneg (sub_nonneg.mpr hd) t0]
    have hrs : r*s = (a-b)*r + r*(Q-a-c) := by rw [hs]; ring
    have mass : a*c+b*d+b*r+d*s+(a-b)*r = Q*a+d*(Q-a-c) := by rw [hr, hs]; ring
    rcases le_total Q (2*a) with big | small
    · refine build ((a-b)*r) 0 0 war le_rfl le_rfl le_rfl was ?_
        (mul_nonneg hp0 hq0) (mul_nonneg hp0 hs0) (mul_nonneg hb0 hq0)
        (mul_nonneg hc0 hq0) ?_
      · linarith only [hrs, mul_nonneg hr0 t0]
      · linarith only [mass, mul_le_mul_of_nonneg_left big hQ, mul_nonneg hd0 t0]
    · let u := min (p*q) (min (p*s) (r*(Q-a-c)))
      have hu : 0 ≤ u := le_min (mul_nonneg hp0 hq0)
        (le_min (mul_nonneg hp0 hs0) (mul_nonneg hr0 t0))
      refine build ((a-b)*r) u (min b c*q) war hu (mul_nonneg (le_min hb0 hc0) hq0)
        le_rfl was ?_ (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hq0) ?_
      · rw [hrs]
        exact add_le_add le_rfl ((min_le_right _ _).trans (min_le_right _ _))
      · unfold u
        linarith only [mass, sq_nonneg (Q-2*a), extras small hb hc hd hd0 hc0 hp hq hr hs]

/-- The isolated class has size Q and belongs to every cover. The other
classes of each cover are h, ab, ac, bc, ap, pqr, in this order. -/
def TrianglePacking (Q h a b c p q r : ℚ) : Prop :=
  ∃ H A B C U V : ℚ,
    0 ≤ H ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ U ∧ 0 ≤ V ∧
    H ≤ Q*h ∧ A+B+U ≤ Q*a ∧ A+C ≤ Q*b ∧ B+C ≤ Q*c ∧
    U+V ≤ Q*p ∧ V ≤ Q*q ∧ V ≤ Q*r ∧
    U ≤ a*p ∧ V ≤ p*q ∧ V ≤ p*r ∧ V ≤ q*r ∧ Q^2/2 ≤ H+A+B+C+U+V

private lemma triangle_tail {Q y q r : ℚ}
    (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h₁ : Q-2*y ≤ q) (h₂ : Q-2*y ≤ r) (h₃ : 2*Q-3*y ≤ q+r) :
    Q^2/2 ≤ Q*y+q*r := by
  rcases le_total Q (2*y) with h | h
  · linarith only [mul_le_mul_of_nonneg_left h hQ, mul_nonneg hq hr]
  · linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h), sq_nonneg (Q-2*y)]

private lemma triangle_head {Q L a p q r : ℚ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hr0 : 0 ≤ r)
    (hp : p = Q-L) (hq : Q-(a+L) ≤ q) (hr : Q-(a+L) ≤ r) :
    Q^2/2 ≤ Q*L+a*p+q*r := by
  rcases le_total p a with h | h
  · rw [sub_eq_iff_eq_add.mp (show Q - L = p from hp.symm)]
    linarith only [mul_le_mul_of_nonneg_right h hp0, mul_nonneg hq0 hr0, sq_nonneg L, sq_nonneg p]
  · have hy : 0 ≤ Q-(a+L) := by linarith
    have ht := mul_le_mul hq hr hy hq0
    rw [hp]
    linarith only [ht, sq_nonneg (a-L), sq_nonneg (Q-(a+L)), sq_nonneg (a+L)]

/-- For the triangle and isolated vertex normal form, all pair capacities
are respected while achieving at least Q²/2. -/
theorem triangle_weights {Q h a b c p q r : ℚ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hr0 : 0 ≤ r) (hp : p = Q-h-b-c) (hq : q = Q-h-a-c) (hr : r = Q-h-a-b) :
    TrianglePacking Q h a b c p q r := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have rq : r ≤ q := by linarith
  have qp : q ≤ p := by linarith
  have pQ : p ≤ Q := by linarith
  have hq0 := hr0.trans rq
  have hp0 := hq0.trans qp
  have hQ := hp0.trans pQ
  have build (A B C U : ℚ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hU : 0 ≤ U)
      (ca : A+B+U ≤ Q*a) (cb : A+C ≤ Q*b) (cc : B+C ≤ Q*c)
      (cap : U ≤ a*p) (mass : Q^2/2 ≤ Q*h+A+B+C+U+q*r) :
      TrianglePacking Q h a b c p q r := by
    refine ⟨Q*h, A, B, C, U, q*r, mul_nonneg hQ hh, hA, hB, hC, hU,
      mul_nonneg hq0 hr0, le_rfl, ca, cb, cc, ?_, ?_, ?_, cap, ?_, ?_, le_rfl, mass⟩
    · have hs := mul_le_mul qp (show r ≤ Q-a by linarith) hr0 hp0
      linarith only [hs, cap]
    · rw [mul_comm q r]
      exact mul_le_mul_of_nonneg_right (rq.trans (qp.trans pQ)) hq0
    · exact mul_le_mul_of_nonneg_right (qp.trans pQ) hr0
    · exact mul_le_mul qp rq hr0 hp0
    · exact mul_le_mul_of_nonneg_right qp hr0
  rcases le_total (b+c) a with big | small
  · let U := min (a*p) (Q*(a-b-c))
    have hu : 0 ≤ U := le_min (mul_nonneg ha hp0) (mul_nonneg hQ (by linarith))
    refine build (Q*b) (Q*c) 0 U (mul_nonneg hQ hb) (mul_nonneg hQ hc) le_rfl hu
      ?_ (by simp) (by simp) (min_le_left _ _) ?_
    · linarith only [show U ≤ Q*(a-b-c) from min_le_right _ _]
    · rcases min_choice (a*p) (Q*(a-b-c)) with e | e
      · unfold U
        rw [e]
        have bound := triangle_head (Q := Q) (L := h+b+c) (a := a)
          hp0 hq0 hr0 (by linarith) (by linarith) (by linarith)
        linarith only [bound]
      · unfold U
        rw [e]
        have bound := triangle_tail (y := h+a) hQ hq0 hr0
          (by linarith) (by linarith) (by linarith)
        linarith only [bound]
  · refine build (Q*(a+b-c)/2) (Q*(a+c-b)/2) (Q*(b+c-a)/2) 0
      (div_nonneg (mul_nonneg hQ (by linarith)) (by decide))
      (div_nonneg (mul_nonneg hQ (by linarith)) (by decide))
      (div_nonneg (mul_nonneg hQ (by linarith)) (by decide))
      le_rfl (by apply le_of_eq; ring) (by apply le_of_eq; ring) (by apply le_of_eq; ring)
      (mul_nonneg ha hp0) ?_
    have bound := triangle_tail (y := h+(a+b+c)/2) hQ hq0 hr0
      (by linarith) (by linarith) (by linarith)
    linarith only [bound]

/-- Opposite groups of a balanced four-cycle give exactly this many rows.
Natural division implements the ceiling on the right. -/
theorem cycle_sharp (Q : ℕ) :
    (Q/2)^2 + (Q-Q/2)^2 = (Q^2+1)/2 := by
  have e : Q = Q/2 + Q/2 ∨ Q = Q/2 + Q/2 + 1 := by omega
  rcases e with h | h
  · have he : Q-Q/2 = Q/2 := by omega
    rw [he]
    have sq : Q^2 = 4*(Q/2)^2 := by
      calc
        _ = (Q/2 + Q/2)^2 := congrArg (fun x : ℕ => x^2) h
        _ = _ := by ring
    omega
  · have he : Q-Q/2 = Q/2+1 := by omega
    rw [he]
    have sq : Q^2 = 4*(Q/2)^2+4*(Q/2)+1 := by
      calc
        _ = (Q/2 + Q/2 + 1)^2 := congrArg (fun x : ℕ => x^2) h
        _ = _ := by ring
    have add : (Q/2+1)^2 = (Q/2)^2+2*(Q/2)+1 := by ring
    omega

/-- The one-edge row count is bounded below for every overlap h. -/
theorem single_edge_min (m Q h : ℕ) (hh : h ≤ Q) :
    Q^(m-3)*((3*Q^2+3)/4) ≤ Q^(m-3)*(h*Q+(Q-h)^2) := by
  apply Nat.mul_le_mul_left
  let k := Q-h
  have eq : Q = h+k := by unfold k; omega
  change (3*Q^2+3)/4 ≤ h*Q+k^2
  rw [eq]
  have bound : 3*(h+k)^2 ≤ 4*(h*(h+k)+k^2) := by
    rcases le_total h k with hk | hk
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd]
      linarith only [Nat.zero_le (d^2)]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd]
      linarith only [Nat.zero_le (d^2)]
  omega

/-- Equality holds at the floor of half the list size, for every m. -/
theorem single_edge_sharp (m Q : ℕ) :
    Q^(m-3)*(Q/2*Q+(Q-Q/2)^2) = Q^(m-3)*((3*Q^2+3)/4) := by
  apply congrArg (Q^(m-3) * ·)
  let k := Q/2
  have e : Q = k+k ∨ Q = k+k+1 := by unfold k; omega
  change k*Q+(Q-k)^2 = (3*Q^2+3)/4
  rcases e with h | h
  · have he : Q-k = k := by omega
    rw [he, h]
    have eq : 3*(k+k)^2 = 4*(k*(k+k)+k^2) := by ring
    omega
  · have he : Q-k = k+1 := by omega
    rw [he, h]
    have eq : 3*(k+k+1)^2+1 = 4*(k*(k+k+1)+(k+1)^2) := by ring
    omega

/-- The two bounds on nonuniform four-point lists, for j=2 and k=3,4. -/
theorem nonuniform_four (Q : ℕ) (hQ : 4 ≤ Q) :
    Q^2 ≤ (Q-1)^3 ∧ Q^2 ≤ 2*(Q-2)^4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hQ
  rw [show 4+d-1 = 3+d by omega, show 4+d-2 = 2+d by omega]
  constructor <;> linarith only [Nat.zero_le d, Nat.zero_le (d^2), Nat.zero_le (d^3),
    Nat.zero_le (d^4)]

/-- At Q=k=3 the double hit is bounded by 3/4. Two other hits each cost
at most 1/2. -/
theorem nonuniform_three : (3/4:ℚ)*(1/2)*(1/2) ≤ 2/3^2 := by norm_num

/-- A finite Bernoulli bound. The last two factors of the power will be
treated separately, avoiding transcendental estimates. -/
private lemma bernoulli (Q k : ℕ) (hk : k < Q) :
    (Q-k)*Q^k ≤ Q*(Q-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (Q-(k+1))*Q ≤ (Q-k)*(Q-1) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd]
      rw [show k+1+1+d-(k+1) = 1+d by omega, show k+1+1+d-k = 2+d by omega,
        show k+1+1+d-1 = k+1+d by omega]
      linarith only [Nat.zero_le k]
    rw [pow_succ, pow_succ]
    calc
      _ = (Q-(k+1))*Q * Q^k := by ring
      _ ≤ (Q-k)*(Q-1) * Q^k := Nat.mul_le_mul_right _ step
      _ = ((Q-k)*Q^k)*(Q-1) := by ring
      _ ≤ (Q*(Q-1)^k)*(Q-1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ring

/-- For all admissible high-threshold exponents, even Q=m=3, the number
of choices with all list sizes at least Q-1 suffices for the union bound. -/
theorem nonuniform_high (m Q : ℕ) (hm : 3 ≤ m) (hQ : m ≤ Q) :
    Q^(m-3)*((3*Q^2+3)/4) ≤ (Q-1)^m := by
  by_cases h : Q = 3
  · have e : m = 3 := by omega
    rw [e, h]
    decide
  have h₄ : 4 ≤ Q := by omega
  have cut : 2*Q^(m-3) ≤ (Q-1)^(m-2) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < Q)
    have b := bernoulli Q (m-2) (by omega)
    calc
      _ = 2*Q^(m-2) := by
        rw [show m-2 = m-3+1 by omega, pow_succ]
        ring
      _ ≤ (Q-(m-2))*Q^(m-2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := b
  have final : Q^2 ≤ 2*(Q-1)^2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h₄
    rw [hd, show 4+d-1 = 3+d by omega]
    linarith only [Nat.zero_le d, Nat.zero_le (d^2)]
  calc
    _ ≤ Q^(m-3)*Q^2 := Nat.mul_le_mul_left _ (by omega)
    _ ≤ Q^(m-3)*(2*(Q-1)^2) := Nat.mul_le_mul_left _ final
    _ = 2*Q^(m-3)*(Q-1)^2 := by ring
    _ ≤ (Q-1)^(m-2)*(Q-1)^2 := Nat.mul_le_mul_right _ cut
    _ = _ := by rw [← pow_add, show m-2+2 = m by omega]

section Graph

open Finset

variable {α : Type} [DecidableEq α] {m n j Q : ℕ}

/-- Local assumptions on all edges of K(m,n). -/
structure Admissible (j Q : ℕ) (L : Fin m → Finset α) (R : Fin n → Finset α) : Prop where
  left : ∀ i, j ≤ (L i).card ∧ (L i).card ≤ Q
  right : ∀ k, j ≤ (R k).card ∧ (R k).card ≤ Q
  separation : ∀ i k, (L i ∩ R k).card ≤ 1
  length : ∀ i k, (L i ∩ R k).Nonempty → Q+j ≤ (L i).card + (R k).card

/-- Proper list colouring on the complete bipartite graph. -/
def Colourable (L : Fin m → Finset α) (R : Fin n → Finset α) : Prop :=
  ∃ x : (i : Fin m) → ↥(L i), ∃ y : (k : Fin n) → ↥(R k),
    ∀ i k, (x i).val ≠ (y k).val

variable {L : Fin m → Finset α} {R : Fin n → Finset α}

private lemma blocked (bad : ¬ Colourable L R) (x : (i : Fin m) → ↥(L i)) :
    ∃ k, R k ⊆ univ.image (fun i => (x i).val) := by
  by_contra none
  have ok (k : Fin n) : ∃ c : ↥(R k), ∀ i, (x i).val ≠ c.val := by
    by_contra badRow
    apply none
    refine ⟨k, ?_⟩
    intro c hc
    by_contra hmiss
    exact badRow ⟨⟨c, hc⟩, fun i he => hmiss (mem_image.mpr ⟨i, mem_univ i, he⟩)⟩
  choose y hy using ok
  exact bad ⟨x, y, fun i k => hy k i⟩

private lemma leftChoice (adm : Admissible j Q L R) (hj : 0 < j) :
    Nonempty ((i : Fin m) → ↥(L i)) := by
  have pos (i : Fin m) := card_pos.mp (hj.trans_le (adm.left i).1)
  choose x hx using pos
  exact ⟨fun i => ⟨x i, hx i⟩⟩

/-- A right list larger than the left side always extends. -/
theorem above_left_size (adm : Admissible j Q L R) (hj : m < j) : Colourable L R := by
  by_contra bad
  obtain ⟨x⟩ := leftChoice adm (by omega)
  obtain ⟨k, hk⟩ := blocked bad x
  have h := (adm.right k).1.trans ((card_le_card hk).trans card_image_le)
  simp only [card_univ, Fintype.card_fin] at h
  omega

/-- When j=m, an obstruction forces every left list to be full.
Every choice is then blocked by a distinct right vertex. -/
theorem full_lower (adm : Admissible m Q L R) (hm : 0 < m) (bad : ¬ Colourable L R) :
    Q^m ≤ n := by
  let X := (i : Fin m) → ↥(L i)
  have exactRow (x : X) :
      ∃ k, (R k).card = m ∧ ∀ i, (x i).val ∈ L i ∩ R k := by
    obtain ⟨k, hk⟩ := blocked bad x
    have size : (univ.image (fun i => (x i).val)).card ≤ m :=
      card_image_le.trans (by simp)
    have he := eq_of_subset_of_card_le hk (size.trans (adm.right k).1)
    refine ⟨k, le_antisymm ((card_le_card hk).trans size) (adm.right k).1, fun i => ?_⟩
    rw [he]
    exact mem_inter.mpr ⟨(x i).property, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
  choose row hrow using exactRow
  obtain ⟨x₀⟩ := leftChoice adm hm
  have full (i : Fin m) : (L i).card = Q := by
    have h := adm.length i (row x₀) ⟨_, (hrow x₀).2 i⟩
    rw [(hrow x₀).1] at h
    exact le_antisymm (adm.left i).2 (by omega)
  have inj : Function.Injective row := by
    intro x y hxy
    funext i
    apply Subtype.ext
    apply (card_le_one_iff.mp (adm.separation i (row y))) _ ((hrow y).2 i)
    rw [← hxy]
    exact (hrow x).2 i
  have count := Fintype.card_le_of_injective row inj
  simpa [X, Fintype.card_pi, full] using count

/-- A coordinate palette realizes the full-size obstruction for every
n ≥ Q^m. Extra rows can repeat any of the enumerated words. -/
theorem full_witness (hm : 0 < m) (hQ : m ≤ Q) (hn : Q^m ≤ n) :
    ∃ (L : Fin m → Finset (Fin m × Fin Q)) (R : Fin n → Finset (Fin m × Fin Q)),
      Admissible m Q L R ∧ ¬ Colourable L R := by
  let e : (Fin m → Fin Q) ≃ Fin (Q^m) := Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  let word (k : Fin n) : Fin m → Fin Q :=
    if h : k.val < Q^m then e.symm ⟨k.val, h⟩ else fun _ => ⟨0, hm.trans_le hQ⟩
  have surj : Function.Surjective word := by
    intro x
    refine ⟨⟨(e x).val, (e x).isLt.trans_le hn⟩, ?_⟩
    unfold word
    rw [dif_pos (e x).isLt]
    exact e.symm_apply_apply x
  let L (i : Fin m) := univ.image (fun c : Fin Q => (i,c))
  let R (k : Fin n) := univ.image (fun i => (i,word k i))
  have ls (i : Fin m) : (L i).card = Q := by
    unfold L
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    simp
  have rs (k : Fin n) : (R k).card = m := by
    unfold R
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have unique (i : Fin m) (k : Fin n) (z : Fin m × Fin Q) (hz : z ∈ L i ∩ R k) :
      z = (i,word k i) := by
    obtain ⟨hl, hr⟩ := mem_inter.mp hz
    obtain ⟨c, _, rfl⟩ := mem_image.mp hl
    obtain ⟨i', _, he⟩ := mem_image.mp hr
    have ei : i' = i := congrArg Prod.fst he
    subst i'
    exact he.symm
  refine ⟨L, R, ⟨fun i => by rw [ls]; exact ⟨hQ, le_rfl⟩,
    fun k => by rw [rs]; exact ⟨le_rfl, hQ⟩, ?_, fun i k _ => by rw [ls, rs]⟩, ?_⟩
  · intro i k
    exact card_le_one.mpr fun z hz w hw => (unique i k z hz).trans (unique i k w hw).symm
  · rintro ⟨x, y, hgood⟩
    obtain ⟨k, he⟩ := surj (fun i => (x i).val.2)
    obtain ⟨i, _, hi⟩ := mem_image.mp (y k).property
    obtain ⟨c, _, hc⟩ := mem_image.mp (x i).property
    apply hgood i k
    rw [← hi, he]
    change (x i).val = (i,(x i).val.2)
    rw [← hc]

/-- Restricted left choices need different blocking rows whenever every
coordinate that is free to vary belongs to the assigned row. -/
private lemma countFree (adm : Admissible j Q L R) (U : Fin m → Finset α)
    (cover : ∀ x : (i : Fin m) → ↥(U i),
      ∃ k, ∀ i, 1 < (U i).card → (x i).val ∈ L i ∩ R k) :
    (∏ i, (U i).card) ≤ n := by
  choose row hrow using cover
  have inj : Function.Injective row := by
    intro x y hxy
    funext i
    apply Subtype.ext
    rcases le_or_gt (U i).card 1 with small | big
    · exact card_le_one_iff.mp small (x i).property (y i).property
    · apply (card_le_one_iff.mp (adm.separation i (row y))) _ (hrow y i big)
      rw [← hxy]
      exact hrow x i big
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective row inj

/-- A short left list cannot contribute to any row of size m-1.
A blocked row of that size therefore uses every other coordinate. -/
private lemma rowDichotomy (hm : 3 ≤ m) (adm : Admissible (m-1) Q L R)
    (bad : ¬ Colourable L R) (i₀ : Fin m) (short : (L i₀).card < Q)
    (x : (i : Fin m) → ↥(L i)) :
    ∃ k, (∀ i, (x i).val ∈ L i ∩ R k ∧ Q-1 ≤ (L i).card) ∨
      (∀ i, i ≠ i₀ → (x i).val ∈ L i ∩ R k ∧ (L i).card = Q) := by
  obtain ⟨k, hk⟩ := blocked bad x
  have bound : (R k).card ≤ m := (card_le_card hk).trans (card_image_le.trans (by simp))
  have lower := (adm.right k).1
  have sizes : (R k).card = m ∨ (R k).card = m-1 := by omega
  refine ⟨k, ?_⟩
  rcases sizes with h | h
  · left
    have he := eq_of_subset_of_card_le hk (card_image_le.trans (by simp [h]))
    intro i
    have hi : (x i).val ∈ L i ∩ R k := by
      rw [he]
      exact mem_inter.mpr ⟨(x i).property, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
    have len := adm.length i k ⟨_, hi⟩
    exact ⟨hi, by omega⟩
  · right
    have sub : R k ⊆ (univ.erase i₀).image (fun i => (x i).val) := by
      intro c hc
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hk hc)
      have ne : i ≠ i₀ := by
        rintro rfl
        have len := adm.length i k ⟨_, mem_inter.mpr ⟨(x i).property, hc⟩⟩
        omega
      exact mem_image.mpr ⟨i, mem_erase.mpr ⟨ne, mem_univ i⟩, rfl⟩
    have he := eq_of_subset_of_card_le sub (card_image_le.trans (by
      rw [card_erase_of_mem (mem_univ _), h, card_univ, Fintype.card_fin]))
    intro i ne
    have hi : (x i).val ∈ L i ∩ R k := by
      rw [he]
      exact mem_inter.mpr ⟨(x i).property, mem_image.mpr
        ⟨i, mem_erase.mpr ⟨ne, mem_univ i⟩, rfl⟩⟩
    have len := adm.length i k ⟨_, hi⟩
    have high := (adm.left i).2
    exact ⟨hi, by omega⟩

/-- The entire lower bound for the nonuniform branch of j=m-1.
Either all other lists are full and one may freeze the short coordinate,
or every blocking row must use all coordinates. -/
theorem short_lower (hm : 3 ≤ m)
    (adm : Admissible (m-1) Q L R) (bad : ¬ Colourable L R)
    (i₀ : Fin m) (short : (L i₀).card < Q) :
    Q^(m-3)*((3*Q^2+3)/4) ≤ n := by
  obtain ⟨x₀⟩ := leftChoice adm (by omega)
  have rows := rowDichotomy hm adm bad i₀ short
  by_cases full : ∀ i, i ≠ i₀ → (L i).card = Q
  · let U (i : Fin m) := if i = i₀ then {(x₀ i).val} else L i
    have inc (i : Fin m) : U i ⊆ L i := by
      unfold U
      split
      · exact singleton_subset_iff.mpr (x₀ i).property
      · exact Subset.rfl
    have count : (∏ i, (U i).card) ≤ n := by
      apply countFree adm
      intro x
      let y : (i : Fin m) → ↥(L i) := fun i => ⟨(x i).val, inc i (x i).property⟩
      obtain ⟨k, h⟩ := rows y
      refine ⟨k, fun i free => ?_⟩
      rcases h with h | h
      · exact (h i).1
      · have ne : i ≠ i₀ := by
          rintro rfl
          simp [U] at free
        exact (h i ne).1
    have size : (∏ i, (U i).card) = Q^(m-1) := by
      rw [← mul_prod_erase univ (fun i => (U i).card) (mem_univ i₀)]
      have hprod : (∏ i ∈ univ.erase i₀, (U i).card) =
          ∏ _i ∈ univ.erase i₀, Q := by
        refine prod_congr rfl (fun i hi => ?_)
        have ne := (mem_erase.mp hi).1
        simp [U, ne, full i ne]
      rw [hprod, prod_const, card_erase_of_mem (mem_univ _)]
      simp [U]
    rw [size] at count
    calc
      _ ≤ Q^(m-3)*Q^2 := Nat.mul_le_mul_left _ (by omega)
      _ = Q^(m-1) := by rw [← pow_add, show m-3+2 = m-1 by omega]
      _ ≤ _ := count
  · have allRows (x : (i : Fin m) → ↥(L i)) :
        ∃ k, ∀ i, (x i).val ∈ L i ∩ R k ∧ Q-1 ≤ (L i).card := by
      obtain ⟨k, h | h⟩ := rows x
      · exact ⟨k, h⟩
      · exact False.elim (full (fun i hi => (h i hi).2))
    obtain ⟨k, h⟩ := allRows x₀
    have count : (∏ i, (L i).card) ≤ n := by
      apply countFree adm
      intro x
      obtain ⟨k', h'⟩ := allRows x
      exact ⟨k', fun i _ => (h' i).1⟩
    have high : m ≤ Q := by
      have lower := (adm.left i₀).1
      omega
    calc
      _ ≤ (Q-1)^m := nonuniform_high m Q hm high
      _ = ∏ _i : Fin m, (Q-1) := by simp
      _ ≤ ∏ i, (L i).card := prod_le_prod' (fun i _ => (h i).2)
      _ ≤ _ := count

end Graph

end ListThresholds
