import Std

/-!
The vertices and oriented edge slots are grouped by block. The first fan
uses vertices 1 through 5, the second 6 through 10, and the seven-vertex
block 11 through 17. Vertex 0 is the common root.
-/

namespace PlanarGap

variable {α β : Type}

structure Fan (α : Type) where
  w : α
  a : α
  b : α
  c : α
  d : α

structure FanEdges (β : Type) where
  rw : β
  ra : β
  rb : β
  rc : β
  rd : β
  wa : β
  wb : β
  ab : β
  wc : β
  wd : β
  cd : β

structure Seven (α : Type) where
  x : α
  p : α
  b : α
  c : α
  z : α
  u : α
  v : α

structure SevenEdges (β : Type) where
  rx : β
  rp : β
  rb : β
  rc : β
  px : β
  pb : β
  xc : β
  bc : β
  xz : β
  bz : β
  cz : β
  xu : β
  xv : β
  zu : β
  zv : β
  uv : β

def Fan.valid (t : Fan α) (R : β → α → α → Prop) (e : FanEdges β) (r : α) : Prop :=
  R e.rw r t.w ∧ R e.ra r t.a ∧ R e.rb r t.b ∧ R e.rc r t.c ∧ R e.rd r t.d ∧
  R e.wa t.w t.a ∧ R e.wb t.w t.b ∧ R e.ab t.a t.b ∧
  R e.wc t.w t.c ∧ R e.wd t.w t.d ∧ R e.cd t.c t.d

def Seven.valid (t : Seven α) (R : β → α → α → Prop) (e : SevenEdges β) (r : α) : Prop :=
  R e.rx r t.x ∧ R e.rp r t.p ∧ R e.rb r t.b ∧ R e.rc r t.c ∧
  R e.px t.p t.x ∧ R e.pb t.p t.b ∧ R e.xc t.x t.c ∧ R e.bc t.b t.c ∧
  R e.xz t.x t.z ∧ R e.bz t.b t.z ∧ R e.cz t.c t.z ∧
  R e.xu t.x t.u ∧ R e.xv t.x t.v ∧ R e.zu t.z t.u ∧ R e.zv t.z t.v ∧ R e.uv t.u t.v

def Fan.all (t : Fan α) (P : α → Prop) : Prop :=
  P t.w ∧ P t.a ∧ P t.b ∧ P t.c ∧ P t.d

def Seven.all (t : Seven α) (P : α → Prop) : Prop :=
  P t.x ∧ P t.p ∧ P t.b ∧ P t.c ∧ P t.z ∧ P t.u ∧ P t.v

def Fan.listed (t : Fan α) (L : Fan (α → Prop)) : Prop :=
  L.w t.w ∧ L.a t.a ∧ L.b t.b ∧ L.c t.c ∧ L.d t.d

def Seven.listed (t : Seven α) (L : Seven (α → Prop)) : Prop :=
  L.x t.x ∧ L.p t.p ∧ L.b t.b ∧ L.c t.c ∧ L.z t.z ∧ L.u t.u ∧ L.v t.v

/-- A list with at least two choices can avoid any one specified colour. -/
def Two (L : α → Prop) : Prop := ∀ a, ∃ x, L x ∧ x ≠ a

/-- A list with at least three choices can avoid any two specified colours. -/
def Three (L : α → Prop) : Prop := ∀ a b, ∃ x, L x ∧ x ≠ a ∧ x ≠ b

theorem three_of_distinct {L : α → Prop} {a b c : α}
    (ha : L a) (hb : L b) (hc : L c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Three L := by
  intro x y
  by_cases ax : a = x
  · subst x
    by_cases by' : b = y
    · exact ⟨c, hc, Ne.symm ac, fun cy => bc (by'.trans cy.symm)⟩
    · exact ⟨b, hb, Ne.symm ab, by'⟩
  by_cases ay : a = y
  · subst y
    by_cases bx : b = x
    · exact ⟨c, hc, fun cx => bc (bx.trans cx.symm), Ne.symm ac⟩
    · exact ⟨b, hb, bx, Ne.symm ab⟩
  exact ⟨a, ha, ax, ay⟩

def adapt (e x y : α) : Prop := ¬ (x = e ∧ y = e)

def pathOK (px pb x b : α) : Prop := ¬ (px ≠ pb ∧ x = px ∧ b = pb)

def tri (e : SevenEdges α) (x b c : α) : Prop :=
  pathOK e.px e.pb x b ∧ adapt e.xc x c ∧ adapt e.bc b c

def links (e : SevenEdges α) (x b c z : α) : Prop :=
  adapt e.xz x z ∧ ¬ (x = e.xu ∧ z = e.zu) ∧ adapt e.bz b z ∧ adapt e.cz c z

/-- Choose a triangle in which at most one of b,c activates its edge to z. -/
private theorem triangle {X B C : α → Prop} (hx : Two X) (hb : Two B) (hc : Two C)
    (e : SevenEdges α) :
    ∃ x b c, X x ∧ B b ∧ C c ∧ tri e x b c ∧ (b ≠ e.bz ∨ c ≠ e.cz) := by
  obtain ⟨b, lb, h⟩ := hb e.bz
  by_cases hp : b = e.pb
  · by_cases hd : b = e.bc
    · obtain ⟨b', lb', h'⟩ := hb b
      obtain ⟨x, lx, x'⟩ := hx e.xc
      obtain ⟨c, lc, c'⟩ := hc e.cz
      exact ⟨x, b', c, lx, lb', lc,
        ⟨fun a => h' (a.2.2.trans hp.symm), fun a => x' a.1,
          fun a => h' (a.1.trans hd.symm)⟩, Or.inr c'⟩
    · obtain ⟨x, lx, x'⟩ := hx e.px
      obtain ⟨c, lc, c'⟩ := hc e.xc
      exact ⟨x, b, c, lx, lb, lc,
        ⟨fun a => x' a.2.1, fun a => c' a.2, fun a => hd a.1⟩, Or.inl h⟩
  · obtain ⟨x, lx, x'⟩ := hx e.xc
    obtain ⟨c, lc, c'⟩ := hc e.bc
    exact ⟨x, b, c, lx, lb, lc,
      ⟨fun a => hp a.2.2, fun a => x' a.1, fun a => c' a.2⟩, Or.inl h⟩

/-- Universal reduced extension. The extra x,z constraint is allowed to
forbid (xu,zu) even when the eliminated vertices impose no restriction. -/
theorem reduced_extension {X B C Z : α → Prop} (hx : Two X) (hb : Two B)
    (hc : Two C) (hz : Three Z) (e : SevenEdges α) :
    ∃ x b c z, X x ∧ B b ∧ C c ∧ Z z ∧ tri e x b c ∧ links e x b c z := by
  by_cases eq : e.xz = e.xu
  · obtain ⟨x, lx, nx⟩ := hx e.xz
    have nx' : x ≠ e.xu := fun h => nx (h.trans eq.symm)
    by_cases ok : ∃ b c, B b ∧ C c ∧ tri e x b c
    · obtain ⟨b, c, lb, lc, t⟩ := ok
      obtain ⟨z, lz, nb, nc⟩ := hz e.bz e.cz
      exact ⟨x, b, c, z, lx, lb, lc, lz, t, fun a => nx a.1, fun a => nx' a.1,
        fun a => nb a.2, fun a => nc a.2⟩
    -- Any obstruction at x forces distinct values at the two free ends.
    obtain ⟨b₀, lb₀, nb₀⟩ := hb e.bc
    obtain ⟨c₀, lc₀, nc₀⟩ := hc e.bc
    have p : e.px ≠ e.pb ∧ x = e.px ∧ b₀ = e.pb := by
      apply Classical.byContradiction
      intro n
      obtain ⟨c, lc, nc⟩ := hc e.xc
      exact ok ⟨b₀, c, lb₀, lc, n, fun a => nc a.2, fun a => nb₀ a.1⟩
    have q : x = e.xc ∧ c₀ = e.xc := by
      apply Classical.byContradiction
      intro n
      obtain ⟨b, lb, nb⟩ := hb e.pb
      exact ok ⟨b, c₀, lb, lc₀, fun a => nb a.2.2, n, fun a => nc₀ a.2⟩
    obtain ⟨y, ly, ny⟩ := hx x
    obtain ⟨z, lz, nz, nz'⟩ := hz e.xz e.zu
    have yp : y ≠ e.px := fun a => ny (a.trans p.2.1.symm)
    have yc : y ≠ e.xc := fun a => ny (a.trans q.1.symm)
    by_cases h : b₀ = z
    · have cz : c₀ ≠ z := by
        intro t
        exact p.1 (p.2.1.symm.trans (q.1.trans (q.2.symm.trans
          (t.trans (h.symm.trans p.2.2)))))
      obtain ⟨b, lb, nb⟩ := hb e.bz
      exact ⟨y, b, c₀, z, ly, lb, lc₀, lz,
        ⟨fun a => yp a.2.1, fun a => yc a.1, fun a => nc₀ a.2⟩,
        fun a => nz a.2, fun a => nz' a.2, fun a => nb a.1,
        fun a => cz (a.1.trans a.2.symm)⟩
    · obtain ⟨c, lc, nc⟩ := hc e.cz
      exact ⟨y, b₀, c, z, ly, lb₀, lc, lz,
        ⟨fun a => yp a.2.1, fun a => yc a.1, fun a => nb₀ a.1⟩,
        fun a => nz a.2, fun a => nz' a.2, fun a => h (a.1.trans a.2.symm),
        fun a => nc a.1⟩
  · obtain ⟨x, b, c, lx, lb, lc, t, off⟩ := triangle hx hb hc e
    have choose : ∀ d, ∃ z, Z z ∧ adapt e.xz x z ∧ ¬ (x = e.xu ∧ z = e.zu) ∧ z ≠ d := by
      intro d
      by_cases h : x = e.xz
      · obtain ⟨z, lz, n, nd⟩ := hz e.xz d
        exact ⟨z, lz, fun a => n a.2, fun a => eq (h.symm.trans a.1), nd⟩
      · obtain ⟨z, lz, n, nd⟩ := hz e.zu d
        exact ⟨z, lz, fun a => h a.1, fun a => n a.2, nd⟩
    rcases off with nb | nc
    · obtain ⟨z, lz, h, g, n⟩ := choose e.cz
      exact ⟨x, b, c, z, lx, lb, lc, lz, t, h, g, fun a => nb a.1, fun a => n a.2⟩
    · obtain ⟨z, lz, h, g, n⟩ := choose e.bz
      exact ⟨x, b, c, z, lx, lb, lc, lz, t, h, g, fun a => n a.2, fun a => nc a.1⟩

private theorem afterRoot {L : α → Prop} (h : Three L) (r e : α) :
    Two (fun x => L x ∧ adapt e r x) := by
  intro a
  obtain ⟨x, lx, n, m⟩ := h e a
  exact ⟨x, ⟨lx, fun t => n t.2⟩, m⟩

private theorem restorePath {P : α → Prop} (hp : Two P) {px pb x b : α}
    (h : pathOK px pb x b) : ∃ p, P p ∧ adapt px p x ∧ adapt pb p b := by
  by_cases hx : x = px
  · obtain ⟨p, lp, np⟩ := hp px
    exact ⟨p, lp, fun a => np a.1, fun a =>
      h ⟨fun eq => np (a.1.trans eq.symm), hx, a.2⟩⟩
  · obtain ⟨p, lp, np⟩ := hp pb
    exact ⟨p, lp, fun a => hx a.2, fun a => np a.1⟩

private theorem restoreU {U : α → Prop} (hu : Three U) (e : SevenEdges α)
    {x z : α} (h : ¬ (x = e.xu ∧ z = e.zu)) :
    ∃ u, U u ∧ adapt e.xu x u ∧ adapt e.zu z u ∧ u ≠ e.uv := by
  by_cases hx : x = e.xu
  · obtain ⟨u, lu, n, m⟩ := hu e.xu e.uv
    exact ⟨u, lu, fun a => n a.2, fun a => h ⟨hx, a.1⟩, m⟩
  · obtain ⟨u, lu, n, m⟩ := hu e.zu e.uv
    exact ⟨u, lu, fun a => hx a.1, fun a => n a.2, m⟩

/-- Every preassigned colour at the root extends across the large block. -/
theorem seven_extension {L : Seven (α → Prop)} (h : L.all Three)
    (e : SevenEdges α) (r : α) :
    ∃ t : Seven α, t.listed L ∧ t.valid adapt e r := by
  obtain ⟨hx, hp, hb, hc, hz, hu, hv⟩ := h
  obtain ⟨x, b, c, z, ⟨lx, rx⟩, ⟨lb, rb⟩, ⟨lc, rc⟩, lz,
      ⟨path, xc, bc⟩, xz, extra, bz, cz⟩ :=
    reduced_extension (afterRoot hx r e.rx) (afterRoot hb r e.rb)
      (afterRoot hc r e.rc) hz e
  obtain ⟨p, ⟨lp, rp⟩, px, pb⟩ := restorePath (afterRoot hp r e.rp) path
  obtain ⟨u, lu, xu, zu, uv⟩ := restoreU hu e extra
  obtain ⟨v, lv, xv, zv⟩ := hv e.xv e.zv
  exact ⟨⟨x, p, b, c, z, u, v⟩, ⟨lx, lp, lb, lc, lz, lu, lv⟩,
    rx, rp, rb, rc, px, pb, xc, bc, xz, bz, cz, xu, fun a => xv a.2,
    zu, fun a => zv a.2, fun a => uv a.1⟩

/-- Leaving the central root edge inactive suffices for a fan. -/
theorem fan_extension {L : Fan (α → Prop)} (h : L.all Three)
    (e : FanEdges α) (r : α) (nr : r ≠ e.rw) :
    ∃ t : Fan α, t.listed L ∧ t.valid adapt e r := by
  obtain ⟨hw, ha, hb, hc, hd⟩ := h
  obtain ⟨w, lw, wa, wc⟩ := hw e.wa e.wc
  obtain ⟨a, ⟨la, ra⟩, ab⟩ := afterRoot ha r e.ra e.ab
  obtain ⟨b, ⟨lb, rb⟩, wb⟩ := afterRoot hb r e.rb e.wb
  obtain ⟨c, ⟨lc, rc⟩, cd⟩ := afterRoot hc r e.rc e.cd
  obtain ⟨d, ⟨ld, rd⟩, wd⟩ := afterRoot hd r e.rd e.wd
  exact ⟨⟨w, a, b, c, d⟩, ⟨lw, la, lb, lc, ld⟩, fun t => nr t.1, ra, rb, rc, rd,
    fun t => wa t.1, fun t => wb t.2, fun t => ab t.1, fun t => wc t.1,
    fun t => wd t.2, fun t => cd t.1⟩

/-- The 18-vertex graph is adaptably 3-choosable for every colour type. -/
theorem adaptable_upper {R : α → Prop} {L₀ L₁ : Fan (α → Prop)} {M : Seven (α → Prop)}
    (hr : Three R) (h₀ : L₀.all Three) (h₁ : L₁.all Three) (h : M.all Three)
    (e₀ e₁ : FanEdges α) (e : SevenEdges α) :
    ∃ (r : α) (f₀ f₁ : Fan α) (t : Seven α), R r ∧ f₀.listed L₀ ∧ f₁.listed L₁ ∧
      t.listed M ∧ f₀.valid adapt e₀ r ∧ f₁.valid adapt e₁ r ∧ t.valid adapt e r := by
  obtain ⟨r, lr, n₀, n₁⟩ := hr e₀.rw e₁.rw
  obtain ⟨f₀, l₀, v₀⟩ := fan_extension h₀ e₀ r n₀
  obtain ⟨f₁, l₁, v₁⟩ := fan_extension h₁ e₁ r n₁
  obtain ⟨t, lt, vt⟩ := seven_extension h e r
  exact ⟨r, f₀, f₁, t, lr, l₀, l₁, lt, v₀, v₁, vt⟩

/-! Single-conflict colourings. The pairs follow the displayed edge order. -/

def safe (e : α × α) (x y : α) : Prop := ¬ (x = e.1 ∧ y = e.2)

abbrev C := Fin 3

def blockFan (i : C) : FanEdges (C × C) :=
  ⟨(i, 2), (i, 2), (i, 2), (i, 2), (i, 2),
   (0, 0), (0, 0), (1, 1), (1, 0), (1, 0), (1, 1)⟩

def blockSeven : SevenEdges (C × C) :=
  ⟨(2, 2), (2, 2), (2, 2), (2, 2),
   (0, 0), (1, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0),
   (1, 0), (1, 0), (2, 1), (2, 2), (2, 1)⟩

private theorem casesThree : ∀ i : C, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem forceOne {x : C} (n₂ : x ≠ 2) (n₀ : x ≠ 0) : x = 1 :=
  ((casesThree x).resolve_left n₀).resolve_right n₂

private theorem fan_blocked (i : C) (f : Fan C) : ¬ f.valid safe (blockFan i) i := by
  obtain ⟨w, a, b, c, d⟩ := f
  simp only [Fan.valid, safe, blockFan, true_and, eq_self]
  rintro ⟨rw, ra, rb, rc, rd, wa, wb, ab, wc, wd, cd⟩
  rcases casesThree w with h | h | h
  · exact ab ⟨forceOne ra (fun a₀ => wa ⟨h, a₀⟩), forceOne rb (fun b₀ => wb ⟨h, b₀⟩)⟩
  · exact cd ⟨forceOne rc (fun c₀ => wc ⟨h, c₀⟩), forceOne rd (fun d₀ => wd ⟨h, d₀⟩)⟩
  · exact rw h

private theorem seven_blocked (t : Seven C) : ¬ t.valid safe blockSeven 2 := by
  obtain ⟨x, p, b, c, z, u, v⟩ := t
  simp only [Seven.valid, safe, blockSeven, true_and, eq_self]
  rintro ⟨rx, rp, rb, rc, px, pb, xc, bc, xz, bz, cz, xu, xv, zu, zv, uv⟩
  have x₁ : x = 1 := by
    apply forceOne rx
    intro x₀
    have p₁ := forceOne rp (fun p₀ => px ⟨p₀, x₀⟩)
    exact bc ⟨forceOne rb (fun b₀ => pb ⟨p₁, b₀⟩), forceOne rc (fun c₀ => xc ⟨x₀, c₀⟩)⟩
  have z₂ : z = 2 := by
    rcases casesThree z with h | h | h
    · exact False.elim (bc ⟨forceOne rb (fun b₀ => bz ⟨b₀, h⟩),
        forceOne rc (fun c₀ => cz ⟨c₀, h⟩)⟩)
    · exact False.elim (xz ⟨x₁, h⟩)
    · exact h
  have u₂ := ((casesThree u).resolve_left (fun h => xu ⟨x₁, h⟩)).resolve_left
    (fun h => zu ⟨z₂, h⟩)
  exact uv ⟨u₂, forceOne (fun h => zv ⟨z₂, h⟩) (fun h => xv ⟨x₁, h⟩)⟩

/-- The fixed set of 38 forbidden pairs defeats every choice of three local values. -/
theorem compact (r : C) (f₀ f₁ : Fan C) (t : Seven C) :
    ¬ (f₀.valid safe (blockFan 0) r ∧ f₁.valid safe (blockFan 1) r ∧
       t.valid safe blockSeven r) := by
  intro h
  rcases casesThree r with h₀ | h₁ | h₂
  · subst r
    exact fan_blocked 0 f₀ h.1
  · subst r
    exact fan_blocked 1 f₁ h.2.1
  · subst r
    exact seven_blocked t h.2.2

abbrev D := Fin 4

set_option synthInstance.maxSize 4096 in
private theorem avoidThree (a b c : D) : ∃ d : D, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have h : ∀ x y z : D, (0 ≠ x ∧ 0 ≠ y ∧ 0 ≠ z) ∨ (1 ≠ x ∧ 1 ≠ y ∧ 1 ≠ z) ∨
      (2 ≠ x ∧ 2 ≠ y ∧ 2 ≠ z) ∨ (3 ≠ x ∧ 3 ≠ y ∧ 3 ≠ z) := by decide
  rcases h a b c with d | d | d | d
  · exact ⟨0, d⟩
  · exact ⟨1, d⟩
  · exact ⟨2, d⟩
  · exact ⟨3, d⟩

private theorem fan_four (e : FanEdges (D × D)) (r : D) :
    ∃ f : Fan D, f.valid safe e r := by
  obtain ⟨w, rw, _, _⟩ := avoidThree e.rw.2 0 0
  obtain ⟨a, ra, wa, _⟩ := avoidThree e.ra.2 e.wa.2 0
  obtain ⟨b, rb, wb, ab⟩ := avoidThree e.rb.2 e.wb.2 e.ab.2
  obtain ⟨c, rc, wc, _⟩ := avoidThree e.rc.2 e.wc.2 0
  obtain ⟨d, rd, wd, cd⟩ := avoidThree e.rd.2 e.wd.2 e.cd.2
  exact ⟨⟨w, a, b, c, d⟩, fun t => rw t.2, fun t => ra t.2, fun t => rb t.2,
    fun t => rc t.2, fun t => rd t.2, fun t => wa t.2, fun t => wb t.2,
    fun t => ab t.2, fun t => wc t.2, fun t => wd t.2, fun t => cd t.2⟩

private theorem seven_four (e : SevenEdges (D × D)) (r : D) :
    ∃ t : Seven D, t.valid safe e r := by
  let z : D := 0
  obtain ⟨x, rx, xz, _⟩ := avoidThree e.rx.2 e.xz.1 0
  obtain ⟨c, rc, xc, cz⟩ := avoidThree e.rc.2 e.xc.2 e.cz.1
  obtain ⟨b, rb, bc, bz⟩ := avoidThree e.rb.2 e.bc.1 e.bz.1
  obtain ⟨p, rp, px, pb⟩ := avoidThree e.rp.2 e.px.1 e.pb.1
  obtain ⟨u, xu, zu, _⟩ := avoidThree e.xu.2 e.zu.2 0
  obtain ⟨v, xv, zv, uv⟩ := avoidThree e.xv.2 e.zv.2 e.uv.2
  exact ⟨⟨x, p, b, c, z, u, v⟩, fun t => rx t.2, fun t => rp t.2, fun t => rb t.2,
    fun t => rc t.2, fun t => px t.1, fun t => pb t.1, fun t => xc t.2,
    fun t => bc t.1, fun t => xz t.1, fun t => bz t.1, fun t => cz t.1,
    fun t => xu t.2, fun t => xv t.2, fun t => zu t.2, fun t => zv t.2, fun t => uv t.2⟩

/-- Four local values suffice for arbitrary forbidden pairs, even with a fixed root. -/
theorem conflict_upper (e₀ e₁ : FanEdges (D × D)) (e : SevenEdges (D × D)) (r : D) :
    ∃ (f₀ f₁ : Fan D) (t : Seven D),
      f₀.valid safe e₀ r ∧ f₁.valid safe e₁ r ∧ t.valid safe e r := by
  obtain ⟨f₀, v₀⟩ := fan_four e₀ r
  obtain ⟨f₁, v₁⟩ := fan_four e₁ r
  obtain ⟨t, vt⟩ := seven_four e r
  exact ⟨f₀, f₁, t, v₀, v₁, vt⟩

/-! A separated two-list obstruction on the same edge slots.
For unlabelled relations we use a constant Unit label on each edge. -/

def fanUnits : FanEdges Unit := ⟨(), (), (), (), (), (), (), (), (), (), ()⟩

def sevenUnits : SevenEdges Unit :=
  ⟨(), (), (), (), (), (), (), (), (), (), (), (), (), (), (), ()⟩

abbrev Pair := Nat × Nat

def options (L : Pair) (x : Nat) : Prop := x = L.1 ∨ x = L.2

def distinct (L : Pair) : Prop := L.1 ≠ L.2

/-- For two distinct entries, at most one occurs in the neighbouring pair. -/
def separated (_ : Unit) (L M : Pair) : Prop := ¬ (options M L.1 ∧ options M L.2)

def proper (_ : Unit) (x y : α) : Prop := x ≠ y

def Fan.optionsOf (L : Fan Pair) : Fan (Nat → Prop) :=
  ⟨options L.w, options L.a, options L.b, options L.c, options L.d⟩

def Seven.optionsOf (L : Seven Pair) : Seven (Nat → Prop) :=
  ⟨options L.x, options L.p, options L.b, options L.c, options L.z, options L.u, options L.v⟩

def rootPair : Pair := (0, 1)

def obstruction (i k : Nat) : Fan Pair :=
  ⟨(k, k+1), (i, k), (k+2, k+3), (k+1, i), (k+4, k+5)⟩

def first : Fan Pair := obstruction 0 2

def second : Fan Pair := obstruction 1 8

def fresh : Seven Pair :=
  ⟨(14,15), (16,17), (18,19), (20,21), (22,23), (24,25), (26,27)⟩

private theorem cycle (i k : Nat) (f : Fan Nat)
    (l : f.listed (obstruction i k).optionsOf) (v : f.valid proper fanUnits i) : False := by
  obtain ⟨lw, la, _, lc, _⟩ := l
  obtain ⟨_, ra, _, rc, _, wa, _, _, wc, _, _⟩ := v
  have ha : f.a = k := (show f.a = i ∨ f.a = k from la).resolve_left (Ne.symm ra)
  have hc : f.c = k+1 := (show f.c = k+1 ∨ f.c = i from lc).resolve_right (Ne.symm rc)
  rcases (show f.w = k ∨ f.w = k+1 from lw) with h | h
  · exact wa (h.trans ha.symm)
  · exact wc (h.trans hc.symm)

set_option synthInstance.maxSize 4096 in
/-- All 18 lists have two distinct colours, all 38 intersections have size
at most one, and no proper choice from the lists exists. -/
theorem separation_lower :
    (distinct rootPair ∧ first.all distinct ∧ second.all distinct ∧ fresh.all distinct) ∧
    (first.valid separated fanUnits rootPair ∧ second.valid separated fanUnits rootPair ∧
      fresh.valid separated sevenUnits rootPair) ∧
    ¬ ∃ (r : Nat) (f₀ f₁ : Fan Nat) (t : Seven Nat),
      options rootPair r ∧ f₀.listed first.optionsOf ∧ f₁.listed second.optionsOf ∧
      t.listed fresh.optionsOf ∧ f₀.valid proper fanUnits r ∧ f₁.valid proper fanUnits r ∧
      t.valid proper sevenUnits r := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Fan.all Seven.all distinct
    decide
  · unfold Fan.valid Seven.valid separated options
    decide
  · rintro ⟨r, f₀, f₁, _, hr, h₀, h₁, _, v₀, v₁, _⟩
    rcases (show r = 0 ∨ r = 1 from hr) with h | h
    · subst r
      exact cycle 0 2 f₀ h₀ v₀
    · subst r
      exact cycle 1 8 f₁ h₁ v₁

/-! Relating the two list problems on the same graph. -/

/-- The only shared colour, if any, is the edge label. -/
def uniqueCommon (_ : Unit) (L M : α → Prop) : Prop :=
  ∀ x y, L x → M x → L y → M y → x = y

noncomputable def shared (d : α) (L M : α → Prop) : α := by
  classical
  exact if h : ∃ x, L x ∧ M x then h.choose else d

private theorem properEdge {d x y : α} {L M : α → Prop}
    (sep : uniqueCommon () L M) (lx : L x) (ly : M y)
    (h : adapt (shared d L M) x y) : proper () x y := by
  intro eq
  subst y
  have ex : ∃ x, L x ∧ M x := ⟨x, lx, ly⟩
  have label : x = shared d L M := by
    unfold shared
    rw [dif_pos ex]
    exact sep x _ lx ly ex.choose_spec.1 ex.choose_spec.2
  exact h ⟨label, label⟩

noncomputable def Fan.labels (L : Fan (α → Prop)) (d : α) (R : α → Prop) :
    FanEdges α :=
  ⟨shared d R L.w, shared d R L.a, shared d R L.b,
    shared d R L.c, shared d R L.d, shared d L.w L.a,
    shared d L.w L.b, shared d L.a L.b, shared d L.w L.c,
    shared d L.w L.d, shared d L.c L.d⟩

private theorem Fan.toProper {L : Fan (α → Prop)} {d r : α} {R : α → Prop} {f : Fan α}
    (sep : L.valid uniqueCommon fanUnits R) (lr : R r) (lf : f.listed L)
    (h : f.valid adapt (L.labels d R) r) : f.valid proper fanUnits r := by
  obtain ⟨lw, la, lb, lc, ld⟩ := lf
  obtain ⟨srw, sra, srb, src, srd, swa, swb, sab, swc, swd,
    scd⟩ := sep
  obtain ⟨hrw, hra, hrb, hrc, hrd, hwa, hwb, hab, hwc, hwd,
    hcd⟩ := h
  exact ⟨properEdge (d := d) srw lr lw hrw, properEdge (d := d) sra lr la hra,
    properEdge (d := d) srb lr lb hrb, properEdge (d := d) src lr lc hrc,
    properEdge (d := d) srd lr ld hrd, properEdge (d := d) swa lw la hwa,
    properEdge (d := d) swb lw lb hwb, properEdge (d := d) sab la lb hab,
    properEdge (d := d) swc lw lc hwc, properEdge (d := d) swd lw ld hwd,
    properEdge (d := d) scd lc ld hcd⟩

noncomputable def Seven.labels (L : Seven (α → Prop)) (d : α) (R : α → Prop) :
    SevenEdges α :=
  ⟨shared d R L.x, shared d R L.p, shared d R L.b,
    shared d R L.c, shared d L.p L.x, shared d L.p L.b,
    shared d L.x L.c, shared d L.b L.c, shared d L.x L.z,
    shared d L.b L.z, shared d L.c L.z, shared d L.x L.u,
    shared d L.x L.v, shared d L.z L.u, shared d L.z L.v,
    shared d L.u L.v⟩

private theorem Seven.toProper {L : Seven (α → Prop)} {d r : α} {R : α → Prop} {f : Seven α}
    (sep : L.valid uniqueCommon sevenUnits R) (lr : R r) (lf : f.listed L)
    (h : f.valid adapt (L.labels d R) r) : f.valid proper sevenUnits r := by
  obtain ⟨lx, lp, lb, lc, lz, lu, lv⟩ := lf
  obtain ⟨srx, srp, srb, src, spx, spb, sxc, sbc, sxz, sbz,
    scz, sxu, sxv, szu, szv, suv⟩ := sep
  obtain ⟨hrx, hrp, hrb, hrc, hpx, hpb, hxc, hbc, hxz, hbz,
    hcz, hxu, hxv, hzu, hzv, huv⟩ := h
  exact ⟨properEdge (d := d) srx lr lx hrx, properEdge (d := d) srp lr lp hrp,
    properEdge (d := d) srb lr lb hrb, properEdge (d := d) src lr lc hrc,
    properEdge (d := d) spx lp lx hpx, properEdge (d := d) spb lp lb hpb,
    properEdge (d := d) sxc lx lc hxc, properEdge (d := d) sbc lb lc hbc,
    properEdge (d := d) sxz lx lz hxz, properEdge (d := d) sbz lb lz hbz,
    properEdge (d := d) scz lc lz hcz, properEdge (d := d) sxu lx lu hxu,
    properEdge (d := d) sxv lx lv hxv, properEdge (d := d) szu lz lu hzu,
    properEdge (d := d) szv lz lv hzv, properEdge (d := d) suv lu lv huv⟩

/-- Every separated three-list instance admits a proper choice. A single
palette element supplies labels on edges with disjoint endpoint lists. -/
theorem separation_upper (d : α) {R : α → Prop} {L₀ L₁ : Fan (α → Prop)} {M : Seven (α → Prop)}
    (hr : Three R) (h₀ : L₀.all Three) (h₁ : L₁.all Three) (h : M.all Three)
    (s₀ : L₀.valid uniqueCommon fanUnits R) (s₁ : L₁.valid uniqueCommon fanUnits R)
    (s : M.valid uniqueCommon sevenUnits R) :
    ∃ (r : α) (f₀ f₁ : Fan α) (t : Seven α), R r ∧ f₀.listed L₀ ∧ f₁.listed L₁ ∧
      t.listed M ∧ f₀.valid proper fanUnits r ∧ f₁.valid proper fanUnits r ∧
        t.valid proper sevenUnits r := by
  obtain ⟨r, f₀, f₁, t, lr, l₀, l₁, lt, v₀, v₁, vt⟩ := adaptable_upper hr h₀ h₁ h
    (L₀.labels d R) (L₁.labels d R) (M.labels d R)
  exact ⟨r, f₀, f₁, t, lr, l₀, l₁, lt, Fan.toProper s₀ lr l₀ v₀,
    Fan.toProper s₁ lr l₁ v₁, Seven.toProper s lr lt vt⟩

def cycleLabels (i k : Nat) : FanEdges Nat :=
  ⟨0, i, 0, i, 0, k, 0, 0, k+1, 0, 0⟩

def freshLabels : SevenEdges Nat :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem blockedCycle (i k : Nat) (f : Fan Nat)
    (l : f.listed (obstruction i k).optionsOf) (v : f.valid adapt (cycleLabels i k) i) :
    False := by
  obtain ⟨lw, la, _, lc, _⟩ := l
  obtain ⟨_, ra, _, rc, _, wa, _, _, wc, _, _⟩ := v
  have ha : f.a = k := (show f.a = i ∨ f.a = k from la).resolve_left
    (fun h => ra ⟨rfl, h⟩)
  have hc : f.c = k+1 := (show f.c = k+1 ∨ f.c = i from lc).resolve_right
    (fun h => rc ⟨rfl, h⟩)
  rcases (show f.w = k ∨ f.w = k+1 from lw) with h | h
  · exact wa ⟨h, ha⟩
  · exact wc ⟨h, hc⟩

/-- The same two-lists, now with explicit edge labels, defeat adaptability. -/
theorem adaptable_lower :
    (distinct rootPair ∧ first.all distinct ∧ second.all distinct ∧ fresh.all distinct) ∧
    ¬ ∃ (r : Nat) (f₀ f₁ : Fan Nat) (t : Seven Nat),
      options rootPair r ∧ f₀.listed first.optionsOf ∧ f₁.listed second.optionsOf ∧
      t.listed fresh.optionsOf ∧ f₀.valid adapt (cycleLabels 0 2) r ∧
      f₁.valid adapt (cycleLabels 1 8) r ∧ t.valid adapt freshLabels r := by
  refine ⟨separation_lower.1, ?_⟩
  rintro ⟨r, f₀, f₁, _, hr, h₀, h₁, _, v₀, v₁, _⟩
  rcases (show r = 0 ∨ r = 1 from hr) with h | h
  · subst r
    exact blockedCycle 0 2 f₀ h₀ v₀
  · subst r
    exact blockedCycle 1 8 f₁ h₁ v₁

#print axioms three_of_distinct
#print axioms reduced_extension
#print axioms seven_extension
#print axioms adaptable_upper
#print axioms compact
#print axioms conflict_upper
#print axioms separation_lower
#print axioms separation_upper
#print axioms adaptable_lower

end PlanarGap
