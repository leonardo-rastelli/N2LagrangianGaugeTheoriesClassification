import N2Classification.Semisimple.Defs

/-!
# Multi-charged matter: the basic inequality

If a hyper `h` of a conformal content is charged under the factors `a ≠ b`, then
```
(1 or 2) · indₐ(Rₐ) · dim_b(R_b) ≤ targetₐ          (`pair_bound`)
```
(and with three charged factors, `· dim_b · dim_c`, `triple_bound`). This is [BT]'s observation
that `R₁ ⊗ R₂` looks, to `G₁`, like `dim R₂` copies of `R₁`.

The only input about the factors is `WF`: the Weyl denominator is positive and the stored
coroots have at most `rank` entries. Then `dim 0 = 1` and `dim λ ≥ 1` for every dominant `λ`
(`dim_zeroW`, `one_le_dim`). `WF` is decidable (`wfB`) and is checked at fixed rank by the
kernel; for `A n` it is proved for all `n` in `Semisimple/SU.lean`.

`two_le_dim`: if `2 ≤ dim ωᵢ` for every fundamental weight (a finite check), then every
non-trivial irrep has `dim ≥ 2`.
-/

namespace N2
namespace Semisimple

/-! ## Dimensions -/

/-- Well-formed factor data. -/
def WF (g : SimpleData) : Prop := 0 < g.dimDen ∧ ∀ c ∈ g.coroots, c.length ≤ g.rank

/-- Boolean version of `WF`, for kernel checks. -/
def wfB (g : SimpleData) : Bool := decide (0 < g.dimDen) && g.coroots.all (·.length ≤ g.rank)

theorem wf_of_wfB {g : SimpleData} (h : wfB g = true) : WF g := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

theorem dot_replicate_one : ∀ (r : Nat) (c : List Nat), c.length ≤ r →
    dot (List.replicate r 1) c = lsum c
  | _, [], _ => by cases ‹Nat› <;> rfl
  | 0, _ :: _, h => by simp at h
  | r + 1, x :: xs, h => by
      simp only [List.replicate_succ, dot, lsum, Nat.one_mul]
      rw [dot_replicate_one r xs (by simp at h; omega)]

theorem dimNum_zeroW {g : SimpleData} (hg : WF g) : g.dimNum g.zeroW = g.dimDen := by
  unfold SimpleData.dimNum SimpleData.dimDen SimpleData.zeroW
  rw [List.map_replicate]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact dot_replicate_one _ c (hg.2 c hc)

theorem dim_zeroW {g : SimpleData} (hg : WF g) : g.dim g.zeroW = 1 := by
  unfold SimpleData.dim; rw [dimNum_zeroW hg]; exact Nat.div_self hg.1

theorem dimDen_le_dimNum {g : SimpleData} (hg : WF g) {w : List Nat} (hw : w.length = g.rank) :
    g.dimDen ≤ g.dimNum w := by
  rw [← dimNum_zeroW hg]
  apply g.dimNum_mono
  have := LeP.zero_left w
  rw [hw] at this; exact this

theorem one_le_dim {g : SimpleData} (hg : WF g) {w : List Nat} (hw : w.length = g.rank) :
    1 ≤ g.dim w := by
  unfold SimpleData.dim
  have := Nat.div_le_div_right (c := g.dimDen) (dimDen_le_dimNum hg hw)
  rw [Nat.div_self hg.1] at this; exact this

theorem dim_mono {g : SimpleData} {v w : List Nat} (h : LeP v w) : g.dim v ≤ g.dim w :=
  Nat.div_le_div_right (g.dimNum_mono h)

/-- A non-zero weight dominates a fundamental weight. -/
theorem exists_single_le : ∀ (w : List Nat), w ≠ List.replicate w.length 0 →
    ∃ i < w.length, LeP (single w.length i 1) w
  | [], h => absurd rfl h
  | x :: xs, h => by
      by_cases hx : 1 ≤ x
      · refine ⟨0, by simp, ?_⟩
        simp only [List.length_cons, single]
        exact .cons hx (LeP.zero_left xs)
      · have hx0 : x = 0 := by omega
        subst hx0
        have hxs : xs ≠ List.replicate xs.length 0 := by
          intro e; apply h; simp only [List.length_cons, List.replicate_succ]; rw [← e]
        obtain ⟨i, hi, hle⟩ := exists_single_le xs hxs
        refine ⟨i + 1, by simp; omega, ?_⟩
        simp only [List.length_cons, single]
        exact .cons (Nat.le_refl 0) hle

/-- Finite check: all fundamental representations have dimension `≥ 2`. -/
def fundDimsB (g : SimpleData) : Bool :=
  (List.range g.rank).all fun i => decide (2 ≤ g.dim (single g.rank i 1))

theorem two_le_dim {g : SimpleData} (hg : fundDimsB g = true) {w : List Nat}
    (hw : w.length = g.rank) (hne : w ≠ g.zeroW) : 2 ≤ g.dim w := by
  have hne' : w ≠ List.replicate w.length 0 := by rw [hw]; exact hne
  obtain ⟨i, hi, hle⟩ := exists_single_le w hne'
  simp only [fundDimsB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hg
  rw [hw] at hi hle
  exact Nat.le_trans (hg i hi) (dim_mono hle)

/-! ## The bound -/

variable {gs : List SimpleData} {c : List SHyper}

theorem contribAt_le_target (hc : Conformal gs c) {h : SHyper} (hh : h ∈ c) {a : Nat}
    (ha : a < gs.length) : contribAt gs a h ≤ targetAt gs a := by
  rw [← hc a ha]
  exact lsum_le_of_mem' (List.mem_map_of_mem hh)

theorem dims_pos (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper} (hv : Valid gs h)
    (a : Nat) : ∀ b < gs.length, 1 ≤ (if b = a then 1 else (fac gs b).dim (wAt h b)) := by
  intro b hb
  split
  · exact Nat.le_refl 1
  · exact one_le_dim (hwf b hb) (hv.2.1 b hb)

theorem dimExcept_ge (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper} (hv : Valid gs h)
    {a b : Nat} (hb : b < gs.length) (hab : a ≠ b) :
    (fac gs b).dim (wAt h b) ≤ dimExcept gs h a := by
  have := fprod_ge hb (dims_pos hwf hv a)
  simp only [show b ≠ a from fun e => hab e.symm, if_false] at this
  exact this

theorem dimExcept_ge2 (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper} (hv : Valid gs h)
    {a b d : Nat} (hb : b < gs.length) (hd : d < gs.length) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) :
    (fac gs b).dim (wAt h b) * (fac gs d).dim (wAt h d) ≤ dimExcept gs h a := by
  have := fprod_ge2 hb hd hbd (dims_pos hwf hv a)
  simp only [show b ≠ a from fun e => hab e.symm, show d ≠ a from fun e => had e.symm,
    if_false] at this
  exact this

/-- **The basic inequality** ([BT] §3.2). If `h` is a hyper of a conformal content and
`a ≠ b`, then `(1|2) · indₐ(Rₐ) · dim_b(R_b) ≤ targetₐ`. -/
theorem pair_bound (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) :
    mulH h * (fac gs a).ind (wAt h a) * (fac gs b).dim (wAt h b) ≤ targetAt gs a :=
  Nat.le_trans (Nat.mul_le_mul_left _ (dimExcept_ge hwf hv hb hab))
    (contribAt_le_target hc hh ha)

/-- The same with three charged factors `a, b, d`. -/
theorem triple_bound (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b d : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hd : d < gs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    mulH h * (fac gs a).ind (wAt h a) *
      ((fac gs b).dim (wAt h b) * (fac gs d).dim (wAt h d)) ≤ targetAt gs a :=
  Nat.le_trans (Nat.mul_le_mul_left _ (dimExcept_ge2 hwf hv hb hd hab had hbd))
    (contribAt_le_target hc hh ha)

/-- Consequence: a hyper charged under `a` and a second factor `b` (with all fundamental
representations of `b` of dimension `≥ 2`) has `2 · indₐ(Rₐ) ≤ targetₐ`, i.e. `Rₐ` is
admissible for `𝔤ₐ` as a *full* hyper. -/
theorem two_ind_le (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) (hfd : fundDimsB (fac gs b) = true)
    (hnt : ¬ TrivAt gs h b) :
    2 * (fac gs a).ind (wAt h a) ≤ targetAt gs a := by
  have h1 := pair_bound hwf hc hh hv ha hb hab
  have h2 := two_le_dim hfd (hv.2.1 b hb) hnt
  have hm : 1 ≤ mulH h := by unfold mulH; split <;> omega
  calc 2 * (fac gs a).ind (wAt h a) ≤ mulH h * (fac gs a).ind (wAt h a) * (fac gs b).dim (wAt h b) := by
        rw [Nat.mul_comm 2, Nat.mul_comm (mulH h), Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_trans h2 (Nat.le_mul_of_pos_left _ hm))
    _ ≤ _ := h1

end Semisimple
end N2
