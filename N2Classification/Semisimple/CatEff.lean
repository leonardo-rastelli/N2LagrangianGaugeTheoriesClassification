import N2Classification.Semisimple.CatTri

/-!
# Census assumption C4': the clean balance on the effective graph

The **effective graph** (`docs/CENSUS.md` §1.2) is the 2-gon graph `edgeW` in which every 3-gon
`½(2,2,4)` of `SU(2)_p × SU(2)_q × USp(4)_u` ([BT] Table 4) is replaced by a *virtual*
`SO(4) = SU(2)²` node joined to the `USp(4)` by one edge. Both `SU(2)`s are saturated by the
3-gon (`t3_sat`), so they carry no 2-gon; we let the `SU(2)` of smaller index, `p`, stand for the
virtual node (`T3 fs h p q u`, `p < q`) and leave `q` isolated:

  `effW = edgeW + triW`,  `triW i j = #{3-gons h : (i, j) = (p, u) or (u, p)}`.

The clean labels are unchanged (`Yc`): the virtual node has `Y_p = 2` (an `SU(2)` without
`SO(3)` role), and the `USp(4)` keeps its label `3` or `4`.

* `t3_struct`, `t3_sat`, `t3_load`: the 3-gon is a half-hyper, saturates `p` and `q`, and uses
  one third of the budget of `u`: `3 · contrib_u = T_u`. In clean units this is
  `Y_p + β ≤ load`, i.e. `3 (2 + β) ≤ 2 Y_u + cm_u` (`β = 0` if `cm_u = 0`, else `2`;
  `beta_tri`): `6 ≤ 6` (`Y = 3`, only the `5` used), `12 ≤ 12` (`Y = 4`), `12 ≤ 12` (`Y = 3`,
  `cm = 6`).
* `node_sum3`: the node budget including the virtual edges.
* **`eff_bal`** (census C4'): at every node,
  `(effW · Y)ᵢ ≤ 2 Yᵢ + clᵢ + dfᵢ` with `cl`, `df` computed in `effW`; the virtual node is a leaf of
  label `2` with allowance `2` (`Y_u ≤ 4 ≤ 2·2 + 2`).
* `eff_deg_le_one`, `effW_symm`, `effW_supp`, `effW_loop`: the remaining hypotheses of the clean
  model, so **`eff_component`**: the component of any node with `Y > 100` in the effective graph
  is a finite or affine ADE diagram, and (**`eff_nondynkin_le100`**) every node of a
  non-Dynkin, non-affine effective component has clean label `≤ 100` (census C6 for the effective
  graph).
-/

namespace N2
namespace Semisimple

open Quiver (fsum)

/-! ## The virtual `SO(4)` nodes -/

/-- `h` is charged at the `SU(2)`s `p < q` and at the `USp(4) = SO(5)` `u` (a 3-gon
`½(2,2,4)`; the other legs are trivial by `three_exact`). -/
def T3 (fs : List Factor) (h : SHyper) (p q u : Nat) : Prop :=
  p < q ∧ q < fs.length ∧ u < fs.length ∧ p ≠ u ∧ q ≠ u ∧
    fs.getD p .G2 = .A 1 ∧ fs.getD q .G2 = .A 1 ∧ isU4 (fs.getD u .G2) ∧
    ¬ TrivAt (gaugeOf fs) h p ∧ ¬ TrivAt (gaugeOf fs) h q ∧ ¬ TrivAt (gaugeOf fs) h u

/-- The virtual edge `p — u` of a 3-gon `½(2,2,4)`. -/
def V3 (fs : List Factor) (h : SHyper) (p u : Nat) : Prop := ∃ q, T3 fs h p q u

open Classical in
/-- Virtual edges. -/
noncomputable def triW (fs : List Factor) (c : List SHyper) (i j : Nat) : Nat :=
  lsum (c.map fun h => if V3 fs h i j ∨ V3 fs h j i then 1 else 0)

/-- **The effective graph**: 2-gons plus the virtual `SO(4)` edges. -/
noncomputable def effW (fs : List Factor) (c : List SHyper) (i j : Nat) : Nat :=
  edgeW fs c i j + triW fs c i j

theorem T3.lt {fs : List Factor} {h : SHyper} {p q u : Nat} (t : T3 fs h p q u) :
    p < fs.length ∧ q < fs.length ∧ u < fs.length := ⟨by have := t.1; have := t.2.1; omega,
  t.2.1, t.2.2.1⟩

theorem V3.A1 {fs : List Factor} {h : SHyper} {p u : Nat} (t : V3 fs h p u) :
    fs.getD p .G2 = .A 1 := by obtain ⟨q, t⟩ := t; exact t.2.2.2.2.2.1

theorem V3.U4 {fs : List Factor} {h : SHyper} {p u : Nat} (t : V3 fs h p u) :
    isU4 (fs.getD u .G2) := by obtain ⟨q, t⟩ := t; exact t.2.2.2.2.2.2.2.1

theorem V3.ne {fs : List Factor} {h : SHyper} {p u : Nat} (t : V3 fs h p u) : p ≠ u := by
  obtain ⟨q, t⟩ := t; exact t.2.2.2.1

/-- A node is not both a virtual node and a `USp(4)` end. -/
theorem V3.not_rev {fs : List Factor} {h h' : SHyper} {i j k : Nat} (t : V3 fs h i j)
    (t' : V3 fs h' k i) : False := by
  have := t'.U4; rw [t.A1] at this; exact not_isU4_A1 this

open Classical in
theorem triW_symm (fs : List Factor) (c : List SHyper) (i j : Nat) :
    triW fs c i j = triW fs c j i := by
  unfold triW; congr 1; apply List.map_congr_left; intro h _
  by_cases e : V3 fs h i j ∨ V3 fs h j i
  · rw [if_pos e, if_pos (Or.symm e)]
  · rw [if_neg e, if_neg (fun e' => e (Or.symm e'))]

theorem effW_symm (fs : List Factor) (c : List SHyper) (i j : Nat) :
    effW fs c i j = effW fs c j i := by
  unfold effW; rw [edgeW_symm', triW_symm]

open Classical in
theorem triW_pos {fs : List Factor} {c : List SHyper} {i j : Nat} (hp : 0 < triW fs c i j) :
    ∃ h ∈ c, V3 fs h i j ∨ V3 fs h j i := by
  unfold triW at hp
  obtain ⟨h, hh, hpos⟩ := lsum_pos_exists hp
  by_cases e : V3 fs h i j ∨ V3 fs h j i
  · exact ⟨h, hh, e⟩
  · rw [if_neg e] at hpos; omega

theorem effW_supp (fs : List Factor) (c : List SHyper) :
    Quiver.Supported fs.length (effW fs c) := by
  intro i j hp
  unfold effW at hp
  by_cases he : 0 < edgeW fs c i j
  · exact edgeW_supp fs c i j he
  · obtain ⟨h, -, e | e⟩ := triW_pos (fs := fs) (c := c) (i := i) (j := j) (by omega)
    · obtain ⟨q, t⟩ := e; exact ⟨t.lt.1, t.lt.2.2⟩
    · obtain ⟨q, t⟩ := e; exact ⟨t.lt.2.2, t.lt.1⟩

theorem effW_loop (fs : List Factor) (c : List SHyper) (i : Nat) : effW fs c i i = 0 := by
  unfold effW
  rw [edgeW_loop]
  refine Nat.eq_zero_of_not_pos fun hp => ?_
  obtain ⟨h, -, e | e⟩ := triW_pos (fs := fs) (c := c) (i := i) (j := i) (by omega) <;>
    exact e.ne rfl

/-! ## The 3-gon `½(2,2,4)` -/

/-- A hyper charged at three distinct factors is not a 2-gon. -/
theorem not_gon2_three {fs : List Factor} {h : SHyper} {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) {x j : Nat} (g : Gon2 (gaugeOf fs) h x j) : False := by
  have hl := len_gaugeOf fs
  have key : ∀ e, e < fs.length → ¬ TrivAt (gaugeOf fs) h e → e ≠ x → e ≠ j → False :=
    fun e he hnt h1 h2 => hnt (g.2.2.2.2.2 e (hl ▸ he) h1 h2)
  by_cases e1 : a ≠ x ∧ a ≠ j
  · exact key a ha hnta e1.1 e1.2
  · by_cases e2 : b ≠ x ∧ b ≠ j
    · exact key b hb hntb e2.1 e2.2
    · exact key d hd hntd (by omega) (by omega)

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- The legs of a 3-gon `½(2,2,4)`. -/
theorem t3_struct {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    h.half = true ∧ LegA fs h p ∧ LegA fs h q ∧ LegU fs h u ∧
      ∀ e < fs.length, e ≠ p → e ≠ q → e ≠ u → TrivAt (gaugeOf fs) h e := by
  obtain ⟨hpq, hq, hu, hpu, hqu, hAp, hAq, hU, hntp, hntq, hntu⟩ := t
  have hp : p < fs.length := by omega
  have hpq' : p ≠ q := by omega
  have H3 := three_exact hfs hv hc hh hp hq hu hpq' hpu hqu hntp hntq hntu
  rcases tri_cases hfs hv hc hh hp hq hu hpq' hpu hqu hntp hntq hntu with ⟨-, -, h3⟩ |
      ⟨hf, ⟨h1, h2, h3⟩ | ⟨-, -, h3⟩ | ⟨h1, -, -⟩⟩
  · exact absurd hU h3.not_U
  · exact ⟨hf, h1, h2, h3, H3⟩
  · exact absurd hU h3.not_U
  · exact absurd hAp h1.not_A

/-- **Saturation of the two `SU(2)`s** of a 3-gon `½(2,2,4)`. -/
theorem t3_sat {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    contribAt (gaugeOf fs) p h = (fs.getD p .G2).data.target ∧
      contribAt (gaugeOf fs) q h = (fs.getD q .G2).data.target := by
  obtain ⟨hf, hAp, hAq, hUu, -⟩ := t3_struct hfs hv hc hh t
  obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
  have hp : p < fs.length := by omega
  have hpq' : p ≠ q := by omega
  have hm : mulH h = 1 := by unfold mulH; rw [hf]; rfl
  have Tp := (legA_facts hfs hv hc hh hp hq hpq' hntp hntq hAp).1
  have Tq := (legA_facts hfs hv hc hh hq hp (Ne.symm hpq') hntq hntp hAq).1
  have Dp := (legA_facts hfs hv hc hh hp hq hpq' hntp hntq hAp).2
  have Dq := (legA_facts hfs hv hc hh hq hp (Ne.symm hpq') hntq hntp hAq).2
  have Du := (legU_facts hfs hv hc hh hu hp (Ne.symm hpu) hntu hntp hUu).2
  constructor
  · rw [contrib_tri hfs hv hc hh hp hq hu hpq' hpu hqu hntp hntq hntu, hm, Dq, Du, Tp]; omega
  · rw [contrib_tri hfs hv hc hh hq hp hu (Ne.symm hpq') hqu hpu hntq hntp hntu, hm, Dp, Du, Tq]
    omega

/-- **The load at the `USp(4)`**: one third of its budget. -/
theorem t3_load {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    3 * contribAt (gaugeOf fs) u h = (fs.getD u .G2).data.target := by
  obtain ⟨hf, hAp, hAq, hUu, -⟩ := t3_struct hfs hv hc hh t
  obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
  have hp : p < fs.length := by omega
  have hpq' : p ≠ q := by omega
  have hm : mulH h = 1 := by unfold mulH; rw [hf]; rfl
  have Dp := (legA_facts hfs hv hc hh hp hq hpq' hntp hntq hAp).2
  have Dq := (legA_facts hfs hv hc hh hq hp (Ne.symm hpq') hntq hntp hAq).2
  have Tu := (legU_facts hfs hv hc hh hu hp (Ne.symm hpu) hntu hntp hUu).1
  rw [contrib_tri hfs hv hc hh hu hp hq (Ne.symm hpu) (Ne.symm hqu) hpq' hntu hntp hntq, hm, Dp,
    Dq, Tu]
  omega

/-- The virtual node carries no other hyper. -/
theorem t3_only {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    ∀ h' ∈ c.erase h, TrivAt (gaugeOf fs) h' p :=
  saturated hfs hv hc hh t.lt.1 (t3_sat hfs hv hc hh t).1

/-- The virtual node is isolated in the 2-gon graph. -/
theorem t3_no_gon2 {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    ∀ h' ∈ c, ∀ j, ¬ Gon2 (gaugeOf fs) h' p j := by
  intro h' hh' j g
  by_cases e : h' = h
  · subst e
    obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
    exact not_gon2_three (by omega) hq hu (by omega) hpu hqu hntp hntq hntu g
  · exact g.2.2.2.1 (t3_only hfs hv hc hh t h' ((List.mem_erase_of_ne e).mpr hh'))

/-- Clean data of the virtual node: `Y = 2`, `cm = 4`. -/
theorem t3_Yc {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    Yc fs c p = 2 ∧ cmc fs c p = 4 := by
  have hO : ¬ O3 fs c p := fun ⟨_, h', hh', j, g, _⟩ => t3_no_gon2 hfs hv hc hh t h' hh' j g
  obtain ⟨e1, e2⟩ := Yc_A1 fs c p t.2.2.2.2.2.1
  rw [e1, e2, if_neg hO, if_neg hO]; exact ⟨rfl, rfl⟩

/-- A hyper has at most one virtual edge. -/
theorem v3_unique {h : SHyper} (hh : h ∈ c) {p u p' u' : Nat} (t : V3 fs h p u)
    (t' : V3 fs h p' u') : p = p' ∧ u = u' := by
  obtain ⟨q, t⟩ := t
  obtain ⟨q', t'⟩ := t'
  have H3 := (t3_struct hfs hv hc hh t).2.2.2.2
  have m : ∀ e, e < fs.length → ¬ TrivAt (gaugeOf fs) h e → e = p ∨ e = q ∨ e = u :=
    fun e he hnt => Classical.byContradiction fun hn => hnt (H3 e he (fun x => hn (.inl x))
      (fun x => hn (.inr (.inl x))) (fun x => hn (.inr (.inr x))))
  obtain ⟨hpq, hq, hu, hpu, hqu, hAp, hAq, -, -, -, -⟩ := t
  obtain ⟨hpq', hq', hu', hpu', hqu', -, -, hU', hntp', hntq', hntu'⟩ := t'
  have mu := m u' hu' hntu'
  have mp := m p' (by omega) hntp'
  have mq := m q' hq' hntq'
  have n1 : u' ≠ p := fun e => not_isU4_A1 (by rw [← hAp, ← e]; exact hU')
  have n2 : u' ≠ q := fun e => not_isU4_A1 (by rw [← hAq, ← e]; exact hU')
  omega

/-! ## Rows of the effective graph -/

open Classical in
/-- **The row of a virtual node** `p`: one edge, to its `USp(4)`. -/
theorem row_rep {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) (j : Nat) :
    effW fs c p j = if j = u then 1 else 0 := by
  have he : edgeW fs c p j = 0 := by
    rw [edgeW_eq, Quiver.lsum_map_congr c (g := fun _ => 0)
      (fun h' hh' => if_neg (t3_no_gon2 hfs hv hc hh t h' hh' j))]
    exact Quiver.lsum_map_zero c
  have ht : triW fs c p j = if j = u then 1 else 0 := by
    unfold triW
    rw [lsum_erase hh, Quiver.lsum_map_congr (c.erase h) (g := fun _ => 0) (fun h' hm => ?_),
      Quiver.lsum_map_zero, Nat.add_zero]
    · by_cases e : j = u
      · subst e; rw [if_pos (.inl ⟨q, t⟩), if_pos rfl]
      · rw [if_neg e, if_neg]
        rintro (t' | t')
        · exact e (v3_unique hfs hv hc hh ⟨q, t⟩ t').2.symm
        · exact V3.not_rev ⟨q, t⟩ t'
    · have htr := t3_only hfs hv hc hh t h' hm
      rw [if_neg]
      rintro (⟨q', t'⟩ | ⟨q', t'⟩)
      · exact t'.2.2.2.2.2.2.2.2.1 htr
      · exact t'.2.2.2.2.2.2.2.2.2.2 htr
  unfold effW; rw [he, ht, Nat.zero_add]

/-- **Balance at a virtual node**: a leaf of label `2` with allowance `2`, `Y_u ≤ 4 ≤ 2·2 + 2`. -/
theorem bal_rep {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    fsum fs.length (fun j => effW fs c p j * Yc fs c j) ≤
      2 * Yc fs c p + Quiver.Clean.cl fs.length (effW fs c) (Yc fs c) p +
        Quiver.Clean.df fs.length (effW fs c) (Yc fs c) p := by
  have hrow := row_rep hfs hv hc hh t
  have hu := t.lt.2.2
  have hs : fsum fs.length (fun j => effW fs c p j * Yc fs c j) = Yc fs c u := by
    rw [fsum_eq_ssum, ssum_single hu (fun b _ hb => by rw [hrow, if_neg hb, Nat.zero_mul]),
      hrow, if_pos rfl, Nat.one_mul]
  have hd : Quiver.SOUSp.deg fs.length (effW fs c) p = 1 := by
    unfold Quiver.SOUSp.deg
    rw [fsum_eq_ssum, ssum_single hu (fun b _ hb => by rw [hrow, if_neg hb]), hrow, if_pos rfl]
  have hY := (t3_Yc hfs hv hc hh t).1
  have hYu := Yc_U4_le hfs (c := c) t.2.2.2.2.2.2.2.1
  have hcl : Quiver.Clean.cl fs.length (effW fs c) (Yc fs c) p = 2 := by
    unfold Quiver.Clean.cl; rw [if_pos ⟨hd, by omega⟩]
  omega

open Classical in
/-- Number of virtual edges at a `USp(4)`. -/
noncomputable def n3 (fs : List Factor) (c : List SHyper) (i : Nat) : Nat :=
  lsum (c.map fun h => if ∃ p, V3 fs h p i then 1 else 0)

open Classical in
/-- Per hyper, the virtual row at a `USp(4)`. -/
theorem tri_row_U4 {h : SHyper} (hh : h ∈ c) {i : Nat} (hU : isU4 (fs.getD i .G2)) :
    fsum fs.length (fun j => (if V3 fs h i j ∨ V3 fs h j i then 1 else 0) * Yc fs c j) =
        (if ∃ p, V3 fs h p i then 2 else 0) ∧
      fsum fs.length (fun j => if V3 fs h i j ∨ V3 fs h j i then 1 else 0) =
        (if ∃ p, V3 fs h p i then 1 else 0) := by
  have hno : ∀ j, ¬ V3 fs h i j := fun j t => by
    have := t.A1; rw [this] at hU; exact not_isU4_A1 hU
  by_cases hx : ∃ p, V3 fs h p i
  · obtain ⟨p, q, t⟩ := hx
    have hp := t.lt.1
    have hYp := (t3_Yc hfs hv hc hh t).1
    have single : ∀ j, (V3 fs h i j ∨ V3 fs h j i) ↔ j = p := fun j =>
      ⟨fun e => e.elim (fun e => (hno j e).elim)
        (fun e => (v3_unique hfs hv hc hh ⟨q, t⟩ e).1.symm), fun e => .inr (e ▸ ⟨q, t⟩)⟩
    rw [if_pos ⟨p, q, t⟩, if_pos ⟨p, q, t⟩]
    constructor
    · rw [fsum_eq_ssum, ssum_single hp (fun b _ hb => by
        rw [if_neg (fun e => hb ((single b).mp e)), Nat.zero_mul]),
        if_pos ((single p).mpr rfl), hYp]
    · rw [fsum_eq_ssum, ssum_single hp (fun b _ hb => by
        rw [if_neg (fun e => hb ((single b).mp e))]), if_pos ((single p).mpr rfl)]
  · rw [if_neg hx, if_neg hx]
    have hz : ∀ j, ¬ (V3 fs h i j ∨ V3 fs h j i) := fun j e =>
      e.elim (hno j) (fun t => hx ⟨j, t⟩)
    exact ⟨Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by rw [if_neg (hz j), Nat.zero_mul]),
      Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by rw [if_neg (hz j)])⟩

open Classical in
/-- The virtual part of the row at a `USp(4)`: `2` per virtual edge. -/
theorem tri_sums_U4 {i : Nat} (hU : isU4 (fs.getD i .G2)) :
    fsum fs.length (fun j => triW fs c i j * Yc fs c j) = 2 * n3 fs c i ∧
      fsum fs.length (fun j => triW fs c i j) = n3 fs c i := by
  unfold triW n3
  constructor
  · have e1 : (fun j => lsum (c.map fun h => if V3 fs h i j ∨ V3 fs h j i then 1 else 0) *
        Yc fs c j) = fun j => lsum (c.map fun h =>
          (if V3 fs h i j ∨ V3 fs h j i then 1 else 0) * Yc fs c j) := by
      funext j; rw [Quiver.lsum_map_mul_right]
    rw [e1, Quiver.fsum_lsum, Quiver.lsum_map_congr c
      (g := fun h => 2 * (if ∃ p, V3 fs h p i then 1 else 0)) (fun h hh => by
        rw [(tri_row_U4 hfs hv hc hh hU).1]
        by_cases hx : ∃ p, V3 fs h p i <;> simp [hx]), lsum_map_mul]
  · rw [Quiver.fsum_lsum, Quiver.lsum_map_congr c
      (g := fun h => if ∃ p, V3 fs h p i then 1 else 0) (fun h hh => (tri_row_U4 hfs hv hc hh hU).2)]

/-! ## The node budget with the virtual edges -/

omit hfs hv hc in
/-- The bonus of a 3-gon at its `USp(4)`. -/
theorem beta_tri (i : Nat) (h : SHyper) (hU : isU4 (fs.getD i .G2))
    (hw : wAt h i = fundW (fs.getD i .G2)) :
    βc fs c i h = if cmc fs c i = 0 then 0 else 2 := by
  unfold βc
  by_cases h0 : cmc fs c i = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, if_neg (fun ⟨_, hv', _⟩ => vec_ne_fund _ (hv'.symm.trans hw)),
      if_neg (fun ⟨hA, _⟩ => by rw [hA] at hU; exact not_isU4_A1 hU)]

omit hfs hv hc in
/-- **The virtual edge in clean units**: `3 (Y_p + β) ≤ 2 Y_u + cm_u`. -/
theorem load_tri (i : Nat) (hU : isU4 (fs.getD i .G2)) :
    3 * (2 + (if cmc fs c i = 0 then 0 else 2)) ≤ 2 * Yc fs c i + cmc fs c i := by
  obtain ⟨e1, e2⟩ := Yc_U4 fs c i hU
  rw [e1, e2]
  by_cases hF : HF fs c i <;> by_cases hB : HB fs c i <;> simp [hF, hB]

open Classical in
/-- Clean term of the virtual edge of `h` at the `USp(4)` `i`. -/
noncomputable def E3 (fs : List Factor) (c : List SHyper) (i : Nat) (h : SHyper) : Nat :=
  if ∃ p, V3 fs h p i then 2 + βc fs c i h else 0

/-- Per hyper clean budget at a `USp(4)`, virtual edges included. -/
theorem eh3_le {h : SHyper} (hh : h ∈ c) {i : Nat} (hi : i < fs.length)
    (hU : isU4 (fs.getD i .G2)) :
    (fs.getD i .G2).data.target * (Eh fs c i h + E3 fs c i h) ≤
      (2 * Yc fs c i + cmc fs c i) * contribAt (gaugeOf fs) i h := by
  by_cases hx : ∃ p, V3 fs h p i
  · obtain ⟨p, q, t⟩ := hx
    obtain ⟨-, -, -, hUu, -⟩ := t3_struct hfs hv hc hh t
    have hL := t3_load hfs hv hc hh t
    have hE3 : E3 fs c i h = 2 + βc fs c i h := by unfold E3; rw [if_pos ⟨p, q, t⟩]
    obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
    have hEh : Eh fs c i h = 0 := by
      unfold Eh
      exact Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by
        rw [if_neg (fun g => not_gon2_three (by omega) hq hu (by omega) hpu hqu hntp hntq hntu g),
          Nat.zero_mul])
    rw [hEh, hE3, beta_tri i h hU hUu.2, ← hL, Nat.zero_add]
    have hk := load_tri (c := c) i hU
    calc 3 * contribAt (gaugeOf fs) i h * (2 + (if cmc fs c i = 0 then 0 else 2))
        = (3 * (2 + (if cmc fs c i = 0 then 0 else 2))) * contribAt (gaugeOf fs) i h := by
          ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  · have hE3 : E3 fs c i h = 0 := by unfold E3; rw [if_neg hx]
    rw [hE3, Nat.add_zero]
    exact eh_le hfs hv hc h hh hi

/-- **Node budget at a `USp(4)`**, virtual edges included. -/
theorem node_sum3 {i : Nat} (hi : i < fs.length) (hU : isU4 (fs.getD i .G2)) :
    lsum (c.map (Eh fs c i)) + lsum (c.map (E3 fs c i)) ≤ 2 * Yc fs c i + cmc fs c i := by
  have hl := len_gaugeOf fs
  have hT := target_pos (hfs _ (getD_mem hi))
  have hconf := hc i (hl ▸ hi)
  rw [targetAt, fac_gaugeOf fs hi] at hconf
  have key : (fs.getD i .G2).data.target * (lsum (c.map (Eh fs c i)) + lsum (c.map (E3 fs c i))) ≤
      (fs.getD i .G2).data.target * (2 * Yc fs c i + cmc fs c i) := by
    rw [← Quiver.lsum_map_add, lsum_map_mul_left']
    calc _ ≤ lsum (c.map fun h => (2 * Yc fs c i + cmc fs c i) * contribAt (gaugeOf fs) i h) :=
          lsum_map_le c (fun h hh => eh3_le hfs hv hc hh hi hU)
      _ = (2 * Yc fs c i + cmc fs c i) * (fs.getD i .G2).data.target := by
          rw [← lsum_map_mul_left', hconf]
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left key hT

open Classical in
/-- **Balance at a `USp(4)` end of virtual edges.** -/
theorem bal_U4 {i : Nat} (hi : i < fs.length) (hU : isU4 (fs.getD i .G2))
    (hex : ∃ h ∈ c, ∃ p, V3 fs h p i) :
    fsum fs.length (fun j => effW fs c i j * Yc fs c j) ≤
      2 * Yc fs c i + Quiver.Clean.cl fs.length (effW fs c) (Yc fs c) i +
        Quiver.Clean.df fs.length (effW fs c) (Yc fs c) i := by
  obtain ⟨tY, tD⟩ := tri_sums_U4 hfs hv hc (c := c) hU
  have hrow : fsum fs.length (fun j => effW fs c i j * Yc fs c j) =
      fsum fs.length (fun j => edgeW fs c i j * Yc fs c j) +
        fsum fs.length (fun j => triW fs c i j * Yc fs c j) := by
    rw [← Quiver.fsum_add]; apply Quiver.fsum_congr; intro j _; unfold effW; rw [Nat.add_mul]
  have hdeg : Quiver.SOUSp.deg fs.length (effW fs c) i =
      lsum (c.map (dw fs i)) + n3 fs c i := by
    rw [← deg_eq, ← tD]; unfold Quiver.SOUSp.deg effW; rw [Quiver.fsum_add]
  rw [hrow, AY_eq, tY]
  have hn3 : 1 ≤ n3 fs c i := by
    obtain ⟨h, hh, hx⟩ := hex
    have := lsum_ge_mem hh (fun h => if ∃ p, V3 fs h p i then 1 else 0)
    rw [if_pos hx] at this; unfold n3; exact this
  have hS := node_sum3 hfs hv hc hi hU
  have hsplit : lsum (c.map (Eh fs c i)) = lsum (c.map (ay fs c i)) +
      lsum (c.map fun h => dw fs i h * βc fs c i h) := by
    rw [← Quiver.lsum_map_add]; congr 1; apply List.map_congr_left; intro h _; exact Eh_split ..
  have hE3 : lsum (c.map (E3 fs c i)) =
      (2 + (if cmc fs c i = 0 then 0 else 2)) * n3 fs c i := by
    unfold n3; rw [← lsum_map_mul]
    apply Quiver.lsum_map_congr; intro h hh
    unfold E3
    split
    · rename_i hx
      obtain ⟨p, q, t⟩ := hx
      rw [beta_tri i h hU (t3_struct hfs hv hc hh t).2.2.2.1.2, Nat.mul_one]
    · rw [Nat.mul_zero]
  have hcl0 := Quiver.Clean.cl_le fs.length (effW fs c) (Yc fs c) i
  obtain ⟨e1, e2⟩ := Yc_U4 fs c i hU
  have hnA : fs.getD i .G2 ≠ .A 1 := fun e => by rw [e] at hU; exact not_isU4_A1 hU
  rcases cmc_cases (fs := fs) (c := c) i with h0 | h4 | h6
  · rw [hE3, h0] at hS
    simp only [if_true] at hS
    have hY : Yc fs c i = 3 := by
      rw [e1]; rw [e2] at h0
      by_cases hF : HF fs c i
      · rw [if_pos hF] at h0; split at h0 <;> omega
      · rw [if_neg (fun x => hF x.1)]
    omega
  · rw [hE3, h4] at hS
    simp only [show (4 : Nat) ≠ 0 by decide, if_false] at hS
    have hY : Yc fs c i = 4 := by
      rw [e1]; rw [e2] at h4
      by_cases hF : HF fs c i
      · rw [if_pos hF] at h4
        by_cases hB : HB fs c i
        · rw [if_pos hB] at h4; omega
        · rw [if_pos ⟨hF, hB⟩]
      · rw [if_neg hF] at h4; omega
    have hβ : lsum (c.map fun h => dw fs i h * βc fs c i h) = 2 * lsum (c.map (dw fs i)) := by
      rw [lsum_map_mul_left']; apply Quiver.lsum_map_congr; intro h _
      rcases (beta_cases i h).2.1 h4 with e | e
      · exact absurd (beta_one e).1 hnA
      · rw [e, Nat.mul_comm]
    unfold Quiver.Clean.cl
    rw [hdeg]
    split <;> omega
  · rw [hE3, h6] at hS
    simp only [show (6 : Nat) ≠ 0 by decide, if_false] at hS
    have hFB : HF fs c i ∧ HB fs c i := by
      rw [e2] at h6
      by_cases hF : HF fs c i
      · rw [if_pos hF] at h6
        by_cases hB : HB fs c i
        · exact ⟨hF, hB⟩
        · rw [if_neg hB] at h6; omega
      · rw [if_neg hF] at h6; omega
    have hY : Yc fs c i = 3 := by rw [e1, if_neg (fun x => x.2 hFB.2)]
    have hβ : 2 * lsum (c.map (dw fs i)) ≤ lsum (c.map fun h => dw fs i h * βc fs c i h) := by
      rw [lsum_map_mul_left']; apply lsum_le_pt; intro h _
      rcases (beta_cases i h).2.2 h6 with e | e <;> rw [e] <;> omega
    obtain ⟨⟨-, h₂, hm₂, j₂, g₂, hw₂⟩, ⟨-, h₁, hm₁, j₁, g₁, hw₁, -⟩⟩ := hFB
    have hne : h₁ ≠ h₂ := fun e => vec_ne_fund (fs.getD i .G2) (hw₁.symm.trans (e ▸ hw₂))
    have h2 := lsum_two hm₁ hm₂ hne (dw fs i)
    rcases dw_ay fs c i h₁ hi with ⟨-, -, hn⟩ | ⟨_, -, -, d1, -⟩
    · exact absurd g₁ (hn j₁)
    rcases dw_ay fs c i h₂ hi with ⟨-, -, hn⟩ | ⟨_, -, -, d2, -⟩
    · exact absurd g₂ (hn j₂)
    have := ew_pos (fs := fs) h₁; have := ew_pos (fs := fs) h₂
    omega

/-! ## Census C4': the clean balance on the effective graph -/

/-- **Census C4'.** At every node, the clean balance holds in the effective graph `effW`
(2-gons plus virtual `SO(4)` edges), with the allowances `cl`, `df` of `effW`. -/
theorem eff_bal {i : Nat} (hi : i < fs.length) :
    fsum fs.length (fun j => effW fs c i j * Yc fs c j) ≤
      2 * Yc fs c i + Quiver.Clean.cl fs.length (effW fs c) (Yc fs c) i +
        Quiver.Clean.df fs.length (effW fs c) (Yc fs c) i := by
  by_cases hz : ∀ j, triW fs c i j = 0
  · have hrow : ∀ j, effW fs c i j = edgeW fs c i j := fun j => by
      unfold effW; rw [hz j, Nat.add_zero]
    have := clean_bal hfs hv hc hi
    unfold Quiver.Clean.cl Quiver.Clean.df Quiver.SOUSp.deg at this ⊢
    simp only [hrow]; exact this
  · obtain ⟨j, hj⟩ : ∃ j, 0 < triW fs c i j :=
      Classical.byContradiction fun hn => hz fun j => Nat.eq_zero_of_not_pos fun hp => hn ⟨j, hp⟩
    obtain ⟨h, hh, e | e⟩ := triW_pos hj
    · obtain ⟨q, t⟩ := e; exact bal_rep hfs hv hc hh t
    · exact bal_U4 hfs hv hc hi e.U4 ⟨h, hh, j, e⟩

/-- Label `1` only at leaves of the effective graph. -/
theorem eff_deg_le_one {i : Nat} (hi : i < fs.length) (hy : Yc fs c i = 1) :
    Quiver.SOUSp.deg fs.length (effW fs c) i ≤ 1 := by
  have hz : ∀ j, triW fs c i j = 0 := fun j => Nat.eq_zero_of_not_pos fun hp => by
    obtain ⟨h, hh, e | e⟩ := triW_pos hp
    · obtain ⟨q, t⟩ := e; have := (t3_Yc hfs hv hc hh t).1; omega
    · obtain ⟨e1, -⟩ := Yc_U4 fs c i e.U4; rw [e1] at hy; split at hy <;> omega
  have := deg_le_one hfs hv hc hi hy
  unfold Quiver.SOUSp.deg at this ⊢
  simp only [effW, hz, Nat.add_zero]; exact this

/-- **Effective components with a label `> 100`** are finite or affine ADE diagrams
(`classification_clean` applied to the effective graph). -/
theorem eff_component {a₀ : Nat} (ha₀ : a₀ < fs.length) (hbig : 100 < Yc fs c a₀) :
    ∃ (P : Quiver.Pattern) (vs : List Nat), (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧
      vs.length = P.m ∧ vs.Nodup ∧ (∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) a₀ v) ∧
      ∀ i j, i < P.m → j < P.m → effW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j :=
  Quiver.Clean.component_clean ha₀ (effW_symm fs c) (effW_supp fs c) (effW_loop fs c)
    (fun i _ _ => Yc_pos fs c i) (fun _ hi _ e => eff_deg_le_one hfs hv hc hi e)
    (fun _ hi _ => eff_bal hfs hv hc hi) hbig

/-- **Corollary (census C6 on the effective graph).** If the effective component of `a₀` is not
a finite or affine ADE diagram, all its clean labels are `≤ 100`. -/
theorem eff_nondynkin_le100 {a₀ : Nat} (ha₀ : a₀ < fs.length)
    (hnd : ¬ ∃ (P : Quiver.Pattern) (vs : List Nat),
      (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧ vs.length = P.m ∧ vs.Nodup ∧
      (∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) a₀ v) ∧
      ∀ i j, i < P.m → j < P.m → effW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j) :
    ∀ x, Quiver.Reach (effW fs c) a₀ x → Yc fs c x ≤ 100 := by
  intro x hx
  refine Nat.le_of_not_lt fun hgt => hnd ?_
  have hxl : x < fs.length := by
    cases hx with
    | refl => exact ha₀
    | step _ hA => exact (effW_supp fs c _ _ hA).2
  obtain ⟨P, vs, hP, hlen, hnd', hmem, hadj⟩ := eff_component hfs hv hc hxl hgt
  refine ⟨P, vs, hP, hlen, hnd', fun v => ?_, hadj⟩
  rw [hmem v]
  exact ⟨fun h => Quiver.Large.reach_trans hx h,
    fun h => Quiver.Large.reach_trans (Quiver.Large.reach_symm (effW_symm fs c) hx) h⟩

/-- **Every 3-gon with a `USp(4)` leg is a virtual edge** of the effective graph. -/
theorem t3_of_U4 {h : SHyper} (hh : h ∈ c) {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) (hU : isU4 (fs.getD d .G2)) :
    (T3 fs h a b d ∨ T3 fs h b a d) := by
  have hA : LegA fs h a ∧ LegA fs h b := by
    rcases tri_cases hfs hv hc hh ha hb hd hab had hbd hnta hntb hntd with ⟨-, -, h3⟩ |
        ⟨-, ⟨h1, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3⟩⟩
    · exact absurd hU h3.not_U
    · exact ⟨h1, h2⟩
    · exact absurd hU h3.not_U
    · exact absurd hU h3.not_U
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact .inl ⟨hlt, hb, hd, had, hbd, hA.1.1, hA.2.1, hU, hnta, hntb, hntd⟩
  · exact .inr ⟨hlt, ha, hd, hbd, had, hA.2.1, hA.1.1, hU, hntb, hnta, hntd⟩

end Model

end Semisimple
end N2
