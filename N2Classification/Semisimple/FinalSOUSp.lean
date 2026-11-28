import N2Classification.Semisimple.FinalRoles
import N2Classification.Semisimple.Quiver
import N2Classification.Quiver.SOUSp

/-!
# Q7: from a conformal content to an SO–USp quiver (`Quiver.SOUSp.Q`)

Let `fs` be admissible factors and `c` a conformal content. Choose a *typing*: `t i = true`
for the nodes read as `SO(d i)`, `t i = false` for those read as `USp(d i)` (`d i` even). Because
of the low-rank coincidences the typing is extra data: `SU(2)` can be read as `USp(2)` or
`SO(3)`, `SU(4)` as `SO(6)`, `SO(5)` as `USp(4)` (`roles`).

`hbA fs c t d i j` counts (in half-hypers) the hypers charged exactly at `i ≠ j` that are
`½(vector, fundamental)` of `SO(d i) × USp(d j)` (or `USp(d i) × SO(d j)`) for this typing
(`HBEdge`, through the [BT] roles `soV`, `uspF`).

* `contrib_role`: a 2-gon contributes at its end `a` exactly `mulH · Tₐ · dimR(r_b) / κ(rₐ)`.
* **`sousp_of_content`**: for *every* conformal content and every typing, the SO–USp
  half-bifundamental subquiver satisfies the SO–USp balance inequalities of `Quiver.SOUSp.Q`
  (all other matter at a node only uses up budget). Hence `classification_sousp` applies to it
  (`sousp_content_classification`): on a connected component built from SO–USp
  half-bifundamentals, the shape is finite ADE, or an exactly balanced cycle, or contains
  `D̃`/`Ẽ` with the pairing constraints.
-/

namespace N2
namespace Semisimple

open Quiver (fsum)

/-- `h` is charged exactly at the two distinct nodes `i`, `j`. -/
def Gon2 (gs : List SimpleData) (h : SHyper) (i j : Nat) : Prop :=
  i ≠ j ∧ i < gs.length ∧ j < gs.length ∧ ¬ TrivAt gs h i ∧ ¬ TrivAt gs h j ∧
    ∀ e < gs.length, e ≠ i → e ≠ j → TrivAt gs h e

theorem Gon2.symm {gs : List SimpleData} {h : SHyper} {i j : Nat} (g : Gon2 gs h i j) :
    Gon2 gs h j i :=
  ⟨Ne.symm g.1, g.2.2.1, g.2.1, g.2.2.2.2.1, g.2.2.2.1, fun e he h1 h2 => g.2.2.2.2.2 e he h2 h1⟩

theorem Gon2.unique {gs : List SimpleData} {h : SHyper} {i j j' : Nat} (g : Gon2 gs h i j)
    (g' : Gon2 gs h i j') : j' = j :=
  Classical.byContradiction fun hne => g'.2.2.2.2.1 (g.2.2.2.2.2 j' g'.2.2.1 (Ne.symm g'.1) hne)

theorem lsum_pos_exists {α : Type} {f : α → Nat} :
    ∀ {l : List α}, 0 < lsum (l.map f) → ∃ x ∈ l, 0 < f x
  | [], h => by simp [lsum] at h
  | x :: l, h => by
    rw [List.map_cons, Quiver.lsum_cons] at h
    rcases Nat.eq_zero_or_pos (f x) with hx | hx
    · obtain ⟨y, hy, hy'⟩ := lsum_pos_exists (f := f) (l := l) (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

theorem lsum_map_le {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) ≤ lsum (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, lsum]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (lsum_map_le l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem lsum_map_mul_left' {α : Type} (k : Nat) (f : α → Nat) :
    ∀ (l : List α), k * lsum (l.map f) = lsum (l.map fun x => k * f x)
  | [] => by simp [lsum]
  | x :: l => by simp only [List.map_cons, lsum, Nat.mul_add, lsum_map_mul_left' k f l]

theorem target_pos {f : Factor} (hf : f.Adm) : 0 < f.data.target := by
  rcases fprof f hf with ⟨t, ht⟩ | ⟨L, hL⟩
  · rw [← (tabOf_ok ht).T_eq]; exact (tabFacts' _ (tabOf_mem ht)).1
  · exact hL.T_pos

theorem dimExcept_gon2 {gs : List SimpleData} (hwf : ∀ b < gs.length, WF (fac gs b))
    {h : SHyper} {a b : Nat} (g : Gon2 gs h a b) :
    dimExcept gs h a = (fac gs b).dim (wAt h b) := by
  unfold dimExcept
  rw [fprod_single g.2.2.1 (fun e he heb => by
    by_cases hea : e = a
    · rw [if_pos hea]
    · rw [if_neg hea]
      have := g.2.2.2.2.2 e he hea heb; unfold TrivAt at this
      rw [this]; exact dim_zeroW (hwf e he)), if_neg (Ne.symm g.1)]

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- The role data at a charged end of a 2-gon. -/
theorem gon2_role_facts {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b)
    {r : Role} (hr : r ∈ roles (fs.getD a .G2) (wAt h a)) :
    RoleFacts (fs.getD a .G2) (wAt h a) r := by
  have hl := len_gaugeOf fs
  have ha := g.2.1
  have hb := g.2.2.1
  have hvh := hv h hh
  have t := two_ind_le (hwf_of hfs) hc hh hvh ha hb g.1 (hfd_of hfs b hb) g.2.2.2.2.1
  have la := hvh.2.1 a ha
  have hnt := g.2.2.2.1
  unfold TrivAt at hnt
  rw [targetAt] at t
  rw [fac_gaugeOf fs (hl ▸ ha)] at t la hnt
  exact role_facts (hfs _ (getD_mem (hl ▸ ha))) hr la hnt t

/-- **The contribution of a 2-gon** at its end `a`: `κ(rₐ) · contribₐ = mulH · Tₐ · dim(r_b)`. -/
theorem contrib_role {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b)
    {ra rb : Role} (hra : ra ∈ roles (fs.getD a .G2) (wAt h a))
    (hrb : rb ∈ roles (fs.getD b .G2) (wAt h b)) :
    ra.κ * contribAt (gaugeOf fs) a h =
      mulH h * (fs.getD a .G2).data.target * rb.dimR := by
  have hl := len_gaugeOf fs
  obtain ⟨Ta, -, -, -⟩ := gon2_role_facts hfs hv hc hh g hra
  obtain ⟨-, Db, -, -⟩ := gon2_role_facts hfs hv hc hh g.symm hrb
  have ha' : a < fs.length := hl ▸ g.2.1
  have hb' : b < fs.length := hl ▸ g.2.2.1
  unfold contribAt
  rw [dimExcept_gon2 (hwf_of hfs) g, fac_gaugeOf fs hb', Db, fac_gaugeOf fs ha', Ta]
  ac_rfl

end Model

/-! ## The SO–USp half-bifundamental subquiver -/

/-- A half-bifundamental SO–USp edge `i — j` for the typing `t, d`. -/
def HBEdge (fs : List Factor) (t : Nat → Bool) (d : Nat → Nat) (h : SHyper) (i j : Nat) : Prop :=
  Gon2 (gaugeOf fs) h i j ∧ t i ≠ t j ∧
  (t i = true → Role.soV (d i) ∈ roles (fs.getD i .G2) (wAt h i) ∧
    Role.uspF (d j / 2) ∈ roles (fs.getD j .G2) (wAt h j)) ∧
  (t i = false → Role.uspF (d i / 2) ∈ roles (fs.getD i .G2) (wAt h i) ∧
    Role.soV (d j) ∈ roles (fs.getD j .G2) (wAt h j))

theorem HBEdge.symm {fs : List Factor} {t : Nat → Bool} {d : Nat → Nat} {h : SHyper} {i j : Nat}
    (e : HBEdge fs t d h i j) : HBEdge fs t d h j i := by
  obtain ⟨g, hne, h1, h2⟩ := e
  refine ⟨g.symm, Ne.symm hne, fun htj => ?_, fun htj => ?_⟩
  · have hti : t i = false := by revert hne; cases t i <;> simp [htj]
    exact (h2 hti).symm
  · have hti : t i = true := by revert hne; cases t i <;> simp [htj]
    exact (h1 hti).symm

open Classical in
/-- Number of half-hypers on the SO–USp edge `i — j`. -/
noncomputable def hbA (fs : List Factor) (c : List SHyper) (t : Nat → Bool) (d : Nat → Nat)
    (i j : Nat) : Nat :=
  lsum (c.map fun h => if HBEdge fs t d h i j then mulH h else 0)

theorem hbA_symm (fs : List Factor) (c : List SHyper) (t : Nat → Bool) (d : Nat → Nat)
    (i j : Nat) : hbA fs c t d i j = hbA fs c t d j i := by
  unfold hbA
  congr 1
  apply List.map_congr_left
  intro h _
  by_cases e : HBEdge fs t d h i j
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg (fun e' => e e'.symm)]

theorem hbA_pos {fs : List Factor} {c : List SHyper} {t : Nat → Bool} {d : Nat → Nat}
    {i j : Nat} (hp : 0 < hbA fs c t d i j) : ∃ h ∈ c, HBEdge fs t d h i j := by
  unfold hbA at hp
  obtain ⟨h, hh, hpos⟩ := lsum_pos_exists hp
  by_cases e : HBEdge fs t d h i j
  · exact ⟨h, hh, e⟩
  · rw [if_neg e] at hpos; omega

theorem hbA_supported {fs : List Factor} {c : List SHyper} {t : Nat → Bool} {d : Nat → Nat} :
    Quiver.Supported fs.length (hbA fs c t d) := by
  intro i j hp
  obtain ⟨h, _, e⟩ := hbA_pos hp
  have hl := len_gaugeOf fs
  exact ⟨hl ▸ e.1.2.1, hl ▸ e.1.2.2.1⟩

section Model2
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

omit hfs hv hc in
open Classical in
/-- The row sum `∑ⱼ A i j d j` as a sum over hypers. -/
theorem row_hb (t : Nat → Bool) (d : Nat → Nat) (i : Nat) :
    fsum fs.length (fun j => hbA fs c t d i j * d j) =
      lsum (c.map fun h => fsum fs.length fun j =>
        (if HBEdge fs t d h i j then mulH h else 0) * d j) := by
  unfold hbA
  rw [← Quiver.fsum_lsum]
  apply Quiver.fsum_congr; intro j _
  rw [Quiver.lsum_map_mul_right]

open Classical in
/-- Per hyper: `T_i · (its share of the row sum) ≤ κ · contrib_i` (`κ = κ` of the role at `i`). -/
theorem hb_hyper {t : Nat → Bool} {d : Nat → Nat} (hdu : ∀ j < fs.length, t j = false → d j % 2 = 0)
    {i : Nat} (hi : i < fs.length) {h : SHyper} (hh : h ∈ c) :
    (fs.getD i .G2).data.target * fsum fs.length (fun j =>
        (if HBEdge fs t d h i j then mulH h else 0) * d j) ≤
      (if t i then (Role.soV (d i)).κ else (Role.uspF (d i / 2)).κ) *
        contribAt (gaugeOf fs) i h := by
  have hl := len_gaugeOf fs
  by_cases hex : ∃ j, j < fs.length ∧ HBEdge fs t d h i j
  · obtain ⟨j, hj, e⟩ := hex
    have hs : fsum fs.length (fun j' => (if HBEdge fs t d h i j' then mulH h else 0) * d j') =
        mulH h * d j := by
      rw [fsum_eq_ssum, ssum_single hj]
      · rw [if_pos e]
      · intro b _ hbj
        rw [if_neg (fun e' => hbj (Gon2.unique e.1 e'.1))]; simp
    rw [hs]
    obtain ⟨g, hne, h1, h2⟩ := e
    have hdj : t j = false → 2 * (d j / 2) = d j := fun htj => by
      have := hdu j hj htj; omega
    cases hti : t i
    · obtain ⟨ra, rb⟩ := h2 hti
      have htj : t j = true := by revert hne; rw [hti]; cases t j <;> simp
      have := contrib_role hfs hv hc hh g ra rb
      simp only [Bool.false_eq_true, if_false]
      rw [this]; simp only [Role.dimR]
      apply Nat.le_of_eq; ac_rfl
    · obtain ⟨ra, rb⟩ := h1 hti
      have htj : t j = false := by revert hne; rw [hti]; cases t j <;> simp
      have := contrib_role hfs hv hc hh g ra rb
      simp only [if_true]
      rw [this]; simp only [Role.dimR, hdj htj]
      apply Nat.le_of_eq; ac_rfl
  · have hs : fsum fs.length (fun j' => (if HBEdge fs t d h i j' then mulH h else 0) * d j') = 0 :=
      Quiver.SOUSp.fsum_zero_of_lt _ (fun j hj => by
        rw [if_neg (fun e => hex ⟨j, hj, e⟩)]; simp)
    rw [hs]; simp

open Classical in
/-- The budget of node `i`: `∑ⱼ A i j d j ≤ κ`. -/
theorem hb_row_le {t : Nat → Bool} {d : Nat → Nat}
    (hdu : ∀ j < fs.length, t j = false → d j % 2 = 0) {i : Nat} (hi : i < fs.length) :
    fsum fs.length (fun j => hbA fs c t d i j * d j) ≤
      (if t i then (Role.soV (d i)).κ else (Role.uspF (d i / 2)).κ) := by
  have hl := len_gaugeOf fs
  have hT := target_pos (hfs _ (getD_mem hi))
  have hconf := hc i (hl ▸ hi)
  rw [targetAt, fac_gaugeOf fs hi] at hconf
  apply Nat.le_of_mul_le_mul_left _ hT
  rw [row_hb, lsum_map_mul_left']
  calc lsum (c.map fun h => (fs.getD i .G2).data.target * fsum fs.length fun j =>
          (if HBEdge fs t d h i j then mulH h else 0) * d j)
      ≤ lsum (c.map fun h => (if t i then (Role.soV (d i)).κ else (Role.uspF (d i / 2)).κ) *
          contribAt (gaugeOf fs) i h) := lsum_map_le c (fun h hh => hb_hyper hfs hv hc hdu hi hh)
    _ = _ := by rw [← lsum_map_mul_left', hconf, Nat.mul_comm]

/-- **Every conformal content contains an SO–USp quiver.** For any typing (`SO(d)` with
`d ≥ 3`, `USp(d)` with `d ≥ 2` even), the half-bifundamental subquiver `hbA` satisfies the
balance inequalities `Quiver.SOUSp.Q` (vectors, fundamentals and all other matter only use budget). -/
theorem sousp_of_content (t : Nat → Bool) (d : Nat → Nat)
    (hso : ∀ i < fs.length, t i = true → 3 ≤ d i)
    (husp : ∀ i < fs.length, t i = false → 2 ≤ d i ∧ d i % 2 = 0) :
    Quiver.SOUSp.Q fs.length (hbA fs c t d) t d := by
  have hdu : ∀ j < fs.length, t j = false → d j % 2 = 0 := fun j hj ht => (husp j hj ht).2
  refine ⟨fun i j hp => ?_, hso, fun i hi ht => (husp i hi ht).1, fun i hi ht => ?_,
    fun i hi ht => ?_⟩
  · obtain ⟨h, _, e⟩ := hbA_pos hp; exact e.2.1
  · have := hb_row_le hfs hv hc hdu hi
    rw [if_pos ht] at this
    have := hso i hi ht
    simp only [Role.κ] at *
    omega
  · have := hb_row_le hfs hv hc hdu hi
    rw [if_neg (by rw [ht]; decide)] at this
    have := husp i hi ht
    simp only [Role.κ] at *
    omega

/-- **SO–USp components** (`classification_sousp` applied to a content): if the
half-bifundamental subquiver is connected, it is of finite ADE shape, or an exactly balanced
cycle (then every other hyper at its nodes is absent: the balance is exact), or it contains a
non-cycle affine diagram with the pairing constraints. -/
theorem sousp_content_classification (t : Nat → Bool) (d : Nat → Nat)
    (hso : ∀ i < fs.length, t i = true → 3 ≤ d i)
    (husp : ∀ i < fs.length, t i = false → 2 ≤ d i ∧ d i % 2 = 0) (hn : 0 < fs.length)
    (hconn : Quiver.Connected fs.length (hbA fs c t d)) :
    let A := hbA fs c t d
    let n := fs.length
    (∃ P vs, Quiver.IsFiniteADE P ∧ Quiver.IsoTo n A P vs) ∨
    (∃ m vs, 0 < m ∧ Quiver.IsoTo n A (Quiver.cycle m) vs ∧
      ∀ i < n, fsum n (fun j => A i j * d j) + Quiver.SOUSp.cpd t i = 2 * d i + Quiver.SOUSp.cmd t i) ∨
    ((∀ m vs, 0 < m → ¬ Quiver.Embeds n A (Quiver.cycle m) vs) ∧
      ∃ P vs, ((∃ L, P = Quiver.dtilde L) ∨ P = Quiver.e6t ∨ P = Quiver.e7t ∨ P = Quiver.e8t) ∧
        Quiver.Embeds n A P vs ∧
        Quiver.Shifted.Setup n P.m A P.adj (fun a => vs.getD a 0) P.δ (Quiver.SOUSp.y t d)
          (Quiver.SOUSp.cpy n A t) (Quiver.SOUSp.cmd t) ∧
        fsum P.m (fun a => P.δ a * Quiver.SOUSp.cpy n A t (vs.getD a 0)) ≤
          fsum P.m (fun a => P.δ a * Quiver.SOUSp.cmd t (vs.getD a 0)) ∧
        (fsum P.m (fun a => P.δ a * Quiver.SOUSp.cmd t (vs.getD a 0)) ≤
            fsum P.m (fun a => P.δ a * Quiver.SOUSp.cpy n A t (vs.getD a 0)) →
          Quiver.IsoTo n A P vs ∧
            ∀ i < n, fsum n (fun j => A i j * d j) + Quiver.SOUSp.cpd t i =
              2 * d i + Quiver.SOUSp.cmd t i)) :=
  Quiver.classification_sousp _ _ t d hn (hbA_symm fs c t d) hbA_supported hconn
    (sousp_of_content hfs hv hc t d hso husp)

end Model2

end Semisimple
end N2
