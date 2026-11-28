import N2Classification.Semisimple.FinalClean
import N2Classification.Semisimple.FinalComp
import N2Classification.Semisimple.SUFinalLoad

/-!
# Census assumption C3: trifundamentals force an all-`SU(2)` component

For an arbitrary conformal content of admissible factors (`gaugeOf fs`):

* `tri_cases`: a hyper charged under three distinct factors (a 3-gon of [BT] Table 4) has
  either three `SU(2)` doublet legs (the trifundamental `SU(2)³`), or it is a half-hyper with two
  `SU(2)` doublet legs and one `USp(4) = SO(5)` leg in its `4` (`½(2,2,4)`). `three_exact`: no
  fourth factor is charged.
* `leg_facts`: the role data (`role_facts`) at any leg of a multi-charged hyper.
* **`su2_world`** (census C3, `docs/CENSUS.md` §3.2): in a charge-connected conformal content,
  if some 3-gon has no `USp(4)` leg (i.e. it is the trifundamental `SU(2)³`), every factor is
  `SU(2)` (`= USp(2) = Spin(3)`). Component form: `su2_world_reach`.

Proof (budget argument, all roles): call an `SU(2)` *strong* if it carries a multi-charged
hyper all of whose legs are `SU(2)` doublets (`DblHyp`); such a hyper uses at least half of
its budget (`dbl_load`: `T ≤ 2·contrib`). Any other hyper at a strong node therefore uses at
most half (`2·contrib ≤ T`); by `contrib_role` a 2-gon `R ⊗ R'` at the doublet costs
`mulH · dim R' · T / 8`, so `mulH · dim R' ≤ 4`, and [BT] Table 3 leaves only (`small_partner`)
the bifundamental `(2,2)` with another `SU(2)` (whose doublet is again strong) and `½(2,3)` with
an `SU(2)` acting as `SO(3)` (saturated by it, `sat_O3`); a 3-gon at the doublet with a `USp(4)`
leg costs the whole budget. The adjoint of an `SU(2)` costs `≥ T` in any 2-gon. So the set of
`SU(2)` nodes that are strong, or saturated by one hyper whose other legs are strong, is closed
under the charge graph (`su2_step`).
-/

namespace N2
namespace Semisimple

open Quiver (fsum)

/-- `x` is an `SU(2)` charged by `h` in its doublet. -/
def LegA (fs : List Factor) (h : SHyper) (x : Nat) : Prop :=
  fs.getD x .G2 = .A 1 ∧ wAt h x = [1]

/-- `x` is a `USp(4) = SO(5)` charged by `h` in its `4`. -/
def LegU (fs : List Factor) (h : SHyper) (x : Nat) : Prop :=
  isU4 (fs.getD x .G2) ∧ wAt h x = fundW (fs.getD x .G2)

theorem not_isU4_A1 : ¬ isU4 (Factor.A 1) := by simp [isU4]

theorem LegA.not_U {fs : List Factor} {h : SHyper} {x : Nat} (hA : LegA fs h x) :
    ¬ isU4 (fs.getD x .G2) := by rw [hA.1]; exact not_isU4_A1

theorem LegU.not_A {fs : List Factor} {h : SHyper} {x : Nat} (hU : LegU fs h x) :
    fs.getD x .G2 ≠ .A 1 := fun e => not_isU4_A1 (e ▸ hU.1)

theorem uspF1_mem_A1 : Role.uspF 1 ∈ roles (.A 1) [1] := by decide

theorem uspF2_mem_U4 {f : Factor} (hU : isU4 f) : Role.uspF 2 ∈ roles f (fundW f) := by
  rcases hU with rfl | rfl <;> decide

/-- The leg of a role `uspF 1` or `uspF 2`. -/
theorem leg_of_uspF1 {f : Factor} (hf : f.Adm) {w : List Nat} (h : Role.uspF 1 ∈ roles f w) :
    f = .A 1 ∧ w = [1] := uspF1_role hf h

theorem leg_of_uspF2 {f : Factor} {w : List Nat} (h : Role.uspF 2 ∈ roles f w) :
    isU4 f ∧ w = fundW f := by
  rcases role_of_uspF h with ⟨rfl, rfl⟩ | ⟨-, h1, -⟩ | ⟨rfl, -, rfl⟩
  · exact ⟨.inr rfl, by decide⟩
  · omega
  · exact ⟨.inl rfl, by decide⟩

/-- Roles of the defining doublet of `SU(2)`. -/
theorem roles_A1_one {r : Role} (h : r ∈ roles (.A 1) [1]) : r = .suF 2 ∨ r = .uspF 1 := by
  rcases roles_A1_mem h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩
  · exact .inl e
  · exact .inr e
  · simp at e

theorem dimR_ge_two {r : Role} (h : r.ok) : 2 ≤ r.dimR := by
  cases r <;> simp only [Role.ok, Role.dimR] at h ⊢ <;> omega

/-- **Small partners of an `SU(2)` doublet** ([BT] Table 3): a 2-gon at an `SU(2)` doublet
costing at most half of its budget is the bifundamental with an `SU(2)` doublet, or a half-hyper
with a vector of `SO(3)` (`SO(4)` does not occur as a factor). -/
theorem small_partner {ra rb : Role} (hra : ra = .suF 2 ∨ ra = .uspF 1) (hrb : rb.ok)
    (half : Bool)
    (hcond : (btHalf ra rb || btHalf rb ra || (!half && (btFull ra rb || btFull rb ra))) = true)
    (hle : (if half then 1 else 2) * rb.dimR ≤ 4) :
    ((rb = .suF 2 ∨ rb = .uspF 1) ∧ half = false) ∨ rb = .soV 3 ∨ rb = .soV 4 := by
  rcases hra with rfl | rfl <;> cases rb <;> cases half <;>
    simp only [btHalf, btFull, Role.ok, Role.dimR, Role.suF.injEq, Role.uspF.injEq,
      Role.soV.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false, false_or, or_false,
      false_and, and_false, true_and, and_true, reduceCtorEq] at hcond hrb hle ⊢ <;> omega

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- Role data at a leg of a hyper charged at (at least) two factors. -/
theorem leg_facts {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length) (hb : b < fs.length)
    (hab : a ≠ b) (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    {r : Role} (hr : r ∈ roles (fs.getD a .G2) (wAt h a)) :
    RoleFacts (fs.getD a .G2) (wAt h a) r := by
  have hl := len_gaugeOf fs
  have hvh := hv h hh
  have t := two_ind_le (hwf_of hfs) hc hh hvh (hl ▸ ha) (hl ▸ hb) hab
    (hfd_of hfs b (hl ▸ hb)) hntb
  have la := hvh.2.1 a (hl ▸ ha)
  have hnt := hnta
  unfold TrivAt at hnt
  rw [targetAt] at t
  rw [fac_gaugeOf fs ha] at t la hnt
  exact role_facts (hfs _ (getD_mem ha)) hr la hnt t

/-- At an `SU(2)` doublet leg: `T = 8 · ind`, `dim = 2`. -/
theorem legA_facts {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : a ≠ b) (hnta : ¬ TrivAt (gaugeOf fs) h a)
    (hntb : ¬ TrivAt (gaugeOf fs) h b) (hA : LegA fs h a) :
    (fs.getD a .G2).data.target = 8 * (fs.getD a .G2).data.ind (wAt h a) ∧
      (fs.getD a .G2).data.dim (wAt h a) = 2 := by
  obtain ⟨e1, e2, -, -⟩ := leg_facts hfs hv hc hh ha hb hab hnta hntb
    (r := .uspF 1) (by rw [hA.1, hA.2]; exact uspF1_mem_A1)
  exact ⟨e1, e2⟩

/-- At a `USp(4)` leg in its `4`: `T = 12 · ind`, `dim = 4`. -/
theorem legU_facts {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : a ≠ b) (hnta : ¬ TrivAt (gaugeOf fs) h a)
    (hntb : ¬ TrivAt (gaugeOf fs) h b) (hU : LegU fs h a) :
    (fs.getD a .G2).data.target = 12 * (fs.getD a .G2).data.ind (wAt h a) ∧
      (fs.getD a .G2).data.dim (wAt h a) = 4 := by
  obtain ⟨e1, e2, -, -⟩ := leg_facts hfs hv hc hh ha hb hab hnta hntb
    (r := .uspF 2) (by rw [hU.2]; exact uspF2_mem_U4 hU.1)
  exact ⟨e1, e2⟩

/-- **[BT] Table 4, by legs.** -/
theorem tri_cases {h : SHyper} (hh : h ∈ c) {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    (LegA fs h a ∧ LegA fs h b ∧ LegA fs h d) ∨
    (h.half = true ∧ ((LegA fs h a ∧ LegA fs h b ∧ LegU fs h d) ∨
      (LegA fs h a ∧ LegU fs h b ∧ LegA fs h d) ∨ (LegU fs h a ∧ LegA fs h b ∧ LegA fs h d))) := by
  have ht := multi_charged_triple' hfs hv hc hh ha hb hd hab had hbd hnta hntb hntd
  simp only [btTripleOK, List.any_eq_true] at ht
  obtain ⟨ra, hra, rb, hrb, rd, hrd, hx⟩ := ht
  have L1 : ∀ {x : Nat} {r : Role}, x < fs.length → r ∈ roles (fs.getD x .G2) (wAt h x) →
      r = .uspF 1 → LegA fs h x := fun hx hr e => by
    subst e; exact leg_of_uspF1 (hfs _ (getD_mem hx)) hr
  have L2 : ∀ {x : Nat} {r : Role}, r ∈ roles (fs.getD x .G2) (wAt h x) →
      r = .uspF 2 → LegU fs h x := fun hr e => by
    subst e; exact leg_of_uspF2 hr
  simp only [isU1, isU2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with ⟨⟨e1, e2⟩, e3⟩ | ⟨hf, ((⟨⟨e1, e2⟩, e3⟩ | ⟨⟨e1, e2⟩, e3⟩) | ⟨⟨e1, e2⟩, e3⟩)⟩
  · exact .inl ⟨L1 ha hra e1, L1 hb hrb e2, L1 hd hrd e3⟩
  · exact .inr ⟨hf, .inl ⟨L1 ha hra e1, L1 hb hrb e2, L2 hrd e3⟩⟩
  · exact .inr ⟨hf, .inr (.inl ⟨L1 ha hra e1, L2 hrb e2, L1 hd hrd e3⟩)⟩
  · exact .inr ⟨hf, .inr (.inr ⟨L2 hra e1, L1 hb hrb e2, L1 hd hrd e3⟩)⟩

/-- A 3-gon is charged at its three factors only. -/
theorem three_exact {h : SHyper} (hh : h ∈ c) {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    ∀ e < fs.length, e ≠ a → e ≠ b → e ≠ d → TrivAt (gaugeOf fs) h e := by
  intro e he hea heb hed
  rcases hyper_cases hfs hv hc hh ha hnta with H | ⟨b', _, _, _, H2, -⟩ |
      ⟨b', _, d', _, _, _, _, _, _, H3, -⟩
  · exact absurd (H b hb (Ne.symm hab)) hntb
  · have e1 : b = b' := Classical.byContradiction fun hn => hntb (H2 b hb (Ne.symm hab) hn)
    have e2 : d = b' := Classical.byContradiction fun hn => hntd (H2 d hd (Ne.symm had) hn)
    exact absurd (e1.trans e2.symm) hbd
  · have e1 : b = b' ∨ b = d' := Classical.byContradiction fun hn =>
      hntb (H3 b hb (Ne.symm hab) (fun x => hn (.inl x)) (fun x => hn (.inr x)))
    have e2 : d = b' ∨ d = d' := Classical.byContradiction fun hn =>
      hntd (H3 d hd (Ne.symm had) (fun x => hn (.inl x)) (fun x => hn (.inr x)))
    exact H3 e he hea (by omega) (by omega)

omit hv hc in
/-- `dimExcept` of a hyper charged exactly at `a, b, d`. -/
theorem dimExcept_tri {h : SHyper} {a b d : Nat} (hb : b < fs.length) (hd : d < fs.length)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (H3 : ∀ e < fs.length, e ≠ a → e ≠ b → e ≠ d → TrivAt (gaugeOf fs) h e) :
    dimExcept (gaugeOf fs) h a =
      (fs.getD b .G2).data.dim (wAt h b) * (fs.getD d .G2).data.dim (wAt h d) := by
  have hl := len_gaugeOf fs
  unfold dimExcept
  rw [fprod_two (hl ▸ hb) (hl ▸ hd) hbd, if_neg (Ne.symm hab), if_neg (Ne.symm had),
    fac_gaugeOf fs hb, fac_gaugeOf fs hd]
  intro e he h1 h2
  by_cases hea : e = a
  · simp [hea]
  · rw [if_neg hea]
    have := H3 e (hl ▸ he) hea h1 h2
    unfold TrivAt at this
    rw [this]; exact dim_zeroW (hwf_of hfs e he)

/-- The contribution of a 3-gon at its leg `a`. -/
theorem contrib_tri {h : SHyper} (hh : h ∈ c) {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    contribAt (gaugeOf fs) a h = mulH h * (fs.getD a .G2).data.ind (wAt h a) *
      ((fs.getD b .G2).data.dim (wAt h b) * (fs.getD d .G2).data.dim (wAt h d)) := by
  unfold contribAt
  rw [dimExcept_tri hfs hb hd hab had hbd
    (three_exact hfs hv hc hh ha hb hd hab had hbd hnta hntb hntd), fac_gaugeOf fs ha]

/-! ## The strong `SU(2)` nodes -/

/-- Every leg of `h` is an `SU(2)` doublet. -/
def DblHyp (fs : List Factor) (h : SHyper) : Prop :=
  ∀ y < fs.length, ¬ TrivAt (gaugeOf fs) h y → LegA fs h y

omit hfs hv hc in
theorem DblHyp_A1 {h : SHyper} (hD : DblHyp fs h) {x : Nat} (hx : x < fs.length)
    (hnt : ¬ TrivAt (gaugeOf fs) h x) : fs.getD x .G2 = .A 1 := (hD x hx hnt).1

/-- **A doublet hyper uses at least half of the budget** at each of its legs. -/
theorem dbl_load {h : SHyper} (hh : h ∈ c) (hD : DblHyp fs h) {x z : Nat} (hx : x < fs.length)
    (hz : z < fs.length) (hxz : x ≠ z) (hntx : ¬ TrivAt (gaugeOf fs) h x)
    (hntz : ¬ TrivAt (gaugeOf fs) h z) :
    (fs.getD x .G2).data.target ≤ 2 * contribAt (gaugeOf fs) x h := by
  have hAx := hD x hx hntx
  obtain ⟨hT, -⟩ := legA_facts hfs hv hc hh hx hz hxz hntx hntz hAx
  rcases hyper_cases hfs hv hc hh hx hntx with H | ⟨b, hb, hbx, hntb, H2, -⟩ |
      ⟨b, hb, d, hd, hbx, hdx, hbd, hntb, hntd, -, -⟩
  · exact absurd (H z hz (Ne.symm hxz)) hntz
  · have g := Gon2_of_two hfs hv hc hh hx hb hbx hntx hntb H2
    obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh g
    have hcr := contrib_role hfs hv hc hh g hra hrb
    have hAb := hD b hb hntb
    rw [hAx.1, hAx.2] at hra
    rw [hAb.1, hAb.2] at hrb
    have hm : mulH h = 2 := by
      unfold mulH
      cases e : h.half
      · rfl
      · rw [e] at hcond
        rcases roles_A1_one hra with rfl | rfl <;> rcases roles_A1_one hrb with rfl | rfl <;>
          simp [btHalf, btFull] at hcond
    rw [hm] at hcr
    rcases roles_A1_one hra with rfl | rfl <;> rcases roles_A1_one hrb with rfl | rfl <;>
      simp only [Role.κ, Role.dimR] at hcr <;> omega
  · have hAb := hD b hb hntb
    have hAd := hD d hd hntd
    have db := (legA_facts hfs hv hc hh hb hx hbx hntb hntx hAb).2
    have dd := (legA_facts hfs hv hc hh hd hx hdx hntd hntx hAd).2
    rw [contrib_tri hfs hv hc hh hx hb hd (Ne.symm hbx) (Ne.symm hdx) hbd hntx hntb hntd, db, dd,
      hT]
    have := mulH_pos h
    generalize (fs.getD x .G2).data.ind (wAt h x) = I at *
    generalize mulH h = M at *
    have : I ≤ M * I := Nat.le_mul_of_pos_left I this
    rw [show M * I * (2 * 2) = 4 * (M * I) from Nat.mul_comm _ _]
    omega

/-- `x` carries a multi-charged hyper whose legs are all `SU(2)` doublets. -/
def StrongA (fs : List Factor) (c : List SHyper) (x : Nat) : Prop :=
  ∃ h ∈ c, ¬ TrivAt (gaugeOf fs) h x ∧
    (∃ z < fs.length, z ≠ x ∧ ¬ TrivAt (gaugeOf fs) h z) ∧ DblHyp fs h

/-- The invariant: an `SU(2)` that is strong, or saturated by one hyper whose other legs are
strong (the `SO(3)` ends `½(2,3)`). -/
def SU2W (fs : List Factor) (c : List SHyper) (x : Nat) : Prop :=
  fs.getD x .G2 = .A 1 ∧ (StrongA fs c x ∨ ∃ h₀ ∈ c, (∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h x) ∧
    ∀ z < fs.length, z ≠ x → ¬ TrivAt (gaugeOf fs) h₀ z → StrongA fs c z)

theorem StrongA.A1 {x : Nat} (hS : StrongA fs c x) : fs.getD x .G2 = .A 1 := by
  obtain ⟨h, hh, hnt, -, hD⟩ := hS
  exact DblHyp_A1 hD (charged_lt_len hfs hv hc hh hnt) hnt

theorem StrongA.SU2W {x : Nat} (hS : StrongA fs c x) : SU2W fs c x :=
  ⟨hS.A1 hfs hv hc, .inl hS⟩

/-- A second hyper at a strong node `x`, using at most half of the budget, leads to an `SU(2)`
in the invariant. -/
theorem su2_partner {x : Nat} (hSx : StrongA fs c x) {h : SHyper} (hh : h ∈ c) {y : Nat}
    (hx : x < fs.length) (hy : y < fs.length) (hxy : x ≠ y) (hntx : ¬ TrivAt (gaugeOf fs) h x)
    (hnty : ¬ TrivAt (gaugeOf fs) h y)
    (hle : 2 * contribAt (gaugeOf fs) x h ≤ (fs.getD x .G2).data.target) : SU2W fs c y := by
  have hAx := hSx.A1 hfs hv hc
  have hT := target_pos (hfs _ (getD_mem hx))
  rcases hyper_cases hfs hv hc hh hx hntx with H | ⟨b, hb, hbx, hntb, H2, -⟩ |
      ⟨b, hb, d, hd, hbx, hdx, hbd, hntb, hntd, H3, -⟩
  · exact absurd (H y hy (Ne.symm hxy)) hnty
  · have hby : b = y := Classical.byContradiction fun hn => hnty (H2 y hy (Ne.symm hxy) (Ne.symm hn))
    subst hby
    have g := Gon2_of_two hfs hv hc hh hx hb hbx hntx hntb H2
    obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh g
    have hcr := contrib_role hfs hv hc hh g hra hrb
    have hokb := (own_ok hfs hv hc hh g.symm hrb hra).2.1
    have hd2 := dimR_ge_two hokb
    have hra' := hra
    rw [hAx] at hra'
    rcases roles_A1_mem hra' with ⟨rfl, hwx⟩ | ⟨rfl, hwx⟩ | ⟨rfl, -⟩
    rotate_right
    · -- the adjoint costs the whole budget
      exfalso
      simp only [Role.κ] at hcr
      have := mulH_pos h
      generalize (fs.getD x .G2).data.target = T at *
      generalize mulH h = M at *
      have h1 : T * 2 ≤ M * T * rb.dimR := by
        calc T * 2 ≤ T * rb.dimR := Nat.mul_le_mul_left _ hd2
          _ ≤ M * T * rb.dimR := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left T this)
      omega
    all_goals
      have hle' : mulH h * rb.dimR ≤ 4 := by
        simp only [Role.κ] at hcr
        refine Nat.le_of_mul_le_mul_right (c := (fs.getD x .G2).data.target) ?_ hT
        have : mulH h * rb.dimR * (fs.getD x .G2).data.target =
            mulH h * (fs.getD x .G2).data.target * rb.dimR := by ac_rfl
        omega
      have hsp := small_partner (by simp) hokb h.half hcond (by unfold mulH at hle'; exact hle')
      rcases hsp with ⟨hrb' | hrb', -⟩ | hrb' | hrb' <;> subst hrb'
      · -- bifundamental with an `SU(2)` doublet
        obtain ⟨n, hf, hn, hw⟩ := role_of_suF hrb
        have hn1 : n = 1 := by omega
        subst hn1
        have hw1 : wAt h b = [1] := by rcases hw with hw | hw <;> rw [hw] <;> decide
        refine StrongA.SU2W hfs hv hc ⟨h, hh, hntb, ⟨x, hx, Ne.symm hbx, hntx⟩,
          fun e he hnte => ?_⟩
        by_cases e1 : e = x
        · subst e1; exact ⟨hAx, hwx⟩
        · by_cases e2 : e = b
          · subst e2; exact ⟨hf, hw1⟩
          · exact absurd (H2 e he e1 e2) hnte
      · obtain ⟨hf, hw1⟩ := uspF1_role (hfs _ (getD_mem hb)) hrb
        refine StrongA.SU2W hfs hv hc ⟨h, hh, hntb, ⟨x, hx, Ne.symm hbx, hntx⟩,
          fun e he hnte => ?_⟩
        by_cases e1 : e = x
        · subst e1; exact ⟨hAx, hwx⟩
        · by_cases e2 : e = b
          · subst e2; exact ⟨hf, hw1⟩
          · exact absurd (H2 e he e1 e2) hnte
      all_goals
        -- an `SU(2)` acting as `SO(3)`, saturated by `h`
        have hadm := hfs _ (getD_mem hb)
        have hO : fs.getD b .G2 = .A 1 ∧ wAt h b = [2] := by
          rcases role_of_soV hrb with ⟨n, hf, h1, -⟩ | ⟨n, hf, h1, -⟩ | ⟨hf, -, hw⟩ |
              ⟨-, h1, -⟩ | ⟨-, h1, -⟩
          · rw [hf] at hadm; simp [Factor.Adm] at hadm; omega
          · rw [hf] at hadm; simp [Factor.Adm] at hadm; omega
          · exact ⟨hf, hw⟩
          · omega
          · omega
        obtain ⟨h₀, hh₀, -, -, -, -, htr⟩ := sat_O3 hfs hv hc hb ⟨hO.1, h, hh, x, g.symm, hO.2⟩
        have e0 : h = h₀ := Classical.byContradiction fun hn =>
          hntb (htr h ((List.mem_erase_of_ne hn).mpr hh))
        subst e0
        refine ⟨hO.1, .inr ⟨h, hh, htr, fun z hz hzb hntz => ?_⟩⟩
        have : z = x := Classical.byContradiction fun hn => hntz (H2 z hz hn hzb)
        subst this; exact hSx
  · -- a 3-gon at `x`
    have hLx : ¬ LegU fs h x := fun hU => hU.not_A hAx
    rcases tri_cases hfs hv hc hh hx hb hd (Ne.symm hbx) (Ne.symm hdx) hbd hntx hntb hntd with
      ⟨hA1, hA2, hA3⟩ | ⟨hf, H⟩
    · refine StrongA.SU2W hfs hv hc ⟨h, hh, hnty, ⟨x, hx, hxy, hntx⟩,
        fun e he hnte => ?_⟩
      by_cases e1 : e = x
      · subst e1; exact hA1
      · by_cases e2 : e = b
        · subst e2; exact hA2
        · by_cases e3 : e = d
          · subst e3; exact hA3
          · exact absurd (H3 e he e1 e2 e3) hnte
    · exfalso
      have hcon := contrib_tri hfs hv hc hh hx hb hd (Ne.symm hbx) (Ne.symm hdx) hbd hntx hntb
        hntd
      have hm : mulH h = 1 := by unfold mulH; rw [hf]; rfl
      rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
      · have T1 := (legA_facts hfs hv hc hh hx hb (Ne.symm hbx) hntx hntb h1).1
        have D2 := (legA_facts hfs hv hc hh hb hx hbx hntb hntx h2).2
        have D3 := (legU_facts hfs hv hc hh hd hx hdx hntd hntx h3).2
        rw [hcon, hm, D2, D3] at hle
        rw [T1] at hle hT
        omega
      · have T1 := (legA_facts hfs hv hc hh hx hb (Ne.symm hbx) hntx hntb h1).1
        have D2 := (legU_facts hfs hv hc hh hb hx hbx hntb hntx h2).2
        have D3 := (legA_facts hfs hv hc hh hd hx hdx hntd hntx h3).2
        rw [hcon, hm, D2, D3] at hle
        rw [T1] at hle hT
        omega
      · exact hLx h1

/-- **The closure step.** -/
theorem su2_step {h : SHyper} (hh : h ∈ c) {x y : Nat} (hntx : ¬ TrivAt (gaugeOf fs) h x)
    (hnty : ¬ TrivAt (gaugeOf fs) h y) (hS : SU2W fs c x) : SU2W fs c y := by
  by_cases exy : x = y
  · subst exy; exact hS
  have hx := charged_lt_len hfs hv hc hh hntx
  have hy := charged_lt_len hfs hv hc hh hnty
  obtain ⟨hAx, hS | ⟨h₀, hh₀, hsat, hz⟩⟩ := hS
  · obtain ⟨h₁, hh₁, hnt₁, ⟨z, hz, hzx, hntz⟩, hD⟩ := hS
    by_cases e : h = h₁
    · subst e
      exact ⟨DblHyp_A1 hD hy hnty, .inl ⟨h, hh, hnty, ⟨x, hx, exy, hntx⟩, hD⟩⟩
    · have hload := dbl_load hfs hv hc hh₁ hD hx hz (Ne.symm hzx) hnt₁ hntz
      have hsum := lsum_two hh₁ hh (Ne.symm e) (contribAt (gaugeOf fs) x)
      have hl := len_gaugeOf fs
      have hcx := hc x (hl ▸ hx)
      rw [targetAt, fac_gaugeOf fs hx] at hcx
      exact su2_partner hfs hv hc ⟨h₁, hh₁, hnt₁, ⟨z, hz, hzx, hntz⟩, hD⟩ hh hx hy exy hntx
        hnty (by omega)
  · by_cases e : h = h₀
    · subst e
      exact (hz y hy (Ne.symm exy) hnty).SU2W hfs hv hc
    · exact absurd (hsat h ((List.mem_erase_of_ne e).mpr hh)) hntx

/-- **Census C3, component form.** If a 3-gon `h₀` (charged at the distinct factors `a, b, d`)
has no `USp(4)` leg, i.e. it is the trifundamental of `SU(2)³`, then every factor in the charge
component of `a` is `SU(2)`. -/
theorem su2_world_reach {h₀ : SHyper} (hh₀ : h₀ ∈ c) {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h₀ a) (hntb : ¬ TrivAt (gaugeOf fs) h₀ b)
    (hntd : ¬ TrivAt (gaugeOf fs) h₀ d)
    (hno : ¬ isU4 (fs.getD a .G2) ∧ ¬ isU4 (fs.getD b .G2) ∧ ¬ isU4 (fs.getD d .G2)) :
    ∀ x, Quiver.Reach (linkA fs c) a x → fs.getD x .G2 = .A 1 := by
  have hlegs : LegA fs h₀ a ∧ LegA fs h₀ b ∧ LegA fs h₀ d := by
    rcases tri_cases hfs hv hc hh₀ ha hb hd hab had hbd hnta hntb hntd with H | ⟨-, H⟩
    · exact H
    · rcases H with ⟨-, -, h3⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -⟩
      · exact absurd h3.1 hno.2.2
      · exact absurd h2.1 hno.2.1
      · exact absurd h1.1 hno.1
  have H3 := three_exact hfs hv hc hh₀ ha hb hd hab had hbd hnta hntb hntd
  have hD : DblHyp fs h₀ := by
    intro e he hnte
    by_cases e1 : e = a
    · subst e1; exact hlegs.1
    · by_cases e2 : e = b
      · subst e2; exact hlegs.2.1
      · by_cases e3 : e = d
        · subst e3; exact hlegs.2.2
        · exact absurd (H3 e he e1 e2 e3) hnte
  have base : SU2W fs c a :=
    StrongA.SU2W hfs hv hc ⟨h₀, hh₀, hnta, ⟨b, hb, Ne.symm hab, hntb⟩, hD⟩
  intro x hr
  exact (reach_closed (S := SU2W fs c) (fun h hh x y hx hy hS => su2_step hfs hv hc hh hx hy hS)
    hr base).1

/-- **Census C3** ([BT] §3.4; `docs/CENSUS.md` §3.2). In a charge-connected conformal content
of admissible factors, if some hyper is a 3-gon without a `USp(4)` leg (the trifundamental
`SU(2)³`), then every factor is `SU(2) = USp(2) = Spin(3)`. -/
theorem su2_world (hconn : ChargeConnected fs c) {h₀ : SHyper} (hh₀ : h₀ ∈ c) {a b d : Nat}
    (ha : a < fs.length) (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (hnta : ¬ TrivAt (gaugeOf fs) h₀ a) (hntb : ¬ TrivAt (gaugeOf fs) h₀ b)
    (hntd : ¬ TrivAt (gaugeOf fs) h₀ d)
    (hno : ¬ isU4 (fs.getD a .G2) ∧ ¬ isU4 (fs.getD b .G2) ∧ ¬ isU4 (fs.getD d .G2)) :
    ∀ x < fs.length, fs.getD x .G2 = .A 1 :=
  fun x hx => su2_world_reach hfs hv hc hh₀ ha hb hd hab had hbd hnta hntb hntd hno x
    (hconn a ha x hx)

end Model

end Semisimple
end N2
