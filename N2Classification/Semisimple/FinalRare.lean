import N2Classification.Semisimple.FinalSOUSp

/-!
# Q7: [BT] §4.1, the three rare 2-gons

[BT] Table 3 contains three 2-gons that can only occur in isolation:
`½(8, 2)` of `SU(3) × SU(2)`, `½(16, 6)` of `SO(9) × USp(6)` (spinor ⊗ fundamental) and
`(7, 4)` of `G₂ × SU(4)`. In an arbitrary conformal content (any other factors, any ranks):

* `su3_su2_rare`: a hyper `(8, R)` of `SU(3) × X` is the half-hyper `½(8, 2)` of `SU(3) × SU(2)`
  and saturates both factors: no other hyper is charged at either node. The component is
  `SU(3) × SU(2)` with `½(8, 2)` (`su3_su2_isolated`).
* `g2_su4_rare`: a hyper of `G₂ × SU(4)` is the full `(7, 4)` (or `(7, 4̄)`); it saturates `G₂`,
  and `SU(4)` carries exactly one more hyper, a full fundamental, charged at `SU(4)` only. The
  component is `G₂ × SU(4)` with `(7, 4) ⊕ 4` (`g2_su4_conformal`).
* `so9_usp6_rare`: a hyper `(16, R)` of `SO(9) × X` is `½(16, 6)` of `SO(9) × USp(6)`; it
  saturates `USp(6)`, and `SO(9)` carries exactly one more hyper, a full vector, charged at
  `SO(9)` only. The component is `SO(9) × USp(6)` with `½(16, 6) ⊕ 9` (`so9_usp6_conformal`).
  **Note.** The extra matter sits at `SO(9)` (`ℓ`: `6·ℓ(16) + 2·ℓ(9) = 24 + 4 = 28 = 4h^∨`), not
  at `USp(6)`, which is already saturated by `½(16,6)` (`16·ℓ(□) = 16 = 4h^∨`). (A text
  extraction of [BT] reads "one half-hyper in the fundamental of USp(6)"; check against the PDF.)

General tools: `ind_pos_adm` (non-trivial irreps of admissible factors have `ind > 0`),
`contrib_pos`, `saturated` (a hyper using the whole budget of a node is the only one charged
there), `local_of_dimExcept_one`.
-/

namespace N2
namespace Semisimple

theorem ind_pos_adm {f : Factor} (hf : f.Adm) {w : List Nat} (hlen : w.length = f.data.rank)
    (hne : w ≠ f.data.zeroW) : 0 < f.data.ind w := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  obtain ⟨hT, hle, -⟩ := entry_facts (fprof f hf) hlen hne (by rw [h0]; omega)
  rw [h0, Nat.mul_zero] at hle; omega

theorem lsum_erase {c : List SHyper} {h₀ : SHyper} (hh : h₀ ∈ c) (f : SHyper → Nat) :
    lsum (c.map f) = f h₀ + lsum ((c.erase h₀).map f) := by
  rw [Quiver.lsum_perm ((List.perm_cons_erase hh).map f)]; rfl

theorem btPairOK_exists {fa fb : Factor} {wa wb : List Nat} {hf : Bool}
    (h : btPairOK fa wa fb wb hf = true) : ∃ ra ∈ roles fa wa, ∃ rb ∈ roles fb wb,
      (btHalf ra rb || btHalf rb ra || (!hf && (btFull ra rb || btFull rb ra))) = true := by
  simp only [btPairOK, List.any_eq_true] at h
  obtain ⟨ra, hra, rb, hrb, h⟩ := h
  exact ⟨ra, hra, rb, hrb, h⟩

theorem roles_A1_mem {w : List Nat} {r : Role} (h : r ∈ roles (.A 1) w) :
    (r = .suF 2 ∧ w = [1]) ∨ (r = .uspF 1 ∧ w = [1]) ∨ (r = .soV 3 ∧ w = [2]) := by
  simp only [roles] at h
  by_cases h1 : w = [1] <;> by_cases h2 : w = [2] <;> simp_all [ω, single]

theorem roles_A3_mem {w : List Nat} {r : Role} (h : r ∈ roles (.A 3) w) :
    (r = .suF 4 ∧ (w = [1, 0, 0] ∨ w = [0, 0, 1])) ∨ (r = .soV 6 ∧ w = [0, 1, 0]) := by
  simp only [roles] at h
  by_cases h1 : w = ω 3 0 ∨ w = ω 3 (3 - 1) <;> by_cases h2 : w = [0, 1, 0] <;>
    simp_all [ω, single]

theorem roles_C3_mem {w : List Nat} {r : Role} (h : r ∈ roles (.C 3) w) :
    r = .uspF 3 ∧ w = [1, 0, 0] := by
  simp only [roles] at h
  by_cases h1 : w = ω 3 0 <;> simp_all [ω, single]

theorem roles_B4_vec : roles (.B 4) [1, 0, 0, 0] = [.soV 9] := by decide
theorem roles_B4_spin : roles (.B 4) [0, 0, 0, 1] = [.so9S] := by decide
theorem roles_A2_adj : roles (.A 2) [1, 1] = [.su3Adj] := by decide

theorem uspF1_role {f : Factor} (hf : f.Adm) {w : List Nat} (h : Role.uspF 1 ∈ roles f w) :
    f = .A 1 ∧ w = [1] := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    by_cases h1 : n = 1 ∧ w = [1]
    · exact ⟨by rw [h1.1], h1.2⟩
    · simp [h1] at h
      repeat' split at h
      all_goals simp_all
  | B n =>
    simp only [roles, List.mem_append] at h
    repeat' split at h
    all_goals simp_all
  | C n =>
    simp only [Factor.Adm] at hf
    simp only [roles, List.mem_append] at h
    repeat' split at h
    all_goals simp_all
    all_goals omega
  | D n =>
    simp only [roles, List.mem_append] at h
    repeat' split at h
    all_goals simp_all
  | _ => simp [roles] at h

theorem tabA3_small : ∀ e ∈ tabA3.ents, e.ind ≤ 1440 →
    (e.ind = 720 ∧ e.sd = false ∧ (e.w = [1, 0, 0] ∨ e.w = [0, 0, 1])) ∨
    (e.ind = 1440 ∧ e.pr = false) := by decide

theorem tabB4_small : ∀ e ∈ tabB4.ents, e.ind ≤ 2090188800 →
    (e.ind = 1045094400 ∧ e.pr = false ∧ e.w = [1, 0, 0, 0]) ∨
    (e.ind = 2090188800 ∧ e.pr = false) := by decide

theorem T_A3 : (Factor.A 3).data.target = 11520 :=
  ((tabOf_ok (show tabOf (.A 3) = some tabA3 from rfl)).T_eq).symm

theorem T_B4 : (Factor.B 4).data.target = 14631321600 :=
  ((tabOf_ok (show tabOf (.B 4) = some tabB4 from rfl)).T_eq).symm

theorem T_C3 : (Factor.C 3).data.target = 483840 :=
  ((tabOf_ok (show tabOf (.C 3) = some tabC3 from rfl)).T_eq).symm

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

theorem dimExcept_pos {h : SHyper} (hh : h ∈ c) (a : Nat) : 1 ≤ dimExcept (gaugeOf fs) h a :=
  fprod_pos (dims_pos (hwf_of hfs) (hv h hh) a)

theorem contrib_pos {h : SHyper} (hh : h ∈ c) {a : Nat} (ha : a < fs.length)
    (hnt : ¬ TrivAt (gaugeOf fs) h a) : 0 < contribAt (gaugeOf fs) a h := by
  have hl := len_gaugeOf fs
  have la := (hv h hh).2.1 a (hl ▸ ha)
  have hnt' := hnt
  unfold TrivAt at hnt'
  rw [fac_gaugeOf fs ha] at la hnt'
  have hi := ind_pos_adm (hfs _ (getD_mem ha)) la hnt'
  unfold contribAt
  rw [fac_gaugeOf fs ha]
  exact Nat.mul_pos (Nat.mul_pos (mulH_pos h) hi) (dimExcept_pos hfs hv hc hh a)

theorem trivial_of_sum_zero {l : List SHyper} (hl : ∀ h ∈ l, h ∈ c) {a : Nat}
    (ha : a < fs.length) (H : lsum (l.map (contribAt (gaugeOf fs) a)) = 0) :
    ∀ h ∈ l, TrivAt (gaugeOf fs) h a := by
  intro h hh
  refine Classical.byContradiction fun hnt => ?_
  have := contrib_pos hfs hv hc (hl h hh) ha hnt
  have := lsum_le_of_mem' (List.mem_map_of_mem (f := contribAt (gaugeOf fs) a) hh)
  omega

/-- The rest of the content at node `a`, after removing `h₀`. -/
theorem remainder {h₀ : SHyper} (hh : h₀ ∈ c) {a : Nat} (ha : a < fs.length) :
    contribAt (gaugeOf fs) a h₀ + lsum ((c.erase h₀).map (contribAt (gaugeOf fs) a)) =
      (fs.getD a .G2).data.target := by
  have hl := len_gaugeOf fs
  have H := hc a (hl ▸ ha)
  rw [lsum_erase hh, targetAt, fac_gaugeOf fs ha] at H
  exact H

/-- **Saturation.** A hyper using the whole budget of `a` is the only one charged at `a`. -/
theorem saturated {h₀ : SHyper} (hh : h₀ ∈ c) {a : Nat} (ha : a < fs.length)
    (hsat : contribAt (gaugeOf fs) a h₀ = (fs.getD a .G2).data.target) :
    ∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h a := by
  have H := remainder hfs hv hc hh ha
  exact trivial_of_sum_zero hfs hv hc (fun h hm => List.mem_of_mem_erase hm) ha (by omega)

theorem local_of_dimExcept_one {h : SHyper} (hh : h ∈ c) {b : Nat}
    (hd : dimExcept (gaugeOf fs) h b = 1) :
    ∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h e := by
  have hl := len_gaugeOf fs
  intro e he heb
  refine Classical.byContradiction fun hnt => ?_
  have h1 := dimExcept_ge (hwf_of hfs) (hv h hh) (hl ▸ he) (Ne.symm heb)
  have h2 := two_le_dim (hfd_of hfs e (hl ▸ he)) ((hv h hh).2.1 e (hl ▸ he)) hnt
  omega

theorem Gon2_of_two {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a) (hnta : ¬ TrivAt (gaugeOf fs) h a)
    (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (h3 : ∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) :
    Gon2 (gaugeOf fs) h a b := by
  have hl := len_gaugeOf fs
  exact ⟨Ne.symm hab, hl ▸ ha, hl ▸ hb, hnta, hntb, fun d hd h1 h2 => h3 d (hl ▸ hd) h1 h2⟩

/-- At a 2-gon, the partner is unique and there is no third charged factor. -/
theorem two_gon_at {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a) (hnta : ¬ TrivAt (gaugeOf fs) h a)
    (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hno3 : ∀ (d : Nat), btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b)
      (fs.getD d .G2) (wAt h d) h.half = false) :
    Gon2 (gaugeOf fs) h a b ∧
      btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true := by
  rcases hyper_cases hfs hv hc hh ha hnta with H | ⟨b', _, _, _, H2, hp⟩ |
      ⟨b', hb', d, hd, hba', hda, hbd, hntb', hntd, H3, ht⟩
  · exact absurd (H b hb hab) hntb
  · have hbb : b' = b := Classical.byContradiction fun hne => hntb (H2 b hb hab (Ne.symm hne))
    subst hbb
    exact ⟨Gon2_of_two hfs hv hc hh ha hb hab hnta hntb H2, hp⟩
  · -- the triple contains `b`; reorder so that `b` is second
    by_cases e1 : b' = b
    · subst e1; rw [hno3 d] at ht; exact absurd ht (by decide)
    by_cases e2 : d = b
    · subst e2
      have ht' := multi_charged_triple' hfs hv hc hh ha hd hb' (Ne.symm hda) (Ne.symm hba')
        (Ne.symm hbd) hnta hntd hntb'
      rw [hno3 b'] at ht'; exact absurd ht' (by decide)
    · exact absurd (H3 b hb hab (Ne.symm e1) (Ne.symm e2)) hntb

/-! ## `SU(3) × SU(2)`: `½(8, 2)` -/

/-- **[BT] rare case 1.** -/
theorem su3_su2_rare {h₀ : SHyper} (hh : h₀ ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a) (hA : fs.getD a .G2 = .A 2) (hw : wAt h₀ a = [1, 1])
    (hntb : ¬ TrivAt (gaugeOf fs) h₀ b) :
    h₀.half = true ∧ fs.getD b .G2 = .A 1 ∧ wAt h₀ b = [1] ∧ Gon2 (gaugeOf fs) h₀ a b ∧
      (∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h a) ∧ (∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h b) := by
  have hnta : ¬ TrivAt (gaugeOf fs) h₀ a := by
    unfold TrivAt; rw [hw, fac_gaugeOf fs ha, hA]; decide
  obtain ⟨g, hp⟩ := two_gon_at hfs hv hc hh ha hb hab hnta hntb (fun d => by
    rw [hA, hw]; simp [btTripleOK, roles_A2_adj, isU1, isU2])
  obtain ⟨ra, hra, rb, hrb, hp⟩ := btPairOK_exists hp
  rw [hA, hw, roles_A2_adj] at hra
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hra
  subst hra
  have hrb1 : rb = .uspF 1 := by
    cases rb <;> simp [btHalf, btFull] at hp
    rw [hp]
  subst hrb1
  have Ca := contrib_role hfs hv hc hh g (ra := .su3Adj) (by rw [hA, hw, roles_A2_adj]; simp) hrb
  have Cb := contrib_role hfs hv hc hh g.symm (rb := .su3Adj) hrb
    (by rw [hA, hw, roles_A2_adj]; simp)
  simp only [Role.κ, Role.dimR] at Ca Cb
  have Ra := remainder hfs hv hc hh ha
  have hhalf : h₀.half = true := by
    have hT := target_pos (hfs _ (getD_mem ha))
    cases hx : h₀.half
    · simp only [mulH, hx, Bool.false_eq_true, if_false] at Ca; omega
    · rfl
  have m1 : mulH h₀ = 1 := by simp [mulH, hhalf]
  rw [m1] at Ca Cb
  obtain ⟨hfb, hwb⟩ := uspF1_role (hfs _ (getD_mem hb)) hrb
  refine ⟨hhalf, hfb, hwb, g, saturated hfs hv hc hh ha (by omega),
    saturated hfs hv hc hh hb (by omega)⟩

/-! ## Remainders at `SU(4)` and `SO(9)` -/

/-- The entry of a small contribution at a fixed-rank node. -/
theorem small_entry {h : SHyper} (hh : h ∈ c) {b : Nat} (hb : b < fs.length) {f : Factor}
    {t : Tab} (hf : fs.getD b .G2 = f) (ht : tabOf f = some t)
    (hnt : ¬ TrivAt (gaugeOf fs) h b)
    (h2 : 2 * contribAt (gaugeOf fs) b h ≤ f.data.target) :
    ∃ e ∈ t.ents, e.w = wAt h b ∧ contribAt (gaugeOf fs) b h =
      mulH h * e.ind * dimExcept (gaugeOf fs) h b ∧ f.data.selfDual (wAt h b) = e.sd ∧
      f.data.pseudoreal (wAt h b) = e.pr := by
  have hl := len_gaugeOf fs
  have la := (hv h hh).2.1 b (hl ▸ hb)
  have hnt' := hnt
  unfold TrivAt at hnt'
  rw [fac_gaugeOf fs hb, hf] at la hnt'
  have hle : f.data.ind (wAt h b) ≤ contribAt (gaugeOf fs) b h := by
    unfold contribAt; rw [fac_gaugeOf fs hb, hf]
    have := dimExcept_pos hfs hv hc hh b
    have := mulH_pos h
    calc f.data.ind (wAt h b) = 1 * f.data.ind (wAt h b) * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.le_refl _)) (by omega)
  obtain ⟨e, he, hew, hi, _, hs, hp, _, _, _⟩ := tab_entry ht la hnt' (by omega)
  refine ⟨e, he, hew, ?_, hs, hp⟩
  unfold contribAt; rw [fac_gaugeOf fs hb, hf, hi]

/-- A half-hyper charged only at `b` is pseudoreal at `b`. -/
theorem pr_of_local_half {h : SHyper} (hh : h ∈ c) {b : Nat} (hb : b < fs.length)
    (hloc : ∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h e) (hhalf : h.half = true) :
    (fac (gaugeOf fs) b).pseudoreal (wAt h b) = true := by
  have hl := len_gaugeOf fs
  have hodd := ((hv h hh).2.2.2 hhalf).2
  rw [numPseudo_local (hl ▸ hb) (fun e he heb => hloc e (hl ▸ he) heb)] at hodd
  revert hodd; cases (fac (gaugeOf fs) b).pseudoreal (wAt h b) <;> simp

/-- At `SU(4)`, a contribution `≤ 2·ind □` is a full fundamental charged at `SU(4)` only. -/
theorem su4_rest {h : SHyper} (hh : h ∈ c) {b : Nat} (hb : b < fs.length)
    (hfb : fs.getD b .G2 = .A 3) (hnt : ¬ TrivAt (gaugeOf fs) h b)
    (hle : contribAt (gaugeOf fs) b h ≤ 1440) :
    h.half = false ∧ (wAt h b = [1, 0, 0] ∨ wAt h b = [0, 0, 1]) ∧
      (∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h e) ∧ contribAt (gaugeOf fs) b h = 1440 := by
  obtain ⟨e, he, hew, hcon, hs, hp⟩ := small_entry hfs hv hc hh hb hfb rfl hnt
    (by rw [T_A3]; omega)
  have hD := dimExcept_pos hfs hv hc hh b
  have hl := len_gaugeOf fs
  generalize hDv : dimExcept (gaugeOf fs) h b = D at hcon hD
  have hloc : D = 1 → ∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h e := fun h1 =>
    local_of_dimExcept_one hfs hv hc hh (hDv.trans h1)
  have hmul : ∀ x y : Nat, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  cases hx : h.half
  · simp only [mulH, hx, Bool.false_eq_true, if_false] at hcon
    have h1 : e.ind * D ≤ 720 := by rw [Nat.mul_assoc] at hcon; omega
    have h2 : e.ind ≤ 1440 := Nat.le_trans (hmul _ _ hD) (by omega)
    rcases tabA3_small e he h2 with ⟨ei, _, ew⟩ | ⟨ei, _⟩
    · rw [ei] at h1
      have hD1 : D = 1 := by omega
      refine ⟨rfl, by rw [← hew]; exact ew, hloc hD1, ?_⟩
      rw [hcon, ei, hD1]
    · rw [ei] at h1; omega
  · simp only [mulH, hx, if_true, Nat.one_mul] at hcon
    exfalso
    have h2 : e.ind ≤ 1440 := Nat.le_trans (hmul _ _ hD) (by omega)
    by_cases hD1 : D = 1
    · have := pr_of_local_half hfs hv hc hh hb (hloc hD1) hx
      rw [fac_gaugeOf fs hb, hfb, hp] at this
      rcases tabA3_small e he h2 with ⟨_, _, _⟩ | ⟨_, epr⟩
      · -- `ind = 720`: the fundamental is not pseudoreal
        have hsd := ((hv h hh).2.2.2 hx).1 b (hl ▸ hb)
        rw [fac_gaugeOf fs hb, hfb, hs] at hsd
        rcases tabA3_small e he h2 with ⟨_, esd, _⟩ | ⟨ei, _⟩
        · rw [esd] at hsd; exact absurd hsd (by decide)
        · omega
      · rw [epr] at this; exact absurd this (by decide)
    · have h1' : e.ind * 2 ≤ e.ind * D := Nat.mul_le_mul_left _ (by omega)
      have h1 : e.ind * 2 ≤ 1440 := by omega
      have hsd := ((hv h hh).2.2.2 hx).1 b (hl ▸ hb)
      rw [fac_gaugeOf fs hb, hfb, hs] at hsd
      rcases tabA3_small e he h2 with ⟨_, esd, _⟩ | ⟨ei, _⟩
      · rw [esd] at hsd; exact absurd hsd (by decide)
      · rw [ei] at h1; omega

/-- At `SO(9)`, a contribution `≤ ind(16)` is a full vector charged at `SO(9)` only. -/
theorem so9_rest {h : SHyper} (hh : h ∈ c) {b : Nat} (hb : b < fs.length)
    (hfb : fs.getD b .G2 = .B 4) (hnt : ¬ TrivAt (gaugeOf fs) h b)
    (hle : contribAt (gaugeOf fs) b h ≤ 2090188800) :
    h.half = false ∧ wAt h b = [1, 0, 0, 0] ∧
      (∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h e) ∧
      contribAt (gaugeOf fs) b h = 2090188800 := by
  obtain ⟨e, he, hew, hcon, hs, hp⟩ := small_entry hfs hv hc hh hb hfb rfl hnt
    (by rw [T_B4]; omega)
  have hD := dimExcept_pos hfs hv hc hh b
  have hl := len_gaugeOf fs
  generalize hDv : dimExcept (gaugeOf fs) h b = D at hcon hD
  have hloc : D = 1 → ∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h e := fun h1 =>
    local_of_dimExcept_one hfs hv hc hh (hDv.trans h1)
  have hmul : ∀ x y : Nat, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  cases hx : h.half
  · simp only [mulH, hx, Bool.false_eq_true, if_false] at hcon
    have h1 : e.ind * D ≤ 1045094400 := by rw [Nat.mul_assoc] at hcon; omega
    have h2 : e.ind ≤ 2090188800 := Nat.le_trans (hmul _ _ hD) (by omega)
    rcases tabB4_small e he h2 with ⟨ei, _, ew⟩ | ⟨ei, _⟩
    · rw [ei] at h1
      have hD1 : D = 1 := by omega
      refine ⟨rfl, by rw [← hew]; exact ew, hloc hD1, ?_⟩
      rw [hcon, ei, hD1]
    · rw [ei] at h1; omega
  · simp only [mulH, hx, if_true, Nat.one_mul] at hcon
    exfalso
    have h2 : e.ind ≤ 2090188800 := Nat.le_trans (hmul _ _ hD) (by omega)
    by_cases hD1 : D = 1
    · have := pr_of_local_half hfs hv hc hh hb (hloc hD1) hx
      rw [fac_gaugeOf fs hb, hfb, hp] at this
      rcases tabB4_small e he h2 with ⟨_, epr, _⟩ | ⟨_, epr⟩ <;>
        (rw [epr] at this; exact absurd this (by decide))
    · -- a half-hyper `½(9, R)` with `dim R = 2`: not in [BT] Table 3
      have h1' : e.ind * 2 ≤ e.ind * D := Nat.mul_le_mul_left _ (by omega)
      have h1 : e.ind * 2 ≤ 2090188800 := by omega
      rcases tabB4_small e he h2 with ⟨ei, _, ew⟩ | ⟨ei, _⟩
      · rw [ei] at h1
        have hD2 : D = 2 := by
          have : 1045094400 * D ≤ 2090188800 := by rw [ei] at hcon; omega
          omega
        have hwb : wAt h b = [1, 0, 0, 0] := by rw [← hew]; exact ew
        rcases hyper_cases hfs hv hc hh hb hnt with H | ⟨p, hp, hpb, hntp, H2, hpair⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, ht⟩
        · have H' : ∀ x < (gaugeOf fs).length, x ≠ b → TrivAt (gaugeOf fs) h x :=
            fun x hx hxb => H x (hl ▸ hx) hxb
          have := dimExcept_local (hwf_of hfs) H'
          omega
        · have g := Gon2_of_two hfs hv hc hh hb hp hpb hnt hntp H2
          obtain ⟨ra, hra, rb, hrb, hpp⟩ := btPairOK_exists hpair
          rw [hfb, hwb, roles_B4_vec] at hra
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hra
          subst hra
          obtain ⟨-, hdim, -, -⟩ := gon2_role_facts hfs hv hc hh g.symm hrb
          have hdp := dimExcept_gon2 (hwf_of hfs) g
          rw [hDv, hD2, fac_gaugeOf fs hp] at hdp
          rw [← hdp] at hdim
          rw [hx] at hpp
          cases rb <;> simp [btHalf, btFull, Role.dimR] at hpp hdim <;> omega
        · rw [hfb, hwb] at ht
          simp [btTripleOK, roles_B4_vec, isU1, isU2] at ht
      · rw [ei] at h1; omega

/-- The rest at a node after a hyper using all but `R` of its budget: one more hyper, charged
at that node only, of the kind given by `P`. -/
theorem one_more {h₀ : SHyper} (hh : h₀ ∈ c) {b : Nat} (hb : b < fs.length) {R : Nat}
    (hR : lsum ((c.erase h₀).map (contribAt (gaugeOf fs) b)) = R) (hRpos : 0 < R)
    {P : SHyper → Prop}
    (hP : ∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h b → contribAt (gaugeOf fs) b h ≤ R →
      P h ∧ contribAt (gaugeOf fs) b h = R) :
    ∃ h₁ ∈ c.erase h₀, P h₁ ∧ ∀ h ∈ (c.erase h₀).erase h₁, TrivAt (gaugeOf fs) h b := by
  have hsub : ∀ h ∈ c.erase h₀, h ∈ c := fun h hm => List.mem_of_mem_erase hm
  obtain ⟨h₁, hm₁, hpos⟩ := lsum_pos_exists (f := contribAt (gaugeOf fs) b) (l := c.erase h₀)
    (by omega)
  have hnt : ¬ TrivAt (gaugeOf fs) h₁ b := fun ht => by
    rw [contribAt_trivial _ _ _ ht] at hpos; omega
  have hle := lsum_le_of_mem' (List.mem_map_of_mem (f := contribAt (gaugeOf fs) b) hm₁)
  rw [hR] at hle
  obtain ⟨hp, heq⟩ := hP h₁ (hsub h₁ hm₁) hnt hle
  refine ⟨h₁, hm₁, hp, trivial_of_sum_zero hfs hv hc
    (fun h hm => hsub h (List.mem_of_mem_erase hm)) hb ?_⟩
  have := lsum_erase hm₁ (contribAt (gaugeOf fs) b)
  omega

omit hfs hv hc in
theorem uspF3_role {f : Factor} {w : List Nat} (h : Role.uspF 3 ∈ roles f w) :
    f = .C 3 ∧ w = [1, 0, 0] := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    repeat' split at h
    all_goals simp_all
  | B n =>
    simp only [roles, List.mem_append] at h
    repeat' split at h
    all_goals simp_all
  | C n =>
    simp only [roles, List.mem_append] at h
    by_cases h1 : w = ω n 0
    · simp only [h1, if_true, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with e | e
      · injection e with e; subst e; exact ⟨rfl, by rw [h1]; decide⟩
      · split at e <;> simp_all
    · repeat' split at h
      all_goals simp_all
  | D n =>
    simp only [roles, List.mem_append] at h
    repeat' split at h
    all_goals simp_all
  | _ => simp [roles] at h

/-! ## `G₂ × SU(4)`: `(7, 4)` -/

/-- **[BT] rare case 3.** A hyper of `G₂ × SU(4)` is the full `(7, 4)` (or `(7, 4̄)`); it
saturates `G₂`, and `SU(4)` carries exactly one other hyper: a full fundamental, charged at
`SU(4)` only. -/
theorem g2_su4_rare {h₀ : SHyper} (hh : h₀ ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a) (hG : fs.getD a .G2 = .G2) (hA : fs.getD b .G2 = .A 3)
    (hnta : ¬ TrivAt (gaugeOf fs) h₀ a) (hntb : ¬ TrivAt (gaugeOf fs) h₀ b) :
    h₀.half = false ∧ wAt h₀ a = [1, 0] ∧ (wAt h₀ b = [1, 0, 0] ∨ wAt h₀ b = [0, 0, 1]) ∧
      Gon2 (gaugeOf fs) h₀ a b ∧ (∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h a) ∧
      ∃ h₁ ∈ c.erase h₀, (h₁.half = false ∧ (wAt h₁ b = [1, 0, 0] ∨ wAt h₁ b = [0, 0, 1]) ∧
        ∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h₁ e) ∧
        ∀ h ∈ (c.erase h₀).erase h₁, TrivAt (gaugeOf fs) h b := by
  obtain ⟨hw, H2, rb, hrb, hcase⟩ := g2_partner hfs hv hc hh ha hb hab hG hnta hntb
  have g := Gon2_of_two hfs hv hc hh ha hb hab hnta hntb H2
  rw [hA] at hrb
  rcases roles_A3_mem hrb with ⟨rfl, hwb⟩ | ⟨rfl, _⟩
  · have hfull : h₀.half = false := by
      rcases hcase with ⟨m, e, _⟩ | ⟨_, hf⟩
      · cases e
      · exact hf
    have m2 : mulH h₀ = 2 := by simp [mulH, hfull]
    have hra : Role.g2F ∈ roles (fs.getD a .G2) (wAt h₀ a) := by rw [hG, hw]; decide
    have hrb' : Role.suF 4 ∈ roles (fs.getD b .G2) (wAt h₀ b) := by rw [hA]; exact hrb
    have Ca := contrib_role hfs hv hc hh g hra hrb'
    have Cb := contrib_role hfs hv hc hh g.symm hrb' hra
    simp only [Role.κ, Role.dimR, m2] at Ca Cb
    have Rb := remainder hfs hv hc hh hb
    rw [hA, T_A3] at Rb Cb
    refine ⟨hfull, hw, hwb, g, saturated hfs hv hc hh ha (by omega), ?_⟩
    have hrest := one_more hfs hv hc hh hb (R := 1440) (by omega) (by omega)
      (P := fun h₁ => h₁.half = false ∧ (wAt h₁ b = [1, 0, 0] ∨ wAt h₁ b = [0, 0, 1]) ∧
        ∀ e < fs.length, e ≠ b → TrivAt (gaugeOf fs) h₁ e)
      (fun h hm hnt hle => by
        obtain ⟨k1, k2, k3, k4⟩ := su4_rest hfs hv hc hm hb hA hnt hle
        exact ⟨⟨k1, k2, k3⟩, k4⟩)
    exact hrest
  · rcases hcase with ⟨m, e, _⟩ | ⟨e, _⟩ <;> cases e

/-! ## `SO(9) × USp(6)`: `½(16, 6)` -/

/-- **[BT] rare case 2.** A hyper `(16, R)` of `SO(9) × X` is `½(16, 6)` of `SO(9) × USp(6)`;
it saturates `USp(6)`, and `SO(9)` carries exactly one other hyper: a full vector, charged at
`SO(9)` only. -/
theorem so9_usp6_rare {h₀ : SHyper} (hh : h₀ ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a) (hB : fs.getD a .G2 = .B 4)
    (hw : wAt h₀ a = [0, 0, 0, 1]) (hntb : ¬ TrivAt (gaugeOf fs) h₀ b) :
    h₀.half = true ∧ fs.getD b .G2 = .C 3 ∧ wAt h₀ b = [1, 0, 0] ∧ Gon2 (gaugeOf fs) h₀ a b ∧
      (∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h b) ∧
      ∃ h₁ ∈ c.erase h₀, (h₁.half = false ∧ wAt h₁ a = [1, 0, 0, 0] ∧
        ∀ e < fs.length, e ≠ a → TrivAt (gaugeOf fs) h₁ e) ∧
        ∀ h ∈ (c.erase h₀).erase h₁, TrivAt (gaugeOf fs) h a := by
  have hnta : ¬ TrivAt (gaugeOf fs) h₀ a := by
    unfold TrivAt; rw [hw, fac_gaugeOf fs ha, hB]; decide
  obtain ⟨g, hp⟩ := two_gon_at hfs hv hc hh ha hb hab hnta hntb (fun d => by
    rw [hB, hw]; simp [btTripleOK, roles_B4_spin, isU1, isU2])
  obtain ⟨ra, hra, rb, hrb, hp⟩ := btPairOK_exists hp
  rw [hB, hw, roles_B4_spin] at hra
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hra
  subst hra
  have hrb3 : rb = .uspF 3 := by
    cases rb <;> simp [btHalf, btFull] at hp
    rw [hp]
  subst hrb3
  obtain ⟨hfb, hwb⟩ := uspF3_role hrb
  have hra : Role.so9S ∈ roles (fs.getD a .G2) (wAt h₀ a) := by rw [hB, hw, roles_B4_spin]; simp
  have Ca := contrib_role hfs hv hc hh g hra hrb
  have Cb := contrib_role hfs hv hc hh g.symm hrb hra
  simp only [Role.κ, Role.dimR] at Ca Cb
  have Ra := remainder hfs hv hc hh ha
  have Rb := remainder hfs hv hc hh hb
  rw [hB, T_B4] at Ra Ca
  rw [hfb, T_C3] at Rb Cb
  have hhalf : h₀.half = true := by
    cases hx : h₀.half
    · simp only [mulH, hx, Bool.false_eq_true, if_false] at Cb; omega
    · rfl
  have m1 : mulH h₀ = 1 := by simp [mulH, hhalf]
  rw [m1] at Ca Cb
  refine ⟨hhalf, hfb, hwb, g, saturated hfs hv hc hh hb (by rw [hfb, T_C3]; omega), ?_⟩
  exact one_more hfs hv hc hh ha (R := 2090188800) (by omega) (by omega)
    (P := fun h₁ => h₁.half = false ∧ wAt h₁ a = [1, 0, 0, 0] ∧
      ∀ e < fs.length, e ≠ a → TrivAt (gaugeOf fs) h₁ e)
    (fun h hm hnt hle => by
      obtain ⟨k1, k2, k3, k4⟩ := so9_rest hfs hv hc hm ha hB hnt hle
      exact ⟨⟨k1, k2, k3⟩, k4⟩)

end Model

end Semisimple
end N2

namespace N2
namespace Semisimple

/-! ## The three rare theories are conformal -/

/-- `G₂ × SU(4)` with `(7, 4) ⊕ 4`. -/
theorem g2_su4_conformal :
    Conformal (gaugeOf [.G2, .A 3]) [⟨[[1, 0], [1, 0, 0]], false⟩, ⟨[[0, 0], [1, 0, 0]], false⟩] ∧
    ∀ h ∈ [(⟨[[1, 0], [1, 0, 0]], false⟩ : SHyper), ⟨[[0, 0], [1, 0, 0]], false⟩],
      Valid (gaugeOf [.G2, .A 3]) h := by
  unfold Conformal Valid Pseudoreal; decide

/-- `SO(9) × USp(6)` with `½(16, 6) ⊕ 9`. -/
theorem so9_usp6_conformal :
    Conformal (gaugeOf [.B 4, .C 3])
      [⟨[[0, 0, 0, 1], [1, 0, 0]], true⟩, ⟨[[1, 0, 0, 0], [0, 0, 0]], false⟩] ∧
    ∀ h ∈ [(⟨[[0, 0, 0, 1], [1, 0, 0]], true⟩ : SHyper), ⟨[[1, 0, 0, 0], [0, 0, 0]], false⟩],
      Valid (gaugeOf [.B 4, .C 3]) h := by
  unfold Conformal Valid Pseudoreal; decide

end Semisimple
end N2
