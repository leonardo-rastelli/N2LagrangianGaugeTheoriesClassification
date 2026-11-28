import N2Classification.Higgsless.Arms.DLarge
import N2Classification.Higgsless.Arms.SegRun
import N2Classification.Higgsless.Arms.DSk

/-!
# Below the regular cap of (v) on a `D` shape (`armD_`)

For a member with the cap `DCap j` (`Arms/DLarge.lean`): the vertex after the cap is `SO(22)`
(`j` even) or `USp(20)` (`j` odd), and the rest of the arm is a run of the path automaton from
the state `capSt0` resp. `capSt1` (`D̃` flag set: the centre with its two leaves is a left end,
the cap is a single-role stretch).

* `armD_cap_run`: a Higgs witness (a `D̃` detected by the automaton, `ArmSeg.run_dt`), or the
  run is one of the accepting walks `armTWalks 12 [] capSt_`;
* `CapTgt T j tlN tlE`: a target skeleton `T` in pattern order consisting of the cap and an
  explicit tail (nodes `tlN`, edges `tlE` shifted by `j`);
* `capChk w tlN tlE`: the tail of a target agrees with the walk `w` (decidable);
* `armD_cap_skmap`: then the member is isomorphic (`SkMap`) to `T`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The state after the cap, `j` even: `SO(22)` after the `USp(22)`. -/
def capSt0 : ArmSt := ⟨.fac (.D 11), 36, some .V, false, true⟩
/-- The state after the cap, `j` odd: `USp(20)` after the `SO(24)`. -/
def capSt1 : ArmSt := ⟨.fac (.C 10), 20, some .F, false, true⟩

/-- Some walk of length `F` from `st`. -/
def armTReach : Nat → ArmSt → Bool
  | 0, _ => true
  | f + 1, st => (arm_trans 21 st).any fun tr => match tr.2.2.2 with
      | none => false
      | some t => armTReach f t

theorem capReach_ok : armTReach 12 capSt0 = false ∧ armTReach 12 capSt1 = false := by
  constructor <;> decide +kernel

theorem armD_kindSp {K : Kind} (hK : AffValid K) (hs : aff_sp K = true) (h4 : 4 ≤ aff_lab K) :
    K = .fac (.C (aff_lab K / 2)) := by
  rcases hK with rfl | rfl | rfl | rfl | ⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl⟩ <;>
    simp [aff_sp, aff_lab] at hs h4 ⊢

theorem armD_kindSo {K : Kind} (hK : AffValid K) (hs : aff_sp K = false) (h7 : 7 ≤ aff_lab K) :
    K = faSoK (aff_lab K + 2) := by
  rcases hK with rfl | rfl | rfl | rfl | ⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl⟩ <;>
    simp [aff_sp, aff_lab] at hs h7 ⊢
  · unfold faSoK
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    congr 2; omega
  · unfold faSoK
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    congr 2; omega

theorem faSoK_ne_so4 {N : Nat} (h : 7 ≤ N) : faSoK N ≠ .so4 := by
  unfold faSoK
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split <;> simp

/-- A role of label-scale value `20`. -/
theorem armD_z20 {K : Kind} {r : Rep} {σ : Role} (h : roleOf K r = some σ) (hz : arm_z σ = 20) :
    (K = .fac (.C 10) ∧ r = .F ∧ roleSO σ = false) ∨
    (K = .fac (.D 11) ∧ r = .V ∧ roleSO σ = true) := by
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · revert hz; decide
  · revert hz; decide
  · exfalso
    by_cases h2 : n = 1
    · subst h2; revert hz; decide
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      simp [arm_z, roleSO, roleDim, this] at hz
  · revert hz; decide
  · have : n = 10 := by simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD] at hz; omega
    subst this; exact Or.inl ⟨rfl, rfl, rfl⟩
  · revert hz; decide
  · exfalso; simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD] at hz; omega
  · have : n = 11 := by simp [arm_z, roleSO, roleDim, ade_SD, cov_roleSD] at hz; omega
    subst this; exact Or.inr ⟨rfl, rfl, rfl⟩
  · revert hz; decide

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)
  {o : Nat} {st0 : ArmSt} (ho : 0 < o)
  (h0K : st0.K = C.K (T.av o))
  (h0R : st0.R = budget (C.K (T.av o)) - C.Cn (T.ae (o - 1)) (T.av o))
  (h0rl : st0.rl = some (C.Rp (T.ae (o - 1)) (T.av o)))
  (h0p : st0.pso4 = aff_isSo4 (C.K (T.av (o - 1))))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hf : ffB s = true) (hR : Realizes s fs c)

include ho h0K h0R h0rl h0p D hfs hff hb hf hR in
/-- A run of length `≥ F` reaches depth `F`. -/
theorem run_reach (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21)
    (hno : ∀ t, o + t < n → T.nxt o st0 t ≠ none) :
    ∀ F t, o + t + F ≤ n → armTReach F (T.run o st0 t) = true := by
  intro F
  induction F with
  | zero => intro t _; rfl
  | succ F ih =>
    intro t ht
    have hmem := T.run_trans ho h0K h0R h0rl h0p D hfs hff hb hf hR hlab (t := t) (by omega)
    obtain ⟨u, hu⟩ : ∃ u, T.nxt o st0 t = some u := by
      cases h : T.nxt o st0 t
      · exact absurd h (hno t (by omega))
      · exact ⟨_, rfl⟩
    have hrun := T.run_of_nxt hu
    simp only [armTReach, List.any_eq_true]
    refine ⟨_, hmem, ?_⟩
    simp only [hu]
    rw [← hrun]
    exact ih (t + 1) (by omega)

include ho h0K h0R h0rl h0p in
/-- **The data of a run from its letters.** -/
theorem run_data {m : Nat} (hm : o + m = n) {w : List ArmL × ArmSt}
    (hw1 : w.1 = (List.range m).map (T.letter o st0)) (hw2 : w.2 = T.run o st0 m)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n))) :
    w.1.length = m ∧
    (∀ q, q < m → C.K (T.av (o + q)) = (w.1.getD q armLd).1.K ∧
      C.gres (T.av (o + q)) = (w.1.getD q armLd).1.R -
        ell (w.1.getD q armLd).1.K (w.1.getD q armLd).2.1 *
          dim (w.1.getD q armLd).2.2.1 (w.1.getD q armLd).2.2.2 ∧
      C.Rp (T.ae (o + q)) (T.av (o + q)) = (w.1.getD q armLd).2.1 ∧
      C.K (T.av (o + q + 1)) = (w.1.getD q armLd).2.2.1 ∧
      C.Rp (T.ae (o + q)) (T.av (o + q + 1)) = (w.1.getD q armLd).2.2.2) ∧
    C.K (T.av n) = w.2.K ∧ C.gres (T.av n) = w.2.R := by
  refine ⟨by rw [hw1]; simp, fun q hq => ?_, ?_, ?_⟩
  · have hl : w.1.getD q armLd = T.letter o st0 q := by
      rw [hw1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq]; rfl
    rw [hl]
    have hK := T.run_K h0K (st0 := st0) q
    obtain ⟨hres, -⟩ := T.run_res ho h0K h0R h0rl h0p (t := q) (by omega)
    refine ⟨hK.symm, ?_, rfl, rfl, rfl⟩
    show _ = (T.run o st0 q).R - ell (T.run o st0 q).K _ * dim _ _
    rw [hK]; exact hres.symm
  · have h := T.run_K h0K (st0 := st0) m
    rw [hm] at h; rw [hw2]; exact h.symm
  · have h := (T.run_state ho h0K h0R h0rl h0p m (by omega)).1
    rw [hm] at h; rw [hw2, h]; omega

end ArmSeg

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))

/-- **The tail of a member below the cap**, read off a walk `w`: the pattern vertices
`j + 3, …, r + 2` and the pattern edges `j + 3, …, r + 1`. -/
def DTailData (j : Nat) (w : List ArmL × ArmSt) : Prop :=
  j + 1 + w.1.length = r ∧
  (∀ q, q < w.1.length → C.K (j + 3 + q) = (w.1.getD q armLd).1.K ∧
    C.gres (j + 3 + q) = (w.1.getD q armLd).1.R -
      ell (w.1.getD q armLd).1.K (w.1.getD q armLd).2.1 *
        dim (w.1.getD q armLd).2.2.1 (w.1.getD q armLd).2.2.2 ∧
    C.Rp (j + 3 + q) (j + 3 + q) = (w.1.getD q armLd).2.1 ∧
    C.K (j + 4 + q) = (w.1.getD q armLd).2.2.1 ∧
    C.Rp (j + 3 + q) (j + 4 + q) = (w.1.getD q armLd).2.2.2) ∧
  C.K (r + 2) = w.2.K ∧ C.gres (r + 2) = w.2.R

/-- **The kinds of the cap** and of the vertex after it. -/
theorem armD_cap_start {j : Nat} (hcap : C.DCap j) :
    (∀ i, i ≤ j → C.K (dV i) =
      (if i % 2 = 0 then .fac (.C (j + 11 - i)) else faSoK (2 * j + 24 - 2 * i))) ∧
    (∀ l, l = 1 ∨ l = 2 → C.K l = faSoK (j + 13)) ∧
    ((j % 2 = 0 ∧ C.K (dV (j + 1)) = .fac (.D 11) ∧ C.Rp (j + 2) (dV (j + 1)) = .V) ∨
     (j % 2 = 1 ∧ C.K (dV (j + 1)) = .fac (.C 10) ∧ C.Rp (j + 2) (dV (j + 1)) = .F)) := by
  obtain ⟨hjr, hK0, hr0, hleaf, hchain, htl, σ, hσ, hz, hpar⟩ := hcap
  refine ⟨fun i hi => ?_, fun l hl => ?_, ?_⟩
  · obtain ⟨hlab, hsp, hval, -, -⟩ := hchain i hi
    by_cases h2 : i % 2 = 0
    · rw [if_pos h2, armD_kindSp hval (hsp.mpr h2) (by omega)]
      congr 2; omega
    · have hs : aff_sp (C.K (dV i)) = false := by
        cases h : aff_sp (C.K (dV i))
        · rfl
        · exact absurd (hsp.mp h) h2
      rw [if_neg h2, armD_kindSo hval hs (by omega)]
      congr 1; omega
  · obtain ⟨-, -, -, hs, hlab, hval⟩ := hleaf l hl
    rw [armD_kindSo hval hs (by omega), hlab]
  · have hσ' : roleOf (C.K (dV (j + 1))) (C.Rp (j + 2) (dV (j + 1))) = some σ := hσ
    rcases armD_z20 hσ' hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right
      refine ⟨?_, h1, h2⟩
      have : ¬ (j % 2 = 0) := fun h => by have := hpar.mpr h; rw [h3] at this; cases this
      omega
    · left; exact ⟨hpar.mp h3, h1, h2⟩

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hR : Realizes s fs c)
  (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
include D hfs hff hb hR hsurj

/-- **Below the cap**: a Higgs witness, or the rest of the arm is an accepting walk of the path
automaton from `capSt0` (`j` even) or `capSt1` (`j` odd). -/
theorem armD_cap_run (hr : 1 ≤ r) (hf : ffB s = true) (hD : D.ResEq)
    {j : Nat} (hcap : C.DCap j) :
    HasHiggsWitness fs c ∨ ∃ st0 w, ((j % 2 = 0 ∧ st0 = capSt0) ∨ (j % 2 = 1 ∧ st0 = capSt1)) ∧
      w ∈ armTWalks 12 [] st0 ∧ C.DTailData j w := by
  obtain ⟨hkc, hkl, hjn⟩ := C.armD_cap_start hcap
  obtain ⟨hjr, hK0, hr0, hleaf, hchain, htl, σ, hσ, hz, hpar⟩ := hcap
  have hN : C.gres ((C.armD_seg hb hsurj hr).av r) +
      C.Cn ((C.armD_seg hb hsurj hr).ae (r - 1)) ((C.armD_seg hb hsurj hr).av r) =
      budget (C.K ((C.armD_seg hb hsurj hr).av r)) := by
    show C.gres (dV r) + C.Cn (r - 1 + 2) (dV r) = budget (C.K (dV r))
    rw [show r - 1 + 2 = r + 1 by omega]; exact C.armD_nodeN hb hsurj hr
  have hav0 : ∀ i, (C.armD_seg hb hsurj hr).av i = dV i := fun i => rfl
  have hae0 : ∀ i, (C.armD_seg hb hsurj hr).ae i = i + 2 := fun i => rfl
  generalize C.armD_seg hb hsurj hr = T at hN hav0 hae0
  have hav : ∀ i, T.av i = dV i := hav0
  have hae : ∀ i, T.ae i = i + 2 := hae0
  have hlen : ∀ e, e < r + 2 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; exact he
  have hae1 : T.ae (j + 1 - 1) = j + 2 := by rw [hae]; omega
  have hav1 : T.av (j + 1 - 1) = dV j := by rw [hav, show j + 1 - 1 = j by omega]
  have hCn : C.Cn (j + 2) (dV (j + 1)) = ell (C.K (dV (j + 1))) (C.Rp (j + 2) (dV (j + 1))) *
      dim (C.K (dV j)) (C.Rp (j + 2) (dV j)) :=
    C.aff_cn (hlen _ (by omega)) (C.gen_ends_symm (C.armD_ends hr hjr))
  have hKj := hkc j (Nat.le_refl _)
  have hRj := (hchain j (Nat.le_refl _)).2.2.2.1
  rw [show j + 11 - j = 11 by omega, show 2 * j + 24 - 2 * j = 24 by omega] at hKj
  suffices main : ∀ st0 : ArmSt, ((j % 2 = 0 ∧ st0 = capSt0) ∨ (j % 2 = 1 ∧ st0 = capSt1)) →
      st0.K = C.K (T.av (j + 1)) →
      st0.R = budget (C.K (T.av (j + 1))) - C.Cn (T.ae (j + 1 - 1)) (T.av (j + 1)) →
      st0.rl = some (C.Rp (T.ae (j + 1 - 1)) (T.av (j + 1))) →
      st0.pso4 = aff_isSo4 (C.K (T.av (j + 1 - 1))) →
      HasHiggsWitness fs c ∨ ∃ st0 w, ((j % 2 = 0 ∧ st0 = capSt0) ∨ (j % 2 = 1 ∧ st0 = capSt1)) ∧
        w ∈ armTWalks 12 [] st0 ∧ C.DTailData j w by
    rcases hjn with ⟨hj0, hKn, hRn⟩ | ⟨hj1, hKn, hRn⟩
    · rw [if_pos hj0] at hKj hRj
      refine main capSt0 (Or.inl ⟨hj0, rfl⟩) ?_ ?_ ?_ ?_
      · rw [hav, hKn]; rfl
      · rw [hav, hae1, hCn, hKn, hRn, hKj, hRj]; rfl
      · rw [hav, hae1, hRn]; rfl
      · rw [hav1, hKj]; rfl
    · rw [if_neg (by omega)] at hKj hRj
      refine main capSt1 (Or.inr ⟨hj1, rfl⟩) ?_ ?_ ?_ ?_
      · rw [hav, hKn]; rfl
      · rw [hav, hae1, hCn, hKn, hRn, hKj, hRj]; rfl
      · rw [hav, hae1, hRn]; rfl
      · rw [hav1, hKj]; rfl
  intro st0 hpst h0K h0R h0rl h0p
  have hro : roleOf (.fac (.C (j + 11))) .F = some (.uspF (j + 11)) := by simp [roleOf]
  have e1 : C.Rp 0 0 = .F := (hleaf 1 (Or.inl rfl)).2.2.1
  have e2 : C.Rp 1 0 = .F := (hleaf 2 (Or.inr rfl)).2.2.1
  have e3 : C.Rp 2 0 = .F := (hchain 0 (Nat.zero_le _)).2.2.2.1
  have hI0 : st0.fl = true → T.Inv (j + 1) := fun _ => by
    refine ⟨0, by omega, ⟨1, 0, 2, 1, false, (fun h => by cases h), ⟨hlen 0 (by omega), ?_, ?_, ?_⟩,
      (fun _ => ⟨hlen 1 (by omega), ?_, ?_, ?_, by decide⟩), (fun h => by cases h), ?_,
      (fun _ => ?_), ?_⟩, ?_, ?_, ?_⟩
    · rw [hav]; exact C.gen_ends_symm (C.armD_ends0 hr (e := 0) (by omega))
    · rw [hkl 1 (Or.inl rfl)]; exact faSoK_ne_so4 (by omega)
    · rw [hav, hae]; show roleOf (C.K 0) (C.Rp 0 0) = roleOf (C.K 0) (C.Rp 2 0); rw [e1, e3]
    · rw [hav]; exact C.gen_ends_symm (C.armD_ends0 hr (e := 1) (by omega))
    · rw [hkl 2 (Or.inr rfl)]; exact faSoK_ne_so4 (by omega)
    · rw [hav, hae]; show roleOf (C.K 0) (C.Rp 1 0) = roleOf (C.K 0) (C.Rp 2 0); rw [e2, e3]
    · intro i _ _; rw [hav]; unfold dV; split <;> omega
    · intro i _ _; rw [hav]; unfold dV; split <;> omega
    · intro ρ hρ
      rw [hav, hae] at hρ
      have hρ' : roleOf (C.K 0) (C.Rp 2 0) = some ρ := hρ
      rw [hK0, e3, hro] at hρ'
      injection hρ' with hρ'; subst hρ'
      simp [roleSO, ade_SD, cov_roleSD]
    · intro b hb0 hbj
      rw [hav, hae, hae, show b - 1 + 2 = b + 1 by omega]
      unfold TreeCtx.grl
      rw [(hchain b (by omega)).2.2.2.1, ((hchain b (by omega)).2.2.2.2 hb0).2]
    · intro b _ hbj
      by_cases hb' : b ≤ j
      · rw [hav]; intro h4
        have := (hchain b hb').1
        rw [h4] at this; simp [aff_lab] at this; omega
      · rw [show b = j + 1 by omega, ← h0K]
        rcases hpst with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [capSt0, capSt1]
    · intro b _ hbj
      rw [hav]; intro h4
      have := (hchain b (by omega)).1
      rw [h4] at this; simp [aff_lab] at this; omega
  have hlab : ∀ a, j + 1 < a → a ≤ r → aff_lab (C.K (T.av a)) ≤ 21 := fun a h1 h2 => by
    rw [hav]; exact htl a (by omega) h2
  by_cases hdt : ∃ t, j + 1 + t < r ∧ T.nxt (j + 1) st0 t = none
  · left
    obtain ⟨t0, ht0, h0⟩ := hdt
    obtain ⟨t, -, ⟨ht, hdt'⟩, hmin⟩ :=
      armD_first (P := fun t => j + 1 + t < r ∧ T.nxt (j + 1) st0 t = none) t0 ⟨ht0, h0⟩
    exact T.run_dt (by omega) h0K h0R h0rl h0p D hfs hff hI0 hD ht
      (fun u hu hn' => hmin u hu ⟨by omega, hn'⟩) hdt'
  right
  have hno : ∀ t, j + 1 + t < r → T.nxt (j + 1) st0 t ≠ none := fun t ht h => hdt ⟨t, ht, h⟩
  have hlt : r - (j + 1) < 12 := by
    apply Nat.lt_of_not_le
    intro h12
    have := T.run_reach (by omega) h0K h0R h0rl h0p D hfs hff hb hf hR hlab hno 12 0 (by omega)
    have h0' : T.run (j + 1) st0 0 = st0 := rfl
    rw [h0'] at this
    rcases hpst with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [capReach_ok.1] at this; cases this
    · rw [capReach_ok.2] at this; cases this
  have hw := T.run_walk (by omega) h0K h0R h0rl h0p D hfs hff hb hf hR hlab hN hno
    (r - (j + 1)) 0 (by omega) 12 [] hlt
  simp only [List.nil_append, Nat.zero_add] at hw
  have h0' : T.run (j + 1) st0 0 = st0 := rfl
  rw [h0'] at hw
  refine ⟨st0, _, hpst, hw, ?_⟩
  obtain ⟨d1, d2, d3, d4⟩ := T.run_data (by omega) h0K h0R h0rl h0p (m := r - (j + 1)) (by omega)
    (w := ((List.range (r - (j + 1))).map (fun u => T.letter (j + 1) st0 u),
      T.run (j + 1) st0 (r - (j + 1)))) rfl rfl hN
  refine ⟨by rw [d1]; omega, fun q hq => ?_, ?_, ?_⟩
  · have := d2 q (by rw [d1] at hq; exact hq)
    rw [hav, hav, hae, dV_pos (by omega), dV_pos (by omega),
      show j + 1 + q + 2 = j + 3 + q by omega, show j + 1 + q + 1 + 2 = j + 4 + q by omega] at this
    exact this
  · rw [hav, dV_pos (by omega)] at d3; exact d3
  · rw [hav, dV_pos (by omega)] at d4; exact d4

end TreeCtx

end N2.HU
