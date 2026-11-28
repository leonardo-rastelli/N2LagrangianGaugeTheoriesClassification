import N2Classification.Semisimple.MultiCheck

/-!
# Multi-charged matter at arbitrary rank: profiles of the factors and [BT] Table 3

Every admissible factor is either of fixed rank (`tabOf f = some t`) or a classical factor of
large rank with `LargeOK f L` (`fprof`). Hence `wf_factor'`, `fd_factor` (`WF`, `fundDimsB`
for every admissible factor) and `entry_facts` (the inequalities `0 < T ≤ 4·dim·ind`, `dim ≥ 2`,
`dim ≤ 13 ⇒` fixed rank, `dim = 2 ⇒` pseudoreal, for every `R` with `2·ind R ≤ T`).

`pair_core` is the two-factor statement in terms of the basic inequality at both ends:
* both factors of fixed rank: the kernel check `pairs_ok`;
* a large factor in a big representation (`T < 5·ind`): the partner has `(1|2)·dim < 5`, which
  no large factor and (`tabFacts_ok`) no fixed-rank entry allows against `dim ≥ 14`;
* a large defining representation against a large factor: `role_LL` (the rank conditions of
  Table 3 are exactly the two inequalities);
* a large defining representation against a fixed-rank factor: the partner bounds `dim ≤ 52`
  (`T < 53·ind` on the fixed tables), and `fundChecks_ok` checks the finitely many cases.

`multi_charged_pair'` is the statement of `Targets/Semisimple.lean`.
-/

namespace N2
namespace Semisimple

/-! ## Profiles -/

/-- An admissible factor: fixed rank, or large classical. -/
def FProf (f : Factor) : Prop := (∃ t, tabOf f = some t) ∨ ∃ L, LargeOK f L

theorem tab_A_small : ∀ n < 13, 1 ≤ n → (tabOf (.A n)).isSome = true := by decide +kernel
theorem tab_B_small : ∀ n < 11, 2 ≤ n → (tabOf (.B n)).isSome = true := by decide +kernel
theorem tab_C_small : ∀ n < 11, 2 ≤ n → (tabOf (.C n)).isSome = true := by decide +kernel
theorem tab_D_small : ∀ n < 11, 4 ≤ n → (tabOf (.D n)).isSome = true := by decide +kernel
theorem tab_exc : ∀ f ∈ [Factor.G2, .F4, .E6, .E7, .E8], (tabOf f).isSome = true := by
  decide +kernel

theorem fprof (f : Factor) (hf : f.Adm) : FProf f := by
  have toEx : ∀ {g : Factor}, (tabOf g).isSome = true → ∃ t, tabOf g = some t :=
    fun h => Option.isSome_iff_exists.mp h
  cases f with
  | A n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 13
    · exact .inl (toEx (tab_A_small n hn hf))
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      exact .inr ⟨_, largeOK_A j (by omega)⟩
  | B n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · exact .inl (toEx (tab_B_small n hn hf))
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
      exact .inr ⟨_, largeOK_B j (by omega)⟩
  | C n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · exact .inl (toEx (tab_C_small n hn hf))
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      exact .inr ⟨_, largeOK_C k (by omega)⟩
  | D n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n < 11
    · exact .inl (toEx (tab_D_small n hn hf))
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
      exact .inr ⟨_, largeOK_D j (by omega)⟩
  | G2 => exact .inl (toEx (tab_exc _ (by simp)))
  | F4 => exact .inl (toEx (tab_exc _ (by simp)))
  | E6 => exact .inl (toEx (tab_exc _ (by simp)))
  | E7 => exact .inl (toEx (tab_exc _ (by simp)))
  | E8 => exact .inl (toEx (tab_exc _ (by simp)))

theorem FProf.wf {f : Factor} (P : FProf f) : WF f.data := by
  rcases P with ⟨t, ht⟩ | ⟨L, hL⟩
  · exact (tabOf_ok ht).wf
  · exact hL.wf

theorem FProf.fd {f : Factor} (P : FProf f) : fundDimsB f.data = true := by
  rcases P with ⟨t, ht⟩ | ⟨L, hL⟩
  · exact (tabOf_ok ht).fd
  · exact hL.fd

/-- **`wf_factor`**: every admissible factor is well formed. -/
theorem wf_factor' (f : Factor) (hf : f.Adm) : WF f.data := (fprof f hf).wf

theorem fd_factor (f : Factor) (hf : f.Adm) : fundDimsB f.data = true := (fprof f hf).fd

/-! ## The table facts in `Prop` form -/

theorem tabFacts' : ∀ p ∈ fixedTabs, 0 < p.2.T ∧ ∀ e ∈ p.2.ents, entryFacts p.2.T e = true := by
  have h := tabFacts_ok
  unfold tabFacts at h
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact this

theorem entryFacts_spec {T : Nat} {e : Entry} (h : entryFacts T e = true) :
    T ≤ 4 * e.dim * e.ind ∧ T < 53 * e.ind ∧ (e.dim = 2 → e.pr = true) ∧
      ∀ hf : Bool, mulB hf * e.dim ≤ 4 → (hf = true → e.sd = true) → T < 14 * mulB hf * e.ind := by
  unfold entryFacts at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  refine ⟨h1, h2, fun hd => ?_, fun hf hm hs => ?_⟩
  · rw [hd] at h3; simpa using h3
  · cases hf
    · simp only [hm, decide_true, Bool.not_true, Bool.false_and, Bool.false_or,
        decide_eq_true_eq] at h4
      exact h4
    · rw [hs rfl] at h5
      simp only [hm, decide_true, Bool.not_true, Bool.true_and, Bool.false_or,
        decide_eq_true_eq] at h5
      exact h5

/-- The entry of a fixed-rank table realising `w`. -/
theorem tab_entry {f : Factor} {t : Tab} (ht : tabOf f = some t) {w : List Nat}
    (hlen : w.length = f.data.rank) (hne : w ≠ f.data.zeroW)
    (h2 : 2 * f.data.ind w ≤ f.data.target) :
    ∃ e ∈ t.ents, e.w = w ∧ f.data.ind w = e.ind ∧ f.data.dim w = e.dim ∧
      f.data.selfDual w = e.sd ∧ f.data.pseudoreal w = e.pr ∧ t.T = f.data.target ∧
      entryFacts t.T e = true ∧ 0 < t.T := by
  have hok := tabOf_ok ht
  obtain ⟨e, he, hew⟩ := hok.complete w hlen hne h2
  obtain ⟨i, d, s, p⟩ := hok.ents_ok e he
  have hF := tabFacts' _ (tabOf_mem ht)
  refine ⟨e, he, hew, ?_, ?_, ?_, ?_, hok.T_eq, hF.2 e he, hF.1⟩ <;> rw [← hew] <;> assumption

theorem mulB_pos (hf : Bool) : 1 ≤ mulB hf := by unfold mulB; split <;> omega

/-- The inequalities satisfied by every `R` with `2·ind R ≤ T`, for every admissible factor. -/
theorem entry_facts {f : Factor} (P : FProf f) {w : List Nat} (hlen : w.length = f.data.rank)
    (hne : w ≠ f.data.zeroW) (h2 : 2 * f.data.ind w ≤ f.data.target) :
    0 < f.data.target ∧ f.data.target ≤ 4 * f.data.dim w * f.data.ind w ∧ 2 ≤ f.data.dim w ∧
      (f.data.dim w ≤ 13 → ∃ t, tabOf f = some t) ∧
      (f.data.dim w = 2 → f.data.pseudoreal w = true) := by
  rcases P with ⟨t, ht⟩ | ⟨L, hL⟩
  · obtain ⟨e, he, _, hi, hd, _, hp, hT, hF, hTp⟩ := tab_entry ht hlen hne h2
    obtain ⟨k1, _, k3, _⟩ := entryFacts_spec hF
    have hd2 := (tabOf_ok ht).dim2 e he
    refine ⟨hT ▸ hTp, by rw [hi, hd, ← hT]; exact k1, by rw [hd]; exact hd2,
      fun _ => ⟨t, ht⟩, fun h => by rw [hp]; exact k3 (hd ▸ h)⟩
  · have hT := hL.T_pos
    rcases hL.cls w hlen hne h2 with ⟨e1, e2, _, _, _⟩ | ⟨e1, e2⟩
    · have hd := L.d_ge hL.big
      have hk := L.κ_le hL.big
      refine ⟨hT, ?_, by omega, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      rw [e1, e2]; exact Nat.mul_le_mul_right _ hk
    · refine ⟨hT, ?_, by omega, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      have : 5 * f.data.ind w ≤ 4 * f.data.dim w * f.data.ind w :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-! ## Arithmetic helpers -/

theorem le_of_scaled {m i P T Q : Nat} (hm : 1 ≤ m) (hi : 0 < i) (h1 : m * i * P ≤ T)
    (h2 : T ≤ Q * i) : P ≤ Q := by
  apply Nat.le_of_mul_le_mul_right (c := i) _ hi
  have : P * i ≤ m * i * P := by
    rw [Nat.mul_comm P i, Nat.mul_assoc]
    calc i * P = 1 * (i * P) := (Nat.one_mul _).symm
      _ ≤ m * (i * P) := Nat.mul_le_mul_right _ hm
  omega

theorem lt_of_scaled' {m i P T : Nat} (hi : 0 < i) (h1 : m * i * P ≤ T) (h2 : T < 5 * i) :
    m * P < 5 := by
  apply Nat.lt_of_mul_lt_mul_right (a := i)
  have : m * P * i = m * i * P := Nat.mul_right_comm _ _ _
  omega

/-! ## Two large defining representations -/

theorem role_LL (L L' : LData) (hL : L.Big) (hL' : L'.Big) (hf : Bool)
    (h1 : mulB hf * L'.d ≤ L.κ) (h2 : mulB hf * L.d ≤ L'.κ)
    (h3 : hf = true → L.sd = true ∧ L'.sd = true ∧ L.pr ≠ L'.pr) :
    pr2 L.role L'.role hf = true := by
  rcases L with ⟨f, N⟩
  rcases L' with ⟨f', M⟩
  cases hf
  case true =>
    obtain ⟨s1, s2, s3⟩ := h3 rfl
    cases f <;> cases f' <;> simp only [LData.sd, LData.pr, Bool.false_eq_true, ne_eq, not_true_eq_false] at s1 s2 s3 <;>
      simp only [LData.Big, LData.κ, LData.d, LData.role, mulB, pr2, btHalf, btFull, if_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_and,
        or_false, false_or] at hL hL' h1 h2 ⊢ <;> omega
  case false =>
  cases f <;> cases f' <;>
    simp only [LData.Big, LData.κ, LData.d, LData.sd, LData.pr, LData.role, mulB, pr2, btHalf,
      btFull, if_true, if_false, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      false_or, or_false, beq_iff_eq, ne_eq, not_true_eq_false, and_false, imp_false,
      forall_const, Bool.true_eq_false, not_false_eq_true] at hL hL' h1 h2 h3 ⊢ <;> omega

/-! ## The pair statement in numeric form -/

/-- Hypotheses of a 2-gon, at both ends. -/
structure PairHyp (fa : Factor) (wa : List Nat) (fb : Factor) (wb : List Nat) (hf : Bool) : Prop where
  la : wa.length = fa.data.rank
  lb : wb.length = fb.data.rank
  na : wa ≠ fa.data.zeroW
  nb : wb ≠ fb.data.zeroW
  ta : 2 * fa.data.ind wa ≤ fa.data.target
  tb : 2 * fb.data.ind wb ≤ fb.data.target
  p1 : mulB hf * fa.data.ind wa * fb.data.dim wb ≤ fa.data.target
  p2 : mulB hf * fb.data.ind wb * fa.data.dim wa ≤ fb.data.target
  hh : hf = true → fa.data.selfDual wa = true ∧ fb.data.selfDual wb = true ∧
    fa.data.pseudoreal wa ≠ fb.data.pseudoreal wb

theorem PairHyp.swap {fa fb : Factor} {wa wb : List Nat} {hf : Bool}
    (H : PairHyp fa wa fb wb hf) : PairHyp fb wb fa wa hf :=
  ⟨H.lb, H.la, H.nb, H.na, H.tb, H.ta, H.p2, H.p1, fun e => by
    obtain ⟨a, b, c⟩ := H.hh e; exact ⟨b, a, Ne.symm c⟩⟩

theorem btPairOK_comm (fa : Factor) (wa : List Nat) (fb : Factor) (wb : List Nat) (hf : Bool) :
    btPairOK fa wa fb wb hf = btPairOK fb wb fa wa hf := by
  rw [btPairOK_eq, btPairOK_eq]
  have hs : ∀ ra rb, pr2 ra rb hf = pr2 rb ra hf := by
    intro ra rb; unfold pr2
    cases btHalf ra rb <;> cases btHalf rb ra <;> cases btFull ra rb <;> cases btFull rb ra <;> rfl
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨ra, hra, rb, hrb, h⟩; exact ⟨rb, hrb, ra, hra, by rw [hs]; exact h⟩
  · rintro ⟨rb, hrb, ra, hra, h⟩; exact ⟨ra, hra, rb, hrb, by rw [hs]; exact h⟩

theorem mem_fundLs (L : LData) (hB : L.Big) (hd : L.d ≤ 52) : L ∈ fundLs := by
  rcases L with ⟨f, N⟩
  cases f <;> simp only [LData.Big, LData.d] at hB hd <;>
    simp only [fundLs, List.mem_append, List.mem_map, List.mem_range, LData.mk.injEq]
  · exact .inl (.inl ⟨N - 14, by omega, by simp, by omega⟩)
  · exact .inl (.inr ⟨N - 11, by omega, by simp, by omega⟩)
  · exact .inr ⟨N - 22, by omega, by simp, by omega⟩

theorem fundCheck_spec {L : LData} (hL : L ∈ fundLs) {f : Factor} {t : Tab}
    (ht : tabOf f = some t) {e : Entry} (he : e ∈ t.ents) (hf : Bool)
    (h1 : mulB hf * e.dim ≤ L.κ) (h2 : mulB hf * e.ind * L.d ≤ t.T)
    (h3 : hf = true → L.sd = true ∧ e.sd = true ∧ L.pr ≠ e.pr) :
    ((roles f e.w).any fun rb => pr2 L.role rb hf) = true := by
  have k := List.all_eq_true.mp fundChecks_ok L hL
  unfold fundCheck at k
  have k1 := List.all_eq_true.mp k _ (tabOf_mem ht)
  have k2 := List.all_eq_true.mp k1 e he
  have k3 := List.all_eq_true.mp k2 hf (by cases hf <;> simp)
  dsimp only at k3
  have hc : (decide (mulB hf * e.dim ≤ L.κ) && decide (mulB hf * e.ind * L.d ≤ t.T) &&
      (!hf || (L.sd && e.sd && (L.pr != e.pr)))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨h1, h2⟩, ?_⟩
    cases hf
    · exact .inl rfl
    · obtain ⟨a, b, c⟩ := h3 rfl
      right; simp [a, b, c]
  rw [hc] at k3
  simpa using k3

/-- A large factor against any admissible factor. -/
theorem pair_large {fa fb : Factor} {L : LData} (LA : LargeOK fa L) (Pb : FProf fb)
    {wa wb : List Nat} {hf : Bool} (H : PairHyp fa wa fb wb hf) :
    btPairOK fa wa fb wb hf = true := by
  have hm := mulB_pos hf
  have hTa := LA.T_pos
  rcases LA.cls wa H.la H.na H.ta with ⟨hT, hd, hsd, hpr, hro⟩ | ⟨hbig, hd14⟩
  · -- defining representation of a large factor
    have hia : 0 < fa.data.ind wa := by
      rcases Nat.eq_zero_or_pos (fa.data.ind wa) with h | h
      · rw [h, Nat.mul_zero] at hT; omega
      · exact h
    have k1 : mulB hf * fb.data.dim wb ≤ L.κ := by
      apply Nat.le_of_mul_le_mul_right (c := fa.data.ind wa) _ hia
      have := H.p1
      rw [Nat.mul_right_comm] at this
      omega
    have hdL := L.d_ge LA.big
    rw [btPairOK_eq, hro]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rcases Pb with ⟨t, ht⟩ | ⟨L', LB⟩
    · obtain ⟨e, he, hew, hi, hdb, hsb, hpb, hTb, hF, _⟩ := tab_entry ht H.lb H.nb H.tb
      obtain ⟨_, k53, _, _⟩ := entryFacts_spec hF
      have k2 : mulB hf * e.ind * L.d ≤ t.T := by
        have := H.p2; rw [hi, hd, ← hTb] at this; exact this
      rw [← hew]
      by_cases h52 : L.d ≤ 52
      · refine fundCheck_spec (mem_fundLs L LA.big h52) ht he hf (by rw [← hdb]; exact k1) k2 ?_
        intro e1
        obtain ⟨s1, s2, s3⟩ := H.hh e1
        refine ⟨by rw [← hsd]; exact s1, by rw [← hsb]; exact s2, ?_⟩
        rw [← hpr, ← hpb]; exact s3
      · exfalso
        have : 53 * e.ind ≤ mulB hf * e.ind * L.d := by
          calc 53 * e.ind ≤ L.d * e.ind := Nat.mul_le_mul_right _ (by omega)
            _ = 1 * e.ind * L.d := by rw [Nat.one_mul, Nat.mul_comm]
            _ ≤ mulB hf * e.ind * L.d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
        omega
    · rcases LB.cls wb H.lb H.nb H.tb with ⟨hT', hd', hsd', hpr', hro'⟩ | ⟨hbig', _⟩
      · rw [hro']
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        have hib : 0 < fb.data.ind wb := by
          rcases Nat.eq_zero_or_pos (fb.data.ind wb) with h | h
          · rw [h, Nat.mul_zero] at hT'; have := LB.T_pos; omega
          · exact h
        have k2 : mulB hf * L.d ≤ L'.κ := by
          apply Nat.le_of_mul_le_mul_right (c := fb.data.ind wb) _ hib
          have := H.p2
          rw [Nat.mul_right_comm, hd] at this
          omega
        refine role_LL L L' LA.big LB.big hf (by rw [← hd']; exact k1) k2 ?_
        intro e1
        obtain ⟨s1, s2, s3⟩ := H.hh e1
        refine ⟨by rw [← hsd]; exact s1, by rw [← hsd']; exact s2, ?_⟩
        rw [← hpr, ← hpr']; exact s3
      · exfalso
        have hib : 0 < fb.data.ind wb := by omega
        have := lt_of_scaled' hib H.p2 hbig'
        rw [hd] at this
        have : 1 * L.d ≤ mulB hf * L.d := Nat.mul_le_mul_right _ hm
        omega
  · -- big representation of a large factor
    exfalso
    have hia : 0 < fa.data.ind wa := by omega
    have k1 := lt_of_scaled' hia H.p1 hbig
    rcases Pb with ⟨t, ht⟩ | ⟨L', LB⟩
    · obtain ⟨e, _, _, hi, hdb, hsb, _, hTb, hF, _⟩ := tab_entry ht H.lb H.nb H.tb
      obtain ⟨_, _, _, k14⟩ := entryFacts_spec hF
      have k := k14 hf (by rw [← hdb]; omega)
        (fun e1 => by rw [← hsb]; exact (H.hh e1).2.1)
      have := H.p2
      rw [hi, ← hTb] at this
      have : 14 * mulB hf * e.ind ≤ mulB hf * e.ind * fa.data.dim wa := by
        rw [Nat.mul_comm 14, Nat.mul_assoc, Nat.mul_comm 14, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hd14
      omega
    · have : 14 ≤ fb.data.dim wb := by
        rcases LB.cls wb H.lb H.nb H.tb with ⟨_, hd', _⟩ | ⟨_, h'⟩
        · rw [hd']; exact L'.d_ge LB.big
        · exact h'
      have : 1 * fb.data.dim wb ≤ mulB hf * fb.data.dim wb := Nat.mul_le_mul_right _ hm
      omega

/-- Two fixed-rank factors: the kernel check `pairs_ok`. -/
theorem pair_fixed {fa fb : Factor} {ta tb : Tab} (hta : tabOf fa = some ta)
    (htb : tabOf fb = some tb) {wa wb : List Nat} {hf : Bool} (H : PairHyp fa wa fb wb hf) :
    btPairOK fa wa fb wb hf = true := by
  obtain ⟨ea, hea, hwa, ia, da, sa, pa, hTa, _, _⟩ := tab_entry hta H.la H.na H.ta
  obtain ⟨eb, heb, hwb, ib, db, sb, pb, hTb, _, _⟩ := tab_entry htb H.lb H.nb H.tb
  have hmem : (ea, eb, hf) ∈ pairList ta tb := by
    simp only [pairList, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    refine ⟨ea, hea, eb, heb, hf, ⟨by cases hf <;> simp, ?_⟩, rfl, rfl, rfl⟩
    have p1 := H.p1
    have p2 := H.p2
    rw [ia, db, ← hTa] at p1
    rw [ib, da, ← hTb] at p2
    simp only [pairIneq, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    refine ⟨⟨⟨p1, p2⟩, ?_⟩, ?_⟩
    · cases hf
      · exact .inl rfl
      · obtain ⟨s1, s2, _⟩ := H.hh rfl
        right; rw [← sa, ← sb]; exact ⟨s1, s2⟩
    · cases hf
      · exact .inl rfl
      · obtain ⟨_, _, s3⟩ := H.hh rfl
        right; rw [← pa, ← pb]; simpa using s3
  have := pairOK_of hta htb
  simp only [pairOK, List.all_eq_true] at this
  have := this _ hmem
  rw [hwa, hwb] at this
  exact this

theorem pair_core {fa fb : Factor} (Pa : FProf fa) (Pb : FProf fb) {wa wb : List Nat}
    {hf : Bool} (H : PairHyp fa wa fb wb hf) : btPairOK fa wa fb wb hf = true := by
  rcases Pa with ⟨ta, hta⟩ | ⟨L, LA⟩
  · rcases Pb with ⟨tb, htb⟩ | ⟨L', LB⟩
    · exact pair_fixed hta htb H
    · rw [btPairOK_comm]; exact pair_large LB (.inl ⟨ta, hta⟩) H.swap
  · exact pair_large LA Pb H

/-! ## Back to the semisimple model -/

theorem getD_mem {fs : List Factor} {a : Nat} (ha : a < fs.length) : fs.getD a .G2 ∈ fs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact List.getElem_mem ha

theorem len_gaugeOf (fs : List Factor) : (gaugeOf fs).length = fs.length := by simp [gaugeOf]

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm)
include hfs

theorem prof_at {a : Nat} (ha : a < fs.length) : FProf (fs.getD a .G2) :=
  fprof _ (hfs _ (getD_mem ha))

theorem hwf_of : ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b) := by
  intro b hb
  rw [len_gaugeOf fs] at hb
  rw [fac_gaugeOf fs hb]; exact (prof_at hfs hb).wf

theorem hfd_of : ∀ b < (gaugeOf fs).length, fundDimsB (fac (gaugeOf fs) b) = true := by
  intro b hb
  rw [len_gaugeOf fs] at hb
  rw [fac_gaugeOf fs hb]; exact (prof_at hfs hb).fd

end Model

/-- Half-hyper charged under exactly `a, b`: both self-dual, exactly one pseudoreal. -/
theorem half_two {gs : List SimpleData} {h : SHyper} (hv : Valid gs h) {a b : Nat}
    (ha : a < gs.length) (hb : b < gs.length) (hab : a ≠ b)
    (hrest : ∀ d < gs.length, d ≠ a → d ≠ b → TrivAt gs h d) (hhalf : h.half = true) :
    (fac gs a).selfDual (wAt h a) = true ∧ (fac gs b).selfDual (wAt h b) = true ∧
      (fac gs a).pseudoreal (wAt h a) ≠ (fac gs b).pseudoreal (wAt h b) := by
  obtain ⟨hsd, hodd⟩ := hv.2.2.2 hhalf
  refine ⟨hsd a ha, hsd b hb, ?_⟩
  unfold numPseudo at hodd
  rw [ssum_two ha hb hab (fun d hd h1 h2 => by
    have := hrest d hd h1 h2; unfold TrivAt at this
    rw [this, pseudoreal_zeroW]; rfl)] at hodd
  revert hodd
  cases (fac gs a).pseudoreal (wAt h a) <;> cases (fac gs b).pseudoreal (wAt h b) <;> simp

/-- **[BT] Table 3 (2-gons), arbitrary rank.** -/
theorem multi_charged_pair' (fs : List Factor) (hfs : ∀ f ∈ fs, f.Adm) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length) (hb : b < fs.length)
    (hab : a ≠ b) (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hrest : ∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) :
    btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true := by
  have hl := len_gaugeOf fs
  have hwf := hwf_of hfs
  have hfd := hfd_of hfs
  have hvh := hv h hh
  have ha' : a < (gaugeOf fs).length := hl ▸ ha
  have hb' : b < (gaugeOf fs).length := hl ▸ hb
  have ea := fac_gaugeOf fs ha
  have eb := fac_gaugeOf fs hb
  have p1 := pair_bound hwf hc hh hvh ha' hb' hab
  have p2 := pair_bound hwf hc hh hvh hb' ha' (Ne.symm hab)
  have t1 := two_ind_le hwf hc hh hvh ha' hb' hab (hfd b hb') hntb
  have t2 := two_ind_le hwf hc hh hvh hb' ha' (Ne.symm hab) (hfd a ha') hnta
  have la := hvh.2.1 a ha'
  have lb := hvh.2.1 b hb'
  have hh2 := half_two hvh ha' hb' hab (fun d hd h1 h2 => hrest d (hl ▸ hd) h1 h2)
  unfold TrivAt at hnta hntb
  rw [mulH_eq, targetAt] at p1 p2
  rw [targetAt] at t1 t2
  simp only [ea, eb] at p1 p2 t1 t2 la lb hnta hntb hh2
  exact pair_core (prof_at hfs ha) (prof_at hfs hb)
    ⟨la, lb, hnta, hntb, t1, t2, p1, p2, hh2⟩

end Semisimple
end N2
