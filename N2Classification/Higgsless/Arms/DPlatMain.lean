import N2Classification.Higgsless.Arms.DPlat

/-!
# `D` shapes through the plateau are `c = 6` chains (`armD_plat`)

**`armD_plat`**: a `D`-shaped member with labels `≤ 21` and no detected `D̃` whose run from the
centre enters the `USp(6) – SO(8)` plateau through a listed prefix realises `fa_skC L a b`
(`a` the fork gadget `SO(7)[SU(2), SU(2)]`, `b` the gadget of the suffix).  The `D`-shape
analogue of `plr_main`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem range_map_add {α : Type} (f : Nat → α) (a m : Nat) :
    (List.range (a + m)).map f = (List.range a).map f ++ (List.range m).map (fun i => f (a + i)) := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hR : Realizes s fs c)
  (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
include D hfs hff hb hR hsurj

/-- **A `D`-shaped member whose run enters the plateau through a listed prefix is a `c = 6`
chain.** -/
theorem armD_plat (hr : 1 ≤ r) (hf : ffB s = true)
    (hlab : ∀ a < r + 3, aff_lab (C.K a) ≤ 21)
    (hno0 : ∀ t, t < r → (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) t ≠ none)
    (hpl : ∃ t, t ≤ r ∧ armIsPlat ((C.armD_seg hb hsurj hr).run 0 (forkSt C.fork) t) = true ∧
      armD_pref.contains ((C.armD_seg hb hsurj hr).pre 0 (forkSt C.fork) t) = true) :
    ∃ L a b, fa_cOK L a b ∧ Realizes (fa_skC L a b) fs c := by
  have hmem := C.armD_fork_mem D hfs hff hb hR hsurj hr hf hlab
  obtain ⟨σ0, τ0, fl0, hmap⟩ := C.armD_wsk_skmap D hfs hff hb hsurj hr
  have h0K : (forkSt C.fork).K = C.K ((C.armD_seg hb hsurj hr).av 0) := rfl
  have h0R : (forkSt C.fork).R = C.gres ((C.armD_seg hb hsurj hr).av 0) +
      C.Cn ((C.armD_seg hb hsurj hr).ae 0) ((C.armD_seg hb hsurj hr).av 0) :=
    C.armD_fork_R hb hsurj hr
  have hN : C.gres ((C.armD_seg hb hsurj hr).av r) +
      C.Cn ((C.armD_seg hb hsurj hr).ae (r - 1)) ((C.armD_seg hb hsurj hr).av r) =
      budget (C.K ((C.armD_seg hb hsurj hr).av r)) := by
    show C.gres (dV r) + C.Cn (r - 1 + 2) (dV r) = budget (C.K (dV r))
    rw [show r - 1 + 2 = r + 1 by omega]; exact C.armD_nodeN hb hsurj hr
  have hlab' : ∀ a, 0 < a → a ≤ r → aff_lab (C.K ((C.armD_seg hb hsurj hr).av a)) ≤ 21 :=
    fun a h1 h2 => by
      show aff_lab (C.K (dV a)) ≤ 21
      rw [dV_pos h1]; exact hlab _ (by omega)
  have hK00 : C.K ((C.armD_seg hb hsurj hr).av 0) = C.K 0 := rfl
  generalize C.armD_seg hb hsurj hr = T at hmap h0K h0R hN hlab' hno0 hpl hK00
  generalize hst : forkSt C.fork = st0 at hmap h0K h0R hno0 hpl
  have hno : ∀ t, 0 + t < r → T.nxt 0 st0 t ≠ none := fun t ht => hno0 t (by omega)
  have hr0 : 0 < r := by omega
  obtain ⟨t0, ht0, hp0, hpref⟩ := hpl
  have hpm : T.pre 0 st0 t0 ∈ armD_pref := by simpa using hpref
  have hpok := List.all_eq_true.mp armD_pref_ok _ hpm
  have hlet : ∀ t i, i < t → (T.pre 0 st0 t).getD i armLd = T.letter 0 st0 i := fun t i hi => by
    unfold ArmSeg.pre
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  have hRK : ∀ t, (T.run 0 st0 t).K = C.K (T.av t) := fun t => by
    rw [T.run_K h0K t, Nat.zero_add]
  -- path-goodness after the plateau state
  have hacc_r : arm_acc (T.run 0 st0 r) = true :=
    T.grun_acc hr0 h0K hfs hff hb hf hR (t := r) (by omega) hN
  have hnacc0 : arm_acc (T.run 0 st0 t0) = false := by
    have hc := plr_chk hp0
    unfold plrChk at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.1
  have ht0r : t0 < r := by
    apply Nat.lt_of_le_of_ne ht0
    intro h; rw [h, hacc_r] at hnacc0; cases hnacc0
  have hgoodA : ∀ m, t0 + m ≤ r → armGood.contains (T.run 0 st0 (t0 + m)) = true := by
    obtain ⟨k1, k2⟩ := T.restart_R h0K h0R (a := t0) (by omega)
    rw [Nat.zero_add] at k1 k2
    have hreach : T.run 0 st0 t0 ∈ armReach := by
      have hq := List.all_eq_true.mp armD_pref_reach _ hpm
      unfold armD_prefReach at hq
      rcases t0 with _ | t1
      · simp [ArmSeg.pre] at hq
      · rw [T.pre_succ] at hq
        simp only [List.getLast?_append, List.getLast?_singleton] at hq
        exact armD_optReach_getD _ hq
    have := T.grun_good (o := t0) (st0 := T.run 0 st0 t0) ht0r k1 k2 D hfs hff hb hf hR
      (fun a h1 h2 => hlab' a (by omega) h2) hN
      (fun t ht => by
        have := T.nxt_add 0 t0 st0 t
        rw [Nat.zero_add] at this
        rw [this]; exact hno _ (by omega))
      armClosed_ok hreach
    intro m hm
    have h := this m hm
    have e := T.run_add 0 t0 st0 m
    rw [Nat.zero_add] at e
    rw [e] at h; exact h
  have hstepM : ∀ t, t < r → ((T.letter 0 st0 t).2.1, (T.letter 0 st0 t).2.2.1,
      (T.letter 0 st0 t).2.2.2, some (T.run 0 st0 (t + 1))) ∈ arm_trans 21 (T.run 0 st0 t) :=
    fun t ht => T.grun_step hr0 h0K h0R D hfs hff hb hf hR hlab' hno (t := t) (by omega)
  -- the prefix
  simp only [armD_prefOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpok
  obtain ⟨⟨⟨⟨pK, pR⟩, pN⟩, pK'⟩, pcase⟩ := hpok
  rw [T.pre_len] at pcase
  have ht0pos : 0 < t0 := by rcases pcase with ⟨h, -⟩ | ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩ <;> omega
  rw [hlet t0 0 ht0pos] at pK pR pN pK' pcase
  have hK0B : C.K 0 = .fac (.B 3) := by
    have : (T.run 0 st0 0).K = .fac (.B 3) := pK
    rw [hRK 0, hK00] at this; exact this
  obtain ⟨q, jA, hq01, hjA, ht0q, hpreN, hpreR, hK0q⟩ : ∃ q jA, (q = 0 ∨ q = 1) ∧
      (jA = if q = 0 then Rep.S else Rep.V) ∧ t0 = q + 1 ∧
      (T.pre 0 st0 t0).map plrN =
        (Kind.fac (.B 3), 0) :: (if q = 0 then [] else [(Kind.fac (.C 3), 1)]) ∧
      (T.pre 0 st0 t0).map plrR = (jA, Rep.F) :: (if q = 0 then [] else [(Rep.F, Rep.V)]) ∧
      (T.run 0 st0 t0).K = (if (q + 0) % 2 = 0 then Kind.fac (.C 3) else .fac (.D 4)) := by
    rcases pcase with ⟨h1, h2⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · subst h1
      refine ⟨0, .S, Or.inl rfl, rfl, rfl, ?_, ?_, ?_⟩
      · show [plrN (T.letter 0 st0 0)] = _
        rw [pN]; rfl
      · show [plrR (T.letter 0 st0 0)] = _
        rw [h2]; rfl
      · rw [hRK 1]; exact pK'
    · subst h1
      rw [hlet 2 1 (by omega)] at h3 h4 h5
      refine ⟨1, .V, Or.inr rfl, rfl, rfl, ?_, ?_, ?_⟩
      · show [plrN (T.letter 0 st0 0), plrN (T.letter 0 st0 1)] = _
        rw [pN, h3]; rfl
      · show [plrR (T.letter 0 st0 0), plrR (T.letter 0 st0 1)] = _
        rw [h2, h4]; rfl
      · rw [hRK 2]; exact h5
  -- the maximal plateau stretch
  obtain ⟨n1, -, hPn, hmin⟩ := armD_first
    (P := fun m => ¬ (t0 + m + 1 ≤ r ∧ armIsPlat (T.run 0 st0 (t0 + m + 1)) = true)) r
    (by intro h; omega)
  have hplat : ∀ i, i ≤ n1 → t0 + i ≤ r ∧ armIsPlat (T.run 0 st0 (t0 + i)) = true := by
    intro i hi
    cases i with
    | zero => exact ⟨by omega, hp0⟩
    | succ j => exact Classical.not_not.mp (hmin j (by omega))
  obtain ⟨ha1, hp1⟩ := hplat n1 (Nat.le_refl _)
  have hchk1 := plr_chk hp1
  unfold plrChk at hchk1
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk1
  obtain ⟨hnacc, htr1⟩ := hchk1
  have ha1r : t0 + n1 < r := by
    apply Nat.lt_of_le_of_ne ha1
    intro h; rw [h, hacc_r] at hnacc; cases hnacc
  have hnp : armIsPlat (T.run 0 st0 (t0 + n1 + 1)) = false := by
    cases h : armIsPlat (T.run 0 st0 (t0 + n1 + 1))
    · rfl
    · exact absurd ⟨by omega, h⟩ hPn
  have hm1 := hstepM (t0 + n1) ha1r
  have hg1 := hgoodA (n1 + 1) (by omega)
  rw [show t0 + (n1 + 1) = t0 + n1 + 1 by omega] at hg1
  have h1 := htr1 _ hm1
  simp only [hg1, hnp, Bool.not_true, Bool.false_or, Bool.false_eq_true, if_false,
    Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨hK1, hF1⟩, hrb⟩, hb2r⟩, hdfs⟩ := h1
  -- the suffix
  generalize hjB : (T.letter 0 st0 (t0 + n1)).2.2.2 = jB at hrb hb2r hdfs
  have hcov : plrCov jB ((List.range (r - (t0 + n1 + 1))).map
      (fun m => T.letter 0 st0 (t0 + n1 + 1 + m))) (T.run 0 st0 r) = true := by
    by_cases hlast : t0 + n1 + 1 = r
    · have := armDfsW_acc hdfs (by rw [hlast]; exact hacc_r)
      rw [hlast] at this
      rw [show r - (t0 + n1 + 1) = 0 by omega]; exact this
    · obtain ⟨k1, k2⟩ := T.restart_R h0K h0R (a := t0 + n1 + 1) (by omega)
      rw [Nat.zero_add] at k1 k2
      have hnx : ∀ t, t0 + n1 + 1 + t < r →
          T.nxt (t0 + n1 + 1) (T.run 0 st0 (t0 + n1 + 1)) t ≠ none := fun t ht => by
        have := T.nxt_add 0 (t0 + n1 + 1) st0 t
        rw [Nat.zero_add] at this
        rw [this]; exact hno _ (by omega)
      have hgd : ∀ t, t0 + n1 + 1 + t ≤ r →
          armGood.contains (T.run (t0 + n1 + 1) (T.run 0 st0 (t0 + n1 + 1)) t) = true :=
        fun t ht => by
          have e := T.run_add 0 (t0 + n1 + 1) st0 t
          rw [Nat.zero_add] at e
          rw [e]
          have := hgoodA (n1 + 1 + t) (by omega)
          rw [show t0 + (n1 + 1 + t) = t0 + n1 + 1 + t by omega] at this
          exact this
      have := T.grun_dfsW (o := t0 + n1 + 1) (st0 := T.run 0 st0 (t0 + n1 + 1)) k1 k2 D hfs hff
        hb hf hR (by omega) (fun a h1 h2 => hlab' a (by omega) h2) hN hnx
        (good := (armGood.contains ·)) hgd hdfs
      have epre : T.pre (t0 + n1 + 1) (T.run 0 st0 (t0 + n1 + 1)) (r - (t0 + n1 + 1)) =
          (List.range (r - (t0 + n1 + 1))).map (fun m => T.letter 0 st0 (t0 + n1 + 1 + m)) := by
        unfold ArmSeg.pre
        apply List.map_congr_left
        intro i _
        have := T.letter_add 0 (t0 + n1 + 1) st0 i
        rw [Nat.zero_add] at this
        exact this
      have erun : T.run (t0 + n1 + 1) (T.run 0 st0 (t0 + n1 + 1)) (r - (t0 + n1 + 1)) =
          T.run 0 st0 r := by
        have := T.run_add 0 (t0 + n1 + 1) st0 (r - (t0 + n1 + 1))
        rw [Nat.zero_add, show t0 + n1 + 1 + (r - (t0 + n1 + 1)) = r by omega] at this
        exact this
      rw [epre, erun] at this
      exact this
  unfold plrCov at hcov
  obtain ⟨v, hv, hvm⟩ := List.any_eq_true.mp hcov
  have hvok := List.all_eq_true.mp plrSuf_ok v hv
  obtain ⟨jB', B, rB, b, slB, tlB, fllB⟩ := v
  simp only [Bool.and_eq_true, beq_iff_eq] at hvm
  obtain ⟨⟨hjB', hBN⟩, hBR⟩ := hvm
  subst jB'
  simp only [plrSOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvok
  obtain ⟨⟨⟨⟨⟨⟨hBlen, hrootB⟩, hcertB⟩, hslB0⟩, hb'⟩, hjBc⟩, hflB⟩ := hvok
  -- the plateau letters
  have hstep : ∀ i, i < n1 → T.letter 0 st0 (t0 + i) = (T.run 0 st0 (t0 + i),
      (plrLab (T.run 0 st0 (t0 + i)).K).1, (plrLab (T.run 0 st0 (t0 + i)).K).2.1,
      (plrLab (T.run 0 st0 (t0 + i)).K).2.2) := by
    intro i hi
    obtain ⟨hik, hpi⟩ := hplat i (by omega)
    obtain ⟨hik', hpi'⟩ := hplat (i + 1) (by omega)
    have hc := plr_chk hpi
    unfold plrChk at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
    have hm := hstepM (t0 + i) (by omega)
    have h := hc.2 _ hm
    have hg := hgoodA (i + 1) (by omega)
    rw [show t0 + (i + 1) = t0 + i + 1 by omega] at hg
    have hpi2 : armIsPlat (T.run 0 st0 (t0 + i + 1)) = true := by
      rw [show t0 + i + 1 = t0 + (i + 1) by omega]; exact hpi'
    simp only [hg, hpi2, Bool.not_true, Bool.false_or, if_true, beq_iff_eq] at h
    show (T.run 0 st0 (t0 + i), ((T.letter 0 st0 (t0 + i)).2.1, (T.letter 0 st0 (t0 + i)).2.2.1,
      (T.letter 0 st0 (t0 + i)).2.2.2)) = _
    rw [h]
  have hkind : ∀ i, i ≤ n1 → (T.run 0 st0 (t0 + i)).K =
      if (q + i) % 2 = 0 then .fac (.C 3) else .fac (.D 4) := by
    intro i
    induction i with
    | zero => intro _; exact hK0q
    | succ i ih =>
      intro hi
      have e := congrArg (fun l : ArmL => l.2.2.1) (hstep i (by omega))
      have e' : C.K (T.av (0 + (t0 + i) + 1)) = (plrLab (T.run 0 st0 (t0 + i)).K).2.1 := e
      rw [hRK, show t0 + (i + 1) = 0 + (t0 + i) + 1 by omega, e', ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (q + i) with h2 | h2
      · rw [if_pos h2, if_neg (by omega)]; rfl
      · rw [if_neg (by omega), if_pos (by omega)]; rfl
  have hletN : ∀ i, i < n1 → plrN (T.letter 0 st0 (t0 + i)) =
        (if (q + i) % 2 = 0 then (.fac (.C 3), 0) else (.fac (.D 4), 0)) ∧
      plrR (T.letter 0 st0 (t0 + i)) = (if (q + i) % 2 = 0 then (.F, .V) else (.V, .F)) := by
    intro i hi
    rw [hstep i hi]
    have hmem' := plr_isPlat (hplat i (by omega)).2
    have hall := List.all_eq_true.mp plr_platLet _ hmem'
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    rw [hall.1.1.1, hall.1.1.2, hkind i (by omega)]
    constructor <;> split <;> simp
  have hmidN : ((List.range n1).map (fun i => T.letter 0 st0 (t0 + i))).map plrN = plrMN q n1 := by
    unfold plrMN; rw [List.map_map]
    apply List.map_congr_left; intro i hi
    exact (hletN i (List.mem_range.mp hi)).1
  have hmidR : ((List.range n1).map (fun i => T.letter 0 st0 (t0 + i))).map plrR = plrMR q n1 := by
    unfold plrMR; rw [List.map_map]
    apply List.map_congr_left; intro i hi
    exact (hletN i (List.mem_range.mp hi)).2
  -- the exit letter
  have hR8 : (T.run 0 st0 (t0 + n1)).R = 8 := by
    have hall := List.all_eq_true.mp plr_platLet _ (plr_isPlat hp1)
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    have := hall.2
    rw [if_pos hK1] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have hexN : plrN (T.letter 0 st0 (t0 + n1)) = (.fac (.C 3), plrRb jB) := by
    show (aff_b2k (T.run 0 st0 (t0 + n1)).K, (T.run 0 st0 (t0 + n1)).R -
      ell (T.run 0 st0 (t0 + n1)).K (T.letter 0 st0 (t0 + n1)).2.1 *
        dim (T.letter 0 st0 (t0 + n1)).2.2.1 (T.letter 0 st0 (t0 + n1)).2.2.2) = _
    rw [hjB, hR8, hrb, hK1]; rfl
  have hexR : plrR (T.letter 0 st0 (t0 + n1)) = (.F, jB) := by
    show (aff_b2r (T.run 0 st0 (t0 + n1)).K (T.letter 0 st0 (t0 + n1)).2.1,
      aff_b2r (T.letter 0 st0 (t0 + n1)).2.2.1 (T.letter 0 st0 (t0 + n1)).2.2.2) = _
    rw [hjB, hb2r, hK1, hF1]; rfl
  -- the word
  have hW' : ∀ x m, x = t0 + (n1 + (1 + m)) →
      T.pre 0 st0 x = T.pre 0 st0 t0 ++ ((List.range n1).map (fun i => T.letter 0 st0 (t0 + i)) ++
      (T.letter 0 st0 (t0 + n1) :: (List.range m).map
        (fun m => T.letter 0 st0 (t0 + n1 + 1 + m)))) := by
    intro x m hx
    subst hx
    unfold ArmSeg.pre
    rw [range_map_add, range_map_add, range_map_add]
    congr 2
    show [T.letter 0 st0 (t0 + (n1 + 0))] ++ _ = _
    rw [Nat.add_zero]
    show _ :: (List.range _).map _ = _
    congr 1
    apply List.map_congr_left; intro i _
    show T.letter 0 st0 (t0 + (n1 + (1 + i))) = T.letter 0 st0 (t0 + n1 + 1 + i)
    rw [show t0 + (n1 + (1 + i)) = t0 + n1 + 1 + i by omega]
  have hW := hW' r (r - (t0 + n1 + 1)) (by omega)
  have hWN : (T.pre 0 st0 r).map plrN ++ [(aff_b2k (T.run 0 st0 r).K, (T.run 0 st0 r).R)] =
      (T.pre 0 st0 t0).map plrN ++ (plrMN q n1 ++ ((.fac (.C 3), plrRb jB) :: B)) := by
    rw [hW, hBN]
    simp only [List.map_append, List.map_cons, hmidN, hexN, List.append_assoc, List.cons_append]
  have hWR : (T.pre 0 st0 r).map plrR =
      (T.pre 0 st0 t0).map plrR ++ (plrMR q n1 ++ ((.F, jB) :: rB)) := by
    rw [hW, hBR]
    simp only [List.map_append, List.map_cons, hmidR, hexR]
  have hpar : (q + n1) % 2 = 0 := by
    have := hkind n1 (Nat.le_refl _)
    rw [hK1] at this
    apply Classical.byContradiction; intro h
    rw [if_neg h] at this; cases this
  obtain ⟨L, hL⟩ : ∃ L, q + n1 = 2 * L := ⟨(q + n1) / 2, by omega⟩
  -- the fork
  have hsK : st0.K = .fac (.B 3) := pK
  have hsR : st0.R = 12 := pR
  generalize C.fork = f at hmem hst hmap
  have hfb := List.all_eq_true.mp armD_forkB3_ok f hmem
  obtain ⟨K0, iu1, K1, iv1, iu2, K2, iv2⟩ := f
  have hK0 : K0 = .fac (.B 3) := by rw [← hst] at hsK; exact hsK
  subst hK0
  simp only [armD_forkB3, hst, hsK, hsR, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.true_and] at hfb
  obtain ⟨⟨⟨⟨⟨hk1, hv1⟩, hu1⟩, hk2⟩, hv2⟩, hu2⟩ := hfb
  subst hk1 hv1 hk2 hv2
  have hreal0 : Realizes (armD_wsk ⟨.fac (.B 3), iu1, .fac (.A 1), .F, iu2, .fac (.A 1), .F⟩
      (pSk ((T.pre 0 st0 r).map plrN ++ [(aff_b2k (T.run 0 st0 r).K, (T.run 0 st0 r).R)])
        ((T.pre 0 st0 r).map plrR))) fs c := by
    have h := aff_realizes_b2c2 (N2.Catalogue.realizes_map hmap hR)
    have hk0 : kindAt (armWSk (T.pre 0 st0 r) (T.run 0 st0 r)) 0 = .fac (.B 3) := by
      unfold armWSk
      refine (congrArg Node.k (armSk_node _ _ _ (Nat.succ_pos _))).trans ?_
      show (if 0 < (T.pre 0 st0 r).length then ((T.pre 0 st0 r).getD 0 armLd).1.K else _) = _
      rw [if_pos (by rw [T.pre_len]; exact hr0), hlet r 0 hr0]
      exact pK
    rw [armD_wsk_b2c2 _ _ (by rw [hk0]; decide)
      (show Kind.fac (.A 1) ≠ .fac (.B 2) by decide) (show Kind.fac (.A 1) ≠ .fac (.B 2) by decide),
      plr_word (T.grun_chain h0K r)] at h
    exact h
  rw [hWN, hWR, hpreN, hpreR] at hreal0
  have hreal1 : Realizes (armD_wsk ⟨.fac (.B 3), iu1, .fac (.A 1), .F, iu2, .fac (.A 1), .F⟩
      (pSk ((.fac (.B 3), 0) :: (pskTW L q (plrRb jB) ++ B))
        ((jA, .F) :: (pskTR L ++ (.F, jB) :: rB)))) fs c := by
    rcases hq01 with h | h
    · subst h
      have hn : n1 = 2 * L := by omega
      subst hn
      rw [← plr_trunkN0, ← plr_trunkR0]
      simpa [List.append_assoc] using hreal0
    · subst h
      rw [← plr_trunkN1 L n1 _ hL, ← plr_trunkR1 L n1 hL]
      simpa [List.append_assoc] using hreal0
  rw [armD_wsk_psk _ _ _ _ _ (by decide) (by simp [pskTW_len]; omega)] at hreal1
  -- the gadgets
  have hjA2 : jA = .S ∨ jA = .V := by
    rcases hq01 with h | h <;> subst h <;> simp [hjA]
  have hgad := armD_gad_ok
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgad
  obtain ⟨⟨⟨hcertA, ha⟩, hjA'⟩, hflA⟩ := hgad iu1 (by rcases hu1 with h | h <;> simp [h])
    iu2 (by rcases hu2 with h | h <;> simp [h]) jA (by rcases hjA2 with h | h <;> simp [h])
  generalize (armD_gad iu1 iu2 jA).1 = a at hcertA ha hjA' hflA
  have h0A : (armD_gad iu1 iu2 jA).2.1.getD 0 0 = 0 := by
    unfold armD_gad; simp only []; repeat' split
    all_goals rfl
  have HA := aff_skB_sound hcertA
  have HB := aff_skB_sound hcertB
  have hjBe : (faCE b).2.1 = jB := by simpa using hjBc
  obtain ⟨σ, τ, fl, HM⟩ := plw_fork jA jB L q (plrRb jB)
    (gF := armD_gF ⟨.fac (.B 3), iu1, .fac (.A 1), .F, iu2, .fac (.A 1), .F⟩)
    (by intro e he; simp [armD_gF] at he; rcases he with h | h <;> subst h <;> simp [armD_gF])
    (by simp [armD_gF]) HA h0A hBlen hrootB HB hslB0
  have hreal2 := N2.Catalogue.realizes_map HM hreal1
  have hAl : (faCE a).1.nodes.length = 3 := HA.len
  have hTl : (faTrunk6 L q (plrRb jB)).nodes.length = 2 * L + 1 := by simp [faTrunk6]
  have hqa : (if (faCE a).2.2 then 1 else 0) = q := by
    rw [hflA]
    rcases hq01 with h | h <;> subst h <;> simp [hjA]
  have efa : fa_skC L a b = faAtt (faAtt (faTrunk6 L q (plrRb jB)) (faCE a).1
      ⟨2 * L + 1, 0, jA, .F, true⟩) (faCE b).1 ⟨3 + 2 * L + 1, 2 * L, jB, .F, true⟩ := by
    unfold fa_skC
    simp only [hqa, hflB, hjA', hjBe]
    have hAl' : (faAtt (faTrunk6 L q (plrRb jB)) (faCE a).1
        ⟨(faTrunk6 L q (plrRb jB)).nodes.length, 0, jA, .F, true⟩).nodes.length =
        3 + 2 * L + 1 := by
      show ((faTrunk6 L q (plrRb jB)).nodes ++ (faCE a).1.nodes).length = _
      rw [List.length_append, hTl, hAl]; omega
    rw [hAl', hTl]
  have hreal3 : Realizes (fa_skC L a b) fs c := by rw [efa]; exact hreal2
  refine ⟨L, a, b, ⟨ha, hb', fun hL0 => ?_⟩, hreal3⟩
  rintro ⟨h1, -⟩
  rw [h1] at hqa
  have : q = 1 := by simpa using hqa.symm
  omega

end TreeCtx

end N2.HU
