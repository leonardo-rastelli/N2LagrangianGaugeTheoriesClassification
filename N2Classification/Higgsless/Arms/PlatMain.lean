import N2Classification.Higgsless.Arms.PlatData
import N2Classification.Higgsless.Arms.ArmA

/-!
# Path members through the plateau are `c = 6` chains (`plr_main`)
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The plateau nodes after a start of parity `q` (`0`: `USp(6)`, `1`: `SO(8)`). -/
def plrMN (q n : Nat) : List (Kind × Nat) :=
  (List.range n).map fun i => if (q + i) % 2 = 0 then (.fac (.C 3), 0) else (.fac (.D 4), 0)
def plrMR (q n : Nat) : List (Rep × Rep) :=
  (List.range n).map fun i => if (q + i) % 2 = 0 then (.F, .V) else (.V, .F)

theorem plr_ext {α : Type} (l m : List α) (d : α) (hl : l.length = m.length)
    (h : ∀ i < l.length, l.getD i d = m.getD i d) : l = m := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  exact this

theorem plr_trunkN0 (L rb : Nat) :
    plrMN 0 (2 * L) ++ [(.fac (.C 3), rb)] = pskTW L 0 rb := by
  apply plr_ext _ _ pnD (by simp [plrMN, pskTW])
  intro i hi
  have hi' : i < 2 * L + 1 := by simpa [plrMN] using hi
  rw [plr_getD_snoc]
  unfold pskTW; rw [psk_getD_range _ _ _ hi']
  have hlen : (plrMN 0 (2 * L)).length = 2 * L := by simp [plrMN]
  rw [hlen]
  by_cases h : i < 2 * L
  · rw [if_pos h]; unfold plrMN; rw [psk_getD_range _ _ _ h]
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega : ¬ i = 2 * L)]; simp
    · rw [if_neg (by omega), if_pos h2]
  · have : i = 2 * L := by omega
    subst this
    rw [if_neg h, if_pos rfl, if_neg (by omega), if_pos rfl]; simp

theorem plr_trunkN1 (L n rb : Nat) (hL : 1 + n = 2 * L) :
    ((Kind.fac (.C 3), 1) : Kind × Nat) :: plrMN 1 n ++ [(.fac (.C 3), rb)] = pskTW L 1 rb := by
  apply plr_ext _ _ pnD (by simp [plrMN, pskTW]; omega)
  intro i hi
  have hlen : (plrMN 1 n).length = n := by simp [plrMN]
  have hi' : i < 2 * L + 1 := by simp [plrMN] at hi; omega
  unfold pskTW; rw [psk_getD_range _ _ _ hi']
  cases i with
  | zero => rw [if_neg (by omega), if_pos rfl, if_neg (by omega : ¬ 0 = 2 * L)]; rfl
  | succ j =>
    show (plrMN 1 n ++ [((Kind.fac (.C 3), rb) : Kind × Nat)]).getD j pnD = _
    rw [plr_getD_snoc, hlen]
    by_cases h : j < n
    · rw [if_pos h]; unfold plrMN; rw [psk_getD_range _ _ _ h]
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
      · rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega : ¬ j + 1 = 0), if_neg (by omega : ¬ j + 1 = 2 * L)]
    · have : j = n := by omega
      subst this
      rw [if_neg h, if_pos rfl, if_neg (by omega), if_neg (by omega : ¬ j + 1 = 0), if_pos (by omega : j + 1 = 2 * L)]; simp

theorem plr_trunkR0 (L : Nat) : plrMR 0 (2 * L) = pskTR L := by
  unfold plrMR pskTR
  apply List.map_congr_left; intro i _; simp

theorem plr_trunkR1 (L n : Nat) (hL : 1 + n = 2 * L) :
    ((Rep.F, Rep.V) : Rep × Rep) :: plrMR 1 n = pskTR L := by
  apply plr_ext _ _ prD (by simp [plrMR, pskTR]; omega)
  intro i hi
  have hi' : i < 2 * L := by simp [plrMR] at hi; omega
  unfold pskTR; rw [psk_getD_range _ _ _ hi']
  cases i with
  | zero => rfl
  | succ j =>
    show (plrMR 1 n).getD j prD = _
    unfold plrMR; rw [psk_getD_range _ _ _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one j with h2 | h2
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_pos (by omega), if_pos (by omega)]

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))
variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j)
  (hf : ffB s = true) (hR : Realizes s fs c)
include D hfs hff hb hsurj hf hR

/-- **A path member whose run enters the plateau through a listed prefix is a `c = 6` chain.** -/
theorem plr_main (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) (hk : 2 ≤ k)
    (hnodt : ∀ a, a + 1 < k →
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none)
    (hgood : ∀ a < k, armGood.contains (C.armRun a) = true)
    (hpl : ∃ a, a < k ∧ armIsPlat (C.armRun a) = true ∧ armPref.contains (C.armPre a) = true) :
    ∃ L a b, fa_cOK L a b ∧ Realizes (fa_skC L a b) fs c := by
  obtain ⟨a0, ha0, hp0, hpref⟩ := hpl
  have hpm : C.armPre a0 ∈ armPref := by simpa using hpref
  obtain ⟨w, hw, hwok⟩ := List.any_eq_true.mp (List.all_eq_true.mp plrPref_ok _ hpm)
  obtain ⟨Ar, rAr, jA, q, a, sl, tl, fll⟩ := w
  simp only [plrPOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpN, hpR⟩, hlastK⟩, hplen⟩, hq⟩, hArlen⟩, hrAr⟩, hnoso⟩, hrootA⟩, hcertA⟩, hsl0⟩, ha⟩, hjA⟩, hflA⟩ := hwok
  -- the maximal plateau stretch
  obtain ⟨n, -, hPn, hmin⟩ := arm_first
    (P := fun m => ¬ (a0 + m + 1 < k ∧ armIsPlat (C.armRun (a0 + m + 1)) = true)) k
    (by intro h; omega)
  have hplat : ∀ i, i ≤ n → a0 + i < k ∧ armIsPlat (C.armRun (a0 + i)) = true := by
    intro i hi
    cases i with
    | zero => exact ⟨ha0, hp0⟩
    | succ j => exact Classical.not_not.mp (hmin j (by omega))
  obtain ⟨ha1, hp1⟩ := hplat n (Nat.le_refl _)
  have hchk1 := plr_chk hp1
  unfold plrChk at hchk1
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hchk1
  obtain ⟨hnacc, htr1⟩ := hchk1
  have ha1k : a0 + n + 1 < k := by
    apply Classical.byContradiction; intro h
    have e : k - 1 = a0 + n := by omega
    have hacc := C.armRun_acc D hfs hff hb hsurj hf hR hk
    rw [e, hnacc] at hacc; cases hacc
  have hnp : armIsPlat (C.armRun (a0 + n + 1)) = false := by
    cases h : armIsPlat (C.armRun (a0 + n + 1))
    · rfl
    · exact absurd ⟨ha1k, h⟩ hPn
  have hm1 := C.plr_trans D hfs hff hb hsurj hf hR hlab hnodt ha1k
  have h1 := htr1 _ hm1
  simp only [hgood _ ha1k, hnp, Bool.not_true, Bool.false_or, Bool.false_eq_true, if_false,
    Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨hK1, hF1⟩, hrb⟩, hb2r⟩, hdfs⟩ := h1
  have hcov := C.plr_dfs D hfs hff hb hsurj hf hR hlab hk hnodt
    (good := (armGood.contains ·)) hgood ha1k hdfs
  unfold plrCov at hcov
  obtain ⟨v, hv, hvm⟩ := List.any_eq_true.mp hcov
  have hvok := List.all_eq_true.mp plrSuf_ok v hv
  obtain ⟨jB, B, rB, b, slB, tlB, fllB⟩ := v
  simp only [Bool.and_eq_true, beq_iff_eq] at hvm
  obtain ⟨⟨hjB, hBN⟩, hBR⟩ := hvm
  simp only [plrSOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvok
  obtain ⟨⟨⟨⟨⟨⟨hBlen, hrootB⟩, hcertB⟩, hslB0⟩, hb'⟩, hjB'⟩, hflB⟩ := hvok
  -- the plateau letters
  have hstep : ∀ i, i < n → C.armLet (a0 + i) = (C.armRun (a0 + i),
      (plrLab (C.armRun (a0 + i)).K).1, (plrLab (C.armRun (a0 + i)).K).2.1,
      (plrLab (C.armRun (a0 + i)).K).2.2) := by
    intro i hi
    obtain ⟨hik, hpi⟩ := hplat i (by omega)
    obtain ⟨hik', hpi'⟩ := hplat (i + 1) (by omega)
    have hc := plr_chk hpi
    unfold plrChk at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
    have hm := C.plr_trans D hfs hff hb hsurj hf hR hlab hnodt (a := a0 + i) hik'
    have h := hc.2 _ hm
    have hg : armGood.contains (C.armRun (a0 + i + 1)) = true := hgood _ hik'
    have hpi2 : armIsPlat (C.armRun (a0 + i + 1)) = true := hpi'
    simp only [hg, hpi2, Bool.not_true, Bool.false_or, if_true, beq_iff_eq] at h
    show (C.armRun (a0 + i), (C.Rp (a0 + i) (a0 + i), C.K (a0 + i + 1),
      C.Rp (a0 + i) (a0 + i + 1))) = _
    rw [h]
  have hq' : q = 0 ∨ q = 1 := by omega
  have hkind : ∀ i, i ≤ n → (C.armRun (a0 + i)).K =
      if (q + i) % 2 = 0 then .fac (.C 3) else .fac (.D 4) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [C.armPre_len, C.armPre_get (a := a0) (b := a0 - 1) (by rw [C.armPre_len] at hplen; omega)]
        at hlastK
      have e : a0 - 1 + 1 = a0 := by rw [C.armPre_len] at hplen; omega
      simp only [e] at hlastK
      rw [C.armRun_K, Nat.add_zero, hlastK]
      rcases hq' with h | h <;> subst h <;> rfl
    | succ i ih =>
      intro hi
      have e := congrArg (fun l : ArmL => l.2.2.1) (hstep i (by omega))
      simp only [armLet] at e
      rw [C.armRun_K, show a0 + (i + 1) = a0 + i + 1 by omega, e, ih (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (q + i) with h2 | h2
      · rw [if_pos h2, if_neg (by omega)]; rfl
      · rw [if_neg (by omega), if_pos (by omega)]; rfl
  have hlet : ∀ i, i < n → plrN (C.armLet (a0 + i)) =
        (if (q + i) % 2 = 0 then (.fac (.C 3), 0) else (.fac (.D 4), 0)) ∧
      plrR (C.armLet (a0 + i)) = (if (q + i) % 2 = 0 then (.F, .V) else (.V, .F)) := by
    intro i hi
    rw [hstep i hi]
    have hmem := plr_isPlat (hplat i (by omega)).2
    have hall := List.all_eq_true.mp plr_platLet _ hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    rw [hall.1.1.1, hall.1.1.2, hkind i (by omega)]
    constructor <;> split <;> simp
  have hmidN : (C.armSeg a0 n).map plrN = plrMN q n := by
    unfold armSeg plrMN; rw [List.map_map]
    apply List.map_congr_left; intro i hi
    exact (hlet i (List.mem_range.mp hi)).1
  have hmidR : (C.armSeg a0 n).map plrR = plrMR q n := by
    unfold armSeg plrMR; rw [List.map_map]
    apply List.map_congr_left; intro i hi
    exact (hlet i (List.mem_range.mp hi)).2
  -- the exit letter
  have hR8 : (C.armRun (a0 + n)).R = 8 := by
    have hall := List.all_eq_true.mp plr_platLet _ (plr_isPlat hp1)
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    have := hall.2
    rw [if_pos hK1] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have hexN : plrN (C.armLet (a0 + n)) = (.fac (.C 3), plrRb jB) := by
    show (aff_b2k (C.armRun (a0 + n)).K, (C.armRun (a0 + n)).R -
      ell (C.armRun (a0 + n)).K (C.Rp (a0 + n) (a0 + n)) *
        dim (C.K (a0 + n + 1)) (C.Rp (a0 + n) (a0 + n + 1))) = _
    rw [hR8, hrb, hjB, hK1]; rfl
  have hexR : plrR (C.armLet (a0 + n)) = (.F, jB) := by
    show (aff_b2r (C.armRun (a0 + n)).K (C.Rp (a0 + n) (a0 + n)),
      aff_b2r (C.K (a0 + n + 1)) (C.Rp (a0 + n) (a0 + n + 1))) = _
    rw [hb2r, hK1, hF1, hjB]; rfl
  -- the word
  have hkm : k - 1 = a0 + (n + 1) + (k - 1 - (a0 + n + 1)) := by omega
  have hW : C.armPre (k - 1) = C.armPre a0 ++ (C.armSeg a0 n ++ (C.armLet (a0 + n) ::
      C.armSeg (a0 + n + 1) (k - 1 - (a0 + n + 1)))) := by
    conv => lhs; rw [hkm]
    rw [C.armPre_seg, C.armPre_seg, C.armSeg_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have hWN : (C.armPre (k - 1)).map plrN ++ [(aff_b2k (C.armRun (k - 1)).K, (C.armRun (k - 1)).R)] =
      (C.armPre a0).map plrN ++ (plrMN q n ++ ((.fac (.C 3), plrRb jB) :: B)) := by
    rw [hW, hBN]
    simp only [List.map_append, List.map_cons, hmidN, hexN, List.append_assoc, List.cons_append]
  have hWR : (C.armPre (k - 1)).map plrR =
      (C.armPre a0).map plrR ++ (plrMR q n ++ ((.F, jB) :: rB)) := by
    rw [hW, hBR]
    simp only [List.map_append, List.map_cons, hmidR, hexR]
  have hpar : (q + n) % 2 = 0 := by
    have := hkind n (Nat.le_refl _)
    rw [hK1] at this
    apply Classical.byContradiction; intro h
    rw [if_neg h] at this; cases this
  obtain ⟨L, hL⟩ : ∃ L, q + n = 2 * L := ⟨(q + n) / 2, by omega⟩
  have hreal0 : Realizes (pSk ((C.armPre (k - 1)).map plrN ++
      [(aff_b2k (C.armRun (k - 1)).K, (C.armRun (k - 1)).R)]) ((C.armPre (k - 1)).map plrR)) fs c := by
    obtain ⟨σ, τ, fl, hmap⟩ := C.arm_skmap D hfs hff hsurj
    have h := aff_realizes_b2c2 (N2.Catalogue.realizes_map hmap hR)
    rw [← C.armWSk_run D hfs hff hb hsurj hf hR hk, plr_word (C.plr_chain (k - 1))] at h
    exact h
  have hreal1 : Realizes (pSk (Ar ++ pskTW L q (plrRb jB) ++ B)
      ((rAr ++ (jA, .F) :: pskTR L) ++ (.F, jB) :: rB)) fs c := by
    rw [hWN, hWR, hpN, hpR] at hreal0
    rcases hq' with h | h
    · subst h
      have hn : n = 2 * L := by omega
      subst hn
      rw [← plr_trunkN0, ← plr_trunkR0]
      simpa [List.append_assoc] using hreal0
    · subst h
      rw [← plr_trunkN1 L n _ hL, ← plr_trunkR1 L n hL]
      simpa [List.append_assoc] using hreal0
  have HA := aff_skB_sound hcertA
  have HB := aff_skB_sound hcertB
  obtain ⟨σ, τ, fl, HM⟩ := plw_main jA jB L q (plrRb jB) hArlen hrAr (plrNoSoB_sound hnoso)
    hrootA HA hsl0 hBlen hrootB HB hslB0
  have hreal2 := N2.Catalogue.realizes_map HM hreal1
  have hAl : (faCE a).1.nodes.length = Ar.length := by
    rw [HA.len, psk_len]; simp
  have hTl : (faTrunk6 L q (plrRb jB)).nodes.length = 2 * L + 1 := by simp [faTrunk6]
  have efa : fa_skC L a b = faAtt (faAtt (faTrunk6 L q (plrRb jB)) (faCE a).1
      ⟨2 * L + 1, 0, jA, .F, true⟩) (faCE b).1 ⟨Ar.length + 2 * L + 1, 2 * L, jB, .F, true⟩ := by
    unfold fa_skC
    simp only [hflA, hflB, hjA, hjB']
    have hAl' : (faAtt (faTrunk6 L q (plrRb jB)) (faCE a).1
        ⟨(faTrunk6 L q (plrRb jB)).nodes.length, 0, jA, .F, true⟩).nodes.length =
        Ar.length + 2 * L + 1 := by
      show ((faTrunk6 L q (plrRb jB)).nodes ++ (faCE a).1.nodes).length = _
      rw [List.length_append, hTl, hAl]; omega
    rw [hAl', hTl]
  rw [← efa] at hreal2
  refine ⟨L, a, b, ⟨ha, hb', fun hL0 => ?_⟩, hreal2⟩
  rintro ⟨h1, -⟩
  rw [h1] at hflA
  have : q = 1 := by simpa using hflA.symm
  omega

end TreeCtx

end N2.HU
