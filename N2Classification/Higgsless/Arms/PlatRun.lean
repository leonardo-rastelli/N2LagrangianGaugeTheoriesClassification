import N2Classification.Higgsless.Arms.PlatWord
import N2Classification.Higgsless.Arms.ChkDfs

/-!
# Runs through the plateau (`plr_`)

* `plr_word`: the normalised (`SO(5) = USp(4)`) canonical skeleton of a walk is the path
  skeleton of its projected letters;
* `armDfsW`: a walk check with a word-level covering test, and its soundness along a run
  (`plr_dfs`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The normalised node of a letter. -/
def plrN (l : ArmL) : Kind × Nat := (aff_b2k l.1.K, l.1.R - ell l.1.K l.2.1 * dim l.2.2.1 l.2.2.2)
/-- The normalised irreps of a letter. -/
def plrR (l : ArmL) : Rep × Rep := (aff_b2r l.1.K l.2.1, aff_b2r l.2.2.1 l.2.2.2)

/-- The next kind of every letter is the kind of the next state. -/
def plrChain (pre : List ArmL) (st : ArmSt) : Prop :=
  ∀ e < pre.length, (pre.getD e armLd).2.2.1 =
    if e + 1 < pre.length then (pre.getD (e + 1) armLd).1.K else st.K

theorem armSk_congr {k : Nat} {K K' : Nat → Kind} {res res' : Nat → Nat} {r r' : Nat → Rep × Rep}
    (hK : ∀ a < k, K a = K' a) (hres : ∀ a < k, res a = res' a) (hr : ∀ e, e + 1 < k → r e = r' e) :
    armSk k K res r = armSk k K' res' r' := by
  unfold armSk
  congr 1
  · apply List.map_congr_left
    intro a ha; have := List.mem_range.mp ha
    rw [hK a this, hres a this]
  · apply List.map_congr_left
    intro e he; have := List.mem_range.mp he
    rw [hK e (by omega), hr e (by omega)]

theorem plr_getD_snoc {α : Type} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  by_cases h : i < l.length
  · rw [if_pos h, sko_getD_lt _ _ _ h]
  · rw [if_neg h]
    have : i = l.length + (i - l.length) := by omega
    rw [this, sko_getD_ge]
    by_cases h2 : i = l.length
    · simp [h2]
    · have : i - l.length = (i - l.length - 1) + 1 := by omega
      rw [if_neg (by omega), this]; rfl

/-- **The normalised skeleton of a walk.** -/
theorem plr_word {pre : List ArmL} {st : ArmSt} (hc : plrChain pre st) :
    aff_b2c2 (armWSk pre st) =
      pSk (pre.map plrN ++ [(aff_b2k st.K, st.R)]) (pre.map plrR) := by
  let uN : ArmL → Kind × Nat := fun l => (l.1.K, l.1.R - ell l.1.K l.2.1 * dim l.2.2.1 l.2.2.2)
  let uR : ArmL → Rep × Rep := fun l => (l.2.1, l.2.2.2)
  have hlen : (pre.map uN ++ [(st.K, st.R)]).length = pre.length + 1 := by simp
  have hN : ∀ a, (pre.map uN ++ [(st.K, st.R)]).getD a pnD =
      if a < pre.length then uN (pre.getD a armLd) else if a = pre.length then (st.K, st.R)
        else pnD := by
    intro a
    rw [plr_getD_snoc, List.length_map]
    by_cases h : a < pre.length
    · rw [if_pos h, if_pos h, psk_getD_map _ _ armLd _ h]
    · rw [if_neg h, if_neg h]
  have h1 : armWSk pre st = pSk (pre.map uN ++ [(st.K, st.R)]) (pre.map uR) := by
    unfold armWSk pSk
    rw [hlen]
    apply armSk_congr
    · intro a ha
      rw [hN a]
      by_cases h : a < pre.length
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_pos (by omega)]
    · intro a ha
      rw [hN a]
      by_cases h : a < pre.length
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_pos (by omega)]
    · intro e he
      rw [psk_getD_map _ _ armLd _ (by omega)]
  rw [h1, psk_b2c2]
  congr 1
  · rw [List.map_append, List.map_map]; rfl
  · unfold pskB2R
    rw [hlen, Nat.add_sub_cancel]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < pre.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    have hci := hc i hi
    have g : pre[i] = pre.getD i armLd := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hN i, hN (i + 1), if_pos hi, psk_getD_map _ _ armLd _ hi, g]
    unfold plrR
    congr 2
    by_cases h : i + 1 < pre.length
    · rw [if_pos h]; rw [if_pos h] at hci; exact hci.symm
    · rw [if_neg h, if_pos (by omega)]; rw [if_neg h] at hci; exact hci.symm

/-! ## A walk check with a word-level test -/

/-- All walks from `st` through `good` states avoid the `plat` states, end within the fuel, and
their accepting states pass `cov`. -/
def armDfsW (good plat : ArmSt → Bool) (cov : List ArmL → ArmSt → Bool) :
    Nat → List ArmL → ArmSt → Bool
  | 0, pre, st => (!arm_acc st || cov pre st) && (arm_trans 21 st).all fun tr =>
      match tr.2.2.2 with
      | none => true
      | some t => !good t
  | f + 1, pre, st => (!arm_acc st || cov pre st) && (arm_trans 21 st).all fun tr =>
      match tr.2.2.2 with
      | none => true
      | some t => !good t ||
          (!plat t && armDfsW good plat cov f (pre ++ [(st, tr.1, tr.2.1, tr.2.2.1)]) t)

theorem armDfsW_acc {good plat : ArmSt → Bool} {cov : List ArmL → ArmSt → Bool} {f : Nat}
    {pre : List ArmL} {st : ArmSt} (h : armDfsW good plat cov f pre st = true)
    (ha : arm_acc st = true) : cov pre st = true := by
  cases f <;> simp only [armDfsW, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h <;>
    rcases h.1 with h1 | h1
  · rw [ha] at h1; cases h1
  · exact h1
  · rw [ha] at h1; cases h1
  · exact h1

theorem armDfsW_step {good plat : ArmSt → Bool} {cov : List ArmL → ArmSt → Bool} {f : Nat}
    {pre : List ArmL} {st t : ArmSt} {iu : Rep} {K' : Kind} {iv : Rep}
    (h : armDfsW good plat cov f pre st = true)
    (hm : (iu, K', iv, some t) ∈ arm_trans 21 st) (hg : good t = true) :
    ∃ f', f = f' + 1 ∧ plat t = false ∧
      armDfsW good plat cov f' (pre ++ [(st, iu, K', iv)]) t = true := by
  cases f with
  | zero =>
    simp only [armDfsW, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 _ hm
    simp only [Bool.not_eq_true'] at this
    rw [hg] at this; cases this
  | succ f =>
    simp only [armDfsW, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 _ hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at this
    rcases this with h1 | ⟨h1, h2⟩
    · rw [hg] at h1; cases h1
    · exact ⟨f, rfl, h1, h2⟩

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))

/-- The letter at the vertex `b`. -/
def armLet (b : Nat) : ArmL := (C.armRun b, C.Rp b b, C.K (b + 1), C.Rp b (b + 1))

/-- The letters `a, …, a + n − 1`. -/
def armSeg (a n : Nat) : List ArmL := (List.range n).map fun i => C.armLet (a + i)

theorem armSeg_len (a n : Nat) : (C.armSeg a n).length = n := by simp [armSeg]

theorem armSeg_succ (a n : Nat) : C.armSeg a (n + 1) = C.armSeg a n ++ [C.armLet (a + n)] := by
  unfold armSeg; rw [List.range_succ, List.map_append]; rfl

theorem armPre_eq_seg (a : Nat) : C.armPre a = C.armSeg 0 a := by
  unfold armPre armSeg armLet
  apply List.map_congr_left; intro b _; simp

theorem armSeg_add (a n m : Nat) : C.armSeg a (n + m) = C.armSeg a n ++ C.armSeg (a + n) m := by
  unfold armSeg
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left; intro i _; simp [Nat.add_assoc]

theorem armPre_seg (a n : Nat) : C.armPre (a + n) = C.armPre a ++ C.armSeg a n := by
  rw [armPre_eq_seg, armPre_eq_seg, armSeg_add, Nat.zero_add]

theorem armSeg_get (a : Nat) {n i : Nat} (h : i < n) :
    (C.armSeg a n).getD i armLd = C.armLet (a + i) := by
  unfold armSeg; exact psk_getD_range _ _ _ h

/-- The run is a chain. -/
theorem plr_chain (a : Nat) : plrChain (C.armPre a) (C.armRun a) := by
  intro e he
  rw [armPre_len] at he ⊢
  rw [C.armPre_get he]
  by_cases h : e + 1 < a
  · rw [if_pos h, C.armPre_get h]; exact (C.armRun_K (e + 1)).symm
  · rw [if_neg h, show a = e + 1 by omega]; exact (C.armRun_K (e + 1)).symm

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j)
  (hf : ffB s = true) (hR : Realizes s fs c)
include D hfs hff hb hsurj hf hR

/-- A transition of the run, with its target state. -/
theorem plr_trans (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21)
    (hnodt : ∀ a, a + 1 < k →
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none)
    {a : Nat} (ha : a + 1 < k) :
    (C.Rp a a, C.K (a + 1), C.Rp a (a + 1), some (C.armRun (a + 1))) ∈
      arm_trans 21 (C.armRun a) := by
  obtain ⟨t, ht⟩ : ∃ t, arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) =
      some t := by
    cases h : arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1))
    · exact absurd h (hnodt a ha)
    · exact ⟨_, rfl⟩
  have hrun := C.armRun_of_next ht
  have hmem := C.armRun_trans D hfs hff hb hsurj hf hR hlab ha
  rw [ht] at hmem
  rw [hrun]; exact hmem

/-- **Soundness of `armDfsW` along the run** from the vertex `a`. -/
theorem plr_dfs (hlab : ∀ a < k, aff_lab (C.K a) ≤ 21) (hk : 2 ≤ k)
    (hnodt : ∀ a, a + 1 < k →
      arm_next (C.armRun a) (C.Rp a a) (C.K (a + 1)) (C.Rp a (a + 1)) ≠ none)
    {good plat : ArmSt → Bool} {cov : List ArmL → ArmSt → Bool} {F : Nat}
    (hgood : ∀ a < k, good (C.armRun a) = true) {a : Nat} (ha : a < k)
    (hdfs : armDfsW good plat cov F [] (C.armRun a) = true) :
    cov (C.armSeg a (k - 1 - a)) (C.armRun (k - 1)) = true := by
  have key : ∀ j, a + j < k → ∃ f, armDfsW good plat cov f (C.armSeg a j) (C.armRun (a + j)) = true := by
    intro j
    induction j with
    | zero => intro _; exact ⟨F, hdfs⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hf'⟩ := ih (by omega)
      have hm := C.plr_trans D hfs hff hb hsurj hf hR hlab hnodt (a := a + j) (by omega)
      obtain ⟨f', -, -, h2⟩ := armDfsW_step hf' hm (hgood _ (by omega))
      exact ⟨f', by rw [armSeg_succ]; exact h2⟩
  obtain ⟨f, hf'⟩ := key (k - 1 - a) (by omega)
  rw [show a + (k - 1 - a) = k - 1 by omega] at hf'
  exact armDfsW_acc hf' (C.armRun_acc D hfs hff hb hsurj hf hR hk)

end TreeCtx

end N2.HU
