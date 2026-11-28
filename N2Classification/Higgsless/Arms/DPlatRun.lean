import N2Classification.Higgsless.Arms.SegRunG
import N2Classification.Higgsless.Arms.PlatRun

/-!
# Restarting the run along a segment (`seg_`)

* `run_add`, `letter_add`, `nxt_add`: the run from `o` after `a` steps is the run from `o + a`
  started in the state reached;
* `restart_R`: the restarted run satisfies the start conditions of `Arms/SegRunG.lean`;
* `grun_dfsW`: soundness of the word-level walk check `armDfsW` along a run;
* `grun_chain`: the letters of a run form a chain (`plrChain`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)

theorem run_add (o a : Nat) (st0 : ArmSt) :
    ∀ m, T.run (o + a) (T.run o st0 a) m = T.run o st0 (a + m)
  | 0 => rfl
  | m + 1 => by
    show (arm_next (T.run (o + a) (T.run o st0 a) m) (C.Rp (T.ae (o + a + m)) (T.av (o + a + m)))
      (C.K (T.av (o + a + m + 1))) (C.Rp (T.ae (o + a + m)) (T.av (o + a + m + 1)))).getD
      ⟨C.K (T.av (o + a + m + 1)), budget (C.K (T.av (o + a + m + 1))) -
        ell (C.K (T.av (o + a + m + 1))) (C.Rp (T.ae (o + a + m)) (T.av (o + a + m + 1))) *
        dim (T.run (o + a) (T.run o st0 a) m).K (C.Rp (T.ae (o + a + m)) (T.av (o + a + m))),
        some (C.Rp (T.ae (o + a + m)) (T.av (o + a + m + 1))),
        aff_isSo4 (T.run (o + a) (T.run o st0 a) m).K, true⟩ = T.run o st0 (a + m + 1)
    rw [run_add o a st0 m, Nat.add_assoc o a m]
    rfl

theorem letter_add (o a : Nat) (st0 : ArmSt) (m : Nat) :
    T.letter (o + a) (T.run o st0 a) m = T.letter o st0 (a + m) := by
  unfold letter
  rw [T.run_add, Nat.add_assoc]

theorem nxt_add (o a : Nat) (st0 : ArmSt) (m : Nat) :
    T.nxt (o + a) (T.run o st0 a) m = T.nxt o st0 (a + m) := by
  unfold nxt
  rw [T.run_add, Nat.add_assoc]

variable {o : Nat} {st0 : ArmSt}
  (h0K : st0.K = C.K (T.av o))
  (h0R : st0.R = C.gres (T.av o) + C.Cn (T.ae o) (T.av o))

include h0K h0R in
/-- The restarted run satisfies the start conditions. -/
theorem restart_R {a : Nat} (ha : o + a < n) :
    (T.run o st0 a).K = C.K (T.av (o + a)) ∧
    (T.run o st0 a).R = C.gres (T.av (o + a)) + C.Cn (T.ae (o + a)) (T.av (o + a)) := by
  obtain ⟨h1, h2⟩ := T.gres' h0K h0R (t := a) ha
  rw [← C.aff_cn (T.he (o + a) ha) (T.ends (o + a) ha)] at h1 h2
  exact ⟨T.run_K h0K a, by omega⟩

include h0K in
/-- The letters of a run form a chain. -/
theorem grun_chain (t : Nat) : plrChain (T.pre o st0 t) (T.run o st0 t) := by
  intro e he
  rw [T.pre_len] at he ⊢
  have hg : ∀ i, i < t → (T.pre o st0 t).getD i armLd = T.letter o st0 i := fun i hi => by
    unfold pre
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
  rw [hg e he]
  show C.K (T.av (o + e + 1)) = _
  by_cases h : e + 1 < t
  · rw [if_pos h, hg _ h]
    show _ = (T.run o st0 (e + 1)).K
    rw [T.run_K h0K (e + 1)]; rfl
  · rw [if_neg h, show t = e + 1 by omega, T.run_K h0K (e + 1)]; rfl

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
  (hf : ffB s = true) (hR : Realizes s fs c)

include h0K h0R D hfs hff hb hf hR in
/-- **Soundness of `armDfsW` along a run.** -/
theorem grun_dfsW (hon : o < n) (hlab : ∀ a, o < a → a ≤ n → aff_lab (C.K (T.av a)) ≤ 21)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n)))
    (hno : ∀ t, o + t < n → T.nxt o st0 t ≠ none)
    {good plat : ArmSt → Bool} {cov : List ArmL → ArmSt → Bool} {F : Nat}
    (hgood : ∀ t, o + t ≤ n → good (T.run o st0 t) = true)
    (hdfs : armDfsW good plat cov F [] st0 = true) :
    cov (T.pre o st0 (n - o)) (T.run o st0 (n - o)) = true := by
  have key : ∀ j, o + j ≤ n →
      ∃ f, armDfsW good plat cov f (T.pre o st0 j) (T.run o st0 j) = true := by
    intro j
    induction j with
    | zero => intro _; exact ⟨F, hdfs⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, hf'⟩ := ih (by omega)
      have hm := T.grun_step hon h0K h0R D hfs hff hb hf hR hlab hno (t := j) (by omega)
      obtain ⟨f', -, -, h2⟩ := armDfsW_step hf' hm (hgood _ hj)
      exact ⟨f', by rw [T.pre_succ]; exact h2⟩
  obtain ⟨f, hf'⟩ := key (n - o) (by omega)
  exact armDfsW_acc hf' (T.grun_acc hon h0K hfs hff hb hf hR (t := n - o) (by omega) hN)

end ArmSeg

end N2.HU
