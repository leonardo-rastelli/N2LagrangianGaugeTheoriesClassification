import N2Classification.Higgsless.Classify.Res
import N2Classification.Higgsless.Cover.NhCount
import N2Classification.Semisimple.MultiLarge

/-!
# `n_h` with the large-rank leaves (`cl_`)

`mecNH2` (`Cover/NhCount.lean`) counts a forced local `½□` only where a table applies
(`tk_leafOK`, `USp(2n)` with `n ≤ 10`).  At `USp(2n)`, `n ≥ 11`, a residual `1` is exactly one
local `½□` (`cl_pr_C`), of dimension `2n` (`cl_bigLeaf_le`).  `clNH2` adds these, `clGT` is the
corresponding test (`cl_not_nmh_of`: no realisation satisfies `NoMoreHypers`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The forced large-rank leaf at node `i`. -/
def clBigLeafD (s : Skeleton) (i : Nat) : Nat :=
  match kindAt s i with
  | .fac (.C n) => if 11 ≤ n ∧ (s.nodes.getD i dfltNode).residual = 1 then 2 * n else 0
  | _ => 0

def clNodeD (s : Skeleton) (i : Nat) : Nat := max (mecNodeD s i) (clBigLeafD s i)

def clNH2 (s : Skeleton) : Nat :=
  lsum (s.edges.map (mecEdgeD s)) + lsum ((List.range s.nodes.length).map (clNodeD s))

def clGT (t : Skeleton) : Bool := allHalfB t && decide (2 * mecNV t < clNH2 t)

section Node
variable {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
  (hff : FlavorFree fs c) (D : RealData s fs c)

include hfs hff in
theorem cl_bigLeaf_le (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) :
    clBigLeafD s i ≤ lsum ((mecLoc D i).map fun h => mulH h * hdim (gaugeOf fs) h) := by
  unfold clBigLeafD
  split
  · next n hk =>
    split
    · next hc =>
      obtain ⟨hn, hr1⟩ := hc
      have hmem : D.φ i ∈ nodeFacs s D.φ D.ψ i := self_mem_nodeFacs i
      have ha : D.φ i < fs.length := D.φ_lt hi
      have hK := D.kind i hi _ hmem
      have hres := hD i hi _ hmem
      rw [hr1, Nat.one_mul, hk] at hres
      rw [hk] at hK
      have hf : fs.getD (D.φ i) .G2 = .C n := by
        rcases hK.2 with h | ⟨h, _⟩
        · exact h
        · injection h with h; omega
      rw [hf] at hres
      have hT : 0 < (Factor.C n).data.target :=
        target_pos (show (Factor.C n).Adm by simp only [Factor.Adm]; omega)
      have hbud : budget (.fac (.C n)) = 4 * n + 4 := rfl
      rw [hbud] at hres
      have hdC : (Factor.C n).data = C n := rfl
      rw [hdC] at hres hT
      generalize hTd : (C n).target = T at hres hT
      have hpos : 0 < lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i))) := by
        rcases Nat.eq_zero_or_pos (lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i)))) with h0 | h0
        · rw [h0, Nat.mul_zero] at hres; omega
        · exact h0
      obtain ⟨h, hm, hc⟩ := tk_lsum_pos hpos
      obtain ⟨hv, a', hl'⟩ := D.loc h hm
      have hl : LocalAt (gaugeOf fs) h (D.φ i) := by
        by_cases he : a' = D.φ i
        · rw [← he]; exact hl'
        · have := contribAt_trivial _ _ _ (hl'.2.2 _ (by rw [len_gaugeOf]; exact ha) (Ne.symm he))
          omega
      have hh : h.half = true := hff.1 h (D.mem_c_of_Lc hm)
      have hcon := contrib_local_half hfs hl hh
      have hfac : fac (gaugeOf fs) (D.φ i) = (C n) := by
        rw [fac_gaugeOf fs ha, hf]; rfl
      rw [hfac] at hcon
      have hle := tk_le_lsum (f := contribAt (gaugeOf fs) (D.φ i)) hm
      rw [hcon] at hle
      have hind : (C n).ind (wAt h (D.φ i)) ≤ (C n).target := by
        rw [hTd]
        have : (4 * n + 4) * (C n).ind (wAt h (D.φ i)) ≤ T := by
          rw [← hres]; exact Nat.mul_le_mul_left _ hle
        have : 1 * (C n).ind (wAt h (D.φ i)) ≤ (4 * n + 4) * (C n).ind (wAt h (D.φ i)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hlen : (wAt h (D.φ i)).length = n := by
        have := hv.2.1 (D.φ i) (by rw [len_gaugeOf]; exact ha); rw [hfac] at this
        rw [this]; exact rank_C n
      have hne : wAt h (D.φ i) ≠ (C n).zeroW := by
        have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
      have hpr : (C n).pseudoreal (wAt h (D.φ i)) = true := by
        obtain ⟨_, hodd⟩ := hv.2.2.2 hh
        unfold numPseudo at hodd
        rw [ssum_single (j := D.φ i) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
          have := hl.2.2 b hb hba
          unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
        revert hodd; cases (C n).pseudoreal (wAt h (D.φ i)) <;> simp
      have hw := cl_pr_C hn hlen hne hpr hind
      have hin : h ∈ mecLoc D i := List.mem_filter.mpr ⟨hm, (mecP_iff D).mpr hl⟩
      refine Nat.le_trans ?_ (tk_le_lsum (f := fun h => mulH h * hdim (gaugeOf fs) h) hin)
      show 2 * n ≤ mulH h * hdim (gaugeOf fs) h
      rw [mec_G_local hfs hff D hm hl, hfac, hw]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [dim_C_first]; omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

include hfs hff in
theorem cl_nodeD_le (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) :
    clNodeD s i ≤ lsum ((mecLoc D i).map fun h => mulH h * hdim (gaugeOf fs) h) :=
  Nat.max_le.mpr ⟨mec_nodeD_le hfs hff D hD hi, cl_bigLeaf_le hfs hff D hD hi⟩

end Node

theorem cl_nH2_ge {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes s fs c) (hhalf : ∀ e ∈ s.edges, e.half = true) :
    clNH2 s ≤ nH2 fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let G : SHyper → Nat := fun h => mulH h * hdim (gaugeOf fs) h
  have hsplit : nH2 fs c = lsum ((D.R.flatMap Prod.snd).map G) + lsum (D.Lc.map G) := by
    unfold nH2
    rw [Quiver.lsum_perm (D.hc.map G), List.map_append, Quiver.lsum_append]
  rw [hsplit, mec_allHalf_R hfs hff D hhalf]
  unfold clNH2
  refine Nat.add_le_add_left ?_ _
  refine Nat.le_trans ?_ (mec_disj_sum G (mecP D) s.nodes.length D.Lc ?_)
  · have := mec_lsum_mul_le (clNodeD s) (fun i => lsum ((mecLoc D i).map G)) 1 1
      (List.range s.nodes.length) (fun i hi => by
        rw [Nat.one_mul, Nat.one_mul]; exact cl_nodeD_le hfs hff D hD (List.mem_range.mp hi))
    rw [Nat.one_mul, Nat.one_mul] at this
    exact this
  · intro h _ i hi j hj pi pj
    have li : LocalAt (gaugeOf fs) h (D.φ i) := (mecP_iff D).mp pi
    have lj : LocalAt (gaugeOf fs) h (D.φ j) := (mecP_iff D).mp pj
    refine D.φ_inj hi hj (Classical.byContradiction fun hne => ?_)
    exact li.2.1 (lj.2.2 _ li.1 hne)

theorem cl_not_nmh_of {t : Skeleton} (ht : clGT t = true) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes t fs c) :
    ¬ NoMoreHypers fs c := by
  unfold clGT allHalfB at ht
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  obtain ⟨D⟩ := realData_of hR
  unfold NoMoreHypers
  rw [mec_nV_eq D]
  have := cl_nH2_ge hfs hff hR ht.1
  omega

end N2.HU
