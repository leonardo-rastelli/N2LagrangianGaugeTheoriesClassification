import N2Classification.Higgsless.Residual
import N2Classification.Families.USp
import N2Classification.Families.SOodd
import N2Classification.Families.SOeven
import N2Classification.Families.USpAdj
import N2Classification.Families.SOAdj
import N2Classification.Higgsless.Cover.ADEDt0
import N2Classification.Semisimple.FinalSOUSp

/-!
# Local matter at large rank (`cl_`)

In a flavor-free realisation, the residual of a node of kind
* `USp(2n)`, `n ≥ 11`, is `0` or `1` (at most one local `½□`);
* `SO(N)`, `N ≥ 22` (`B n`, `D n`, `n ≥ 11`), is `0`.

Proof: a local half-hyper at the node contributes the index of its weight, which is at most the
target (`residual ≤ budget`); by `forb_USp`, `forb_B`, `forb_D` the weight is `□`, `Λ²`, the
adjoint (`USp`), the vector or `Λ²` (`SO`), and only `□` of `USp` is pseudoreal.  Distinct local
half-hypers have distinct weights (`local_eq`), so there is at most one `½□`, of index
`target / (4n + 4)`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- **Pseudoreal weights of index `≤ target` at large rank**: only `□` of `USp(2n)`. -/
theorem cl_pr_C {n : Nat} (hn : 11 ≤ n) {w : List Nat} (hlen : w.length = n)
    (hne : w ≠ (C n).zeroW) (hpr : (C n).pseudoreal w = true) (hle : (C n).ind w ≤ (C n).target) :
    w = w1 n 0 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  by_cases hm : w ∈ uspW k
  · simp only [uspW, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact h
    · subst h; rw [pseudoreal_asymC] at hpr; cases hpr
    · subst h; rw [pseudoreal_adjC] at hpr; cases hpr
  · have := forb_USp k (by omega) w hlen hne hm; omega

theorem cl_pr_B {n : Nat} (hn : 11 ≤ n) {w : List Nat} (hlen : w.length = n)
    (hne : w ≠ (B n).zeroW) (hpr : (B n).pseudoreal w = true) (hle : (B n).ind w ≤ (B n).target) :
    False := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  by_cases hm : w ∈ soIrrepsW (j + 4)
  · simp only [soIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> subst h
    · rw [pseudoreal_B j 0 1 (by omega) (by omega)] at hpr; cases hpr
    · rw [pseudoreal_B j 1 1 (by omega) (by omega)] at hpr; cases hpr
  · have := forb_B j (by omega) w hlen hne hm
    unfold SimpleData.wt at this; rw [if_pos hpr] at this; omega

theorem cl_pr_D {n : Nat} (hn : 11 ≤ n) {w : List Nat} (hlen : w.length = n)
    (hne : w ≠ (D n).zeroW) (hpr : (D n).pseudoreal w = true) (hle : (D n).ind w ≤ (D n).target) :
    False := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 5 := ⟨n - 5, by omega⟩
  by_cases hm : w ∈ soIrrepsW (j + 5)
  · simp only [soIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> subst h
    · rw [pseudoreal_D j 0 1 (by omega) (by omega)] at hpr; cases hpr
    · rw [pseudoreal_D j 1 1 (by omega) (by omega)] at hpr; cases hpr
  · have := forb_D j (by omega) w hlen hne hm
    unfold SimpleData.wt at this; rw [if_pos hpr] at this; omega

/-- `target = (4n + 4) · ind □` for `USp(2n)`, `n ≥ 3`. -/
theorem cl_target_C {n : Nat} (hn : 3 ≤ n) : (C n).target = (4 * n + 4) * (C n).ind (w1 n 0 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [target_USp, ind_fundC]
  generalize ddC (k + 3) = U
  grind

/-- A list whose elements all equal `x` and which has no duplicates has length `≤ 1`. -/
theorem cl_nodup_const {α : Type} {x : α} : ∀ {l : List α}, l.Nodup → (∀ y ∈ l, y = x) →
    l = [] ∨ l = [x]
  | [], _, _ => Or.inl rfl
  | [y], _, h => Or.inr (by rw [h y (by simp)])
  | y :: z :: l, hnd, h => by
    have e1 := h y (by simp); have e2 := h z (by simp)
    subst e1; subst e2
    exact absurd (List.mem_cons_self) (List.nodup_cons.mp hnd).1

variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- **Local matter at large rank.** -/
theorem cl_res_large (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes s fs c) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) {i : Nat} (hi : i < s.nodes.length) :
    (∀ n, 11 ≤ n → kindAt s i = .fac (.C n) → (s.nodes.getD i dfltNode).residual ≤ 1) ∧
    (∀ n, 11 ≤ n → (kindAt s i = .fac (.B n) ∨ kindAt s i = .fac (.D n)) →
      (s.nodes.getD i dfltNode).residual = 0) := by
  classical
  have hle_b : (s.nodes.getD i dfltNode).residual ≤ budget (kindAt s i) := by
    have := HU.ade_budget_eq hb hi; omega
  obtain ⟨φ, ψ, hperm, hK, _, R, Lc, _, _, hc, hLc, hres⟩ := hR
  have hmemφ : φ i ∈ nodeFacs s φ ψ i := by unfold nodeFacs; split <;> simp
  have hKi := hK i hi (φ i) hmemφ
  have hres_i := hres i hi (φ i) hmemφ
  have ha : φ i < fs.length := by
    have : φ i ∈ facList s φ ψ := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hmemφ⟩
    exact List.mem_range.mp (hperm.mem_iff.mp this)
  have hfac : fac (gaugeOf fs) (φ i) = (fs.getD (φ i) .G2).data := fac_gaugeOf fs ha
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres_i hle_b ⊢
  -- the local hypers at `φ i`
  let F := contribAt (gaugeOf fs) (φ i)
  let L := Lc.filter fun h => decide (LocalAt (gaugeOf fs) h (φ i))
  have hsplit : lsum (Lc.map F) = lsum (L.map F) := by
    have hp := List.filter_append_perm (fun h => decide (LocalAt (gaugeOf fs) h (φ i))) Lc
    rw [← lsum_perm (hp.map F), List.map_append, lsum_append]
    have : lsum ((Lc.filter fun h => !decide (LocalAt (gaugeOf fs) h (φ i))).map F) = 0 := by
      apply lsum_zero_of
      intro h hm
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hm
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
      obtain ⟨_, a', ha'⟩ := hLc h hm
      have hne : φ i ≠ a' := fun e => hn (e ▸ ha')
      exact contribAt_trivial _ _ _ (ha'.2.2 _ (by rw [len_gaugeOf]; exact ha) hne)
    rw [this, Nat.add_zero]
  rw [hsplit] at hres_i
  have hnd : L.Nodup := by
    have h1 := (hc.nodup_iff).mp hff.2
    exact (List.Nodup.sublist (List.sublist_append_right _ _) h1).sublist List.filter_sublist
  have hmemc : ∀ h ∈ L, h ∈ c := fun h hm =>
    hc.mem_iff.mpr (List.mem_append_right _ (List.mem_filter.mp hm).1)
  have hloc : ∀ h ∈ L, Valid (gaugeOf fs) h ∧ LocalAt (gaugeOf fs) h (φ i) := fun h hm =>
    ⟨(hLc h (List.mem_filter.mp hm).1).1, by simpa using (List.mem_filter.mp hm).2⟩
  have hhalf : ∀ h ∈ L, h.half = true := fun h hm => hff.1 h (hmemc h hm)
  have hbud := budget_pos_of hKi
  have hT : 0 < (fs.getD (φ i) .G2).data.target := target_pos (hfs _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact List.getElem_mem _))
  -- total local index is at most the target
  have hsum : lsum (L.map F) ≤ (fs.getD (φ i) .G2).data.target := by
    have := Nat.mul_le_mul_right ((fs.getD (φ i) .G2).data.target) hle_b
    rw [← hres_i] at this
    exact Nat.le_of_mul_le_mul_left this hbud
  -- every local hyper: index of a pseudoreal nonzero weight, at most the target
  have hent : ∀ h ∈ L, F h = (fs.getD (φ i) .G2).data.ind (wAt h (φ i)) ∧
      (wAt h (φ i)).length = (fs.getD (φ i) .G2).data.rank ∧
      wAt h (φ i) ≠ (fs.getD (φ i) .G2).data.zeroW ∧
      (fs.getD (φ i) .G2).data.pseudoreal (wAt h (φ i)) = true ∧
      (fs.getD (φ i) .G2).data.ind (wAt h (φ i)) ≤ (fs.getD (φ i) .G2).data.target := by
    intro h hm
    obtain ⟨v, hl⟩ := hloc h hm
    have hcx := contrib_local_half hfs hl (hhalf h hm)
    rw [hfac] at hcx
    have hlen : (wAt h (φ i)).length = (fs.getD (φ i) .G2).data.rank := by
      have := v.2.1 (φ i) (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
    have hne : wAt h (φ i) ≠ (fs.getD (φ i) .G2).data.zeroW := by
      have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
    have hpr : (fs.getD (φ i) .G2).data.pseudoreal (wAt h (φ i)) = true := by
      obtain ⟨_, hodd⟩ := v.2.2.2 (hhalf h hm)
      unfold numPseudo at hodd
      rw [ssum_single (j := φ i) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
        have := hl.2.2 b hb hba
        unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
      revert hodd; cases (fs.getD (φ i) .G2).data.pseudoreal (wAt h (φ i)) <;> simp
    have hle : F h ≤ lsum (L.map F) := by
      obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hm
      rw [hsp, List.map_append, lsum_append, List.map_cons]; simp [lsum]; omega
    have hcx' : F h = (fs.getD (φ i) .G2).data.ind (wAt h (φ i)) := hcx
    exact ⟨hcx', hlen, hne, hpr, by omega⟩
  constructor
  · intro n hn hk
    rw [hk] at hKi
    have hf : fs.getD (φ i) .G2 = .C n := by
      rcases hKi.2 with h | ⟨h, _⟩
      · exact h
      · injection h with h; omega
    rw [hf] at hres_i hent hT
    -- all local weights are `□`
    have hw : ∀ h ∈ L, wAt h (φ i) = w1 n 0 1 := by
      intro h hm
      obtain ⟨_, l2, l3, l4, l5⟩ := hent h hm
      exact cl_pr_C hn (by rw [l2]; exact rank_C n) l3 l4 l5
    have hL1 : L = [] ∨ ∃ h, L = [h] := by
      rcases L with _ | ⟨h1, _ | ⟨h2, L'⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, rfl⟩
      · exfalso
        have e := local_eq (hloc h1 (by simp)).1 (hloc h2 (by simp)).1 (hloc h1 (by simp)).2
          (hloc h2 (by simp)).2 (by rw [hhalf h1 (by simp), hhalf h2 (by simp)])
          (by rw [hw h1 (by simp), hw h2 (by simp)])
        subst e
        exact (List.nodup_cons.mp hnd).1 (by simp)
    have hbC : budget (kindAt s i) = 4 * n + 4 := by rw [hk]; rfl
    rw [hbC] at hres_i
    rcases hL1 with hL | ⟨h, hL⟩
    · rw [hL] at hres_i
      have h0 : r * (Factor.C n).data.target = 0 := by simp only [List.map_nil, lsum] at hres_i; omega
      rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> omega
    · rw [hL] at hres_i
      have e1 := (hent h (by rw [hL]; simp)).1
      rw [hw h (by rw [hL]; simp)] at e1
      simp only [List.map_cons, List.map_nil, lsum] at hres_i
      rw [e1, Nat.add_zero] at hres_i
      simp only [Factor.data] at hres_i hT
      rw [cl_target_C (by omega)] at hres_i hT
      have hpos : 0 < (C n).ind (w1 n 0 1) := by
        rcases Nat.eq_zero_or_pos ((C n).ind (w1 n 0 1)) with h0 | h0
        · rw [h0] at hT; simp at hT
        · exact h0
      have : (4 * n + 4) * (C n).ind (w1 n 0 1) = r * ((4 * n + 4) * (C n).ind (w1 n 0 1)) :=
        hres_i
      have h2 : 0 < (4 * n + 4) * (C n).ind (w1 n 0 1) := Nat.mul_pos (by omega) hpos
      have : r * ((4 * n + 4) * (C n).ind (w1 n 0 1)) = 1 * ((4 * n + 4) * (C n).ind (w1 n 0 1)) := by
        rw [Nat.one_mul]; exact this.symm
      have := Nat.eq_of_mul_eq_mul_right h2 this
      omega
  · intro n hn hk
    have hnil : L = [] := by
      rcases L with _ | ⟨h1, L'⟩
      · rfl
      · exfalso
        obtain ⟨_, l2, l3, l4, l5⟩ := hent h1 (by simp)
        rcases hk with hk | hk <;> rw [hk] at hKi
        · have hf : fs.getD (φ i) .G2 = .B n := by
            rcases hKi.2 with h | ⟨h, _⟩
            · exact h
            · injection h
          rw [hf] at l2 l3 l4 l5
          exact cl_pr_B hn (by rw [l2]; exact rank_B n) l3 l4 l5
        · have hf : fs.getD (φ i) .G2 = .D n := by
            rcases hKi.2 with h | ⟨h, _⟩
            · exact h
            · injection h
          rw [hf] at l2 l3 l4 l5
          exact cl_pr_D hn (by rw [l2]; exact rank_D n) l3 l4 l5
    rw [hnil] at hres_i
    have h0 : r * (fs.getD (φ i) .G2).data.target = 0 := by
      simp only [List.map_nil, lsum] at hres_i; omega
    rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> omega

end Higgsless
end N2
