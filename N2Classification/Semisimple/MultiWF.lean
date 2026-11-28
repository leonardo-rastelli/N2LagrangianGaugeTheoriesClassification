import N2Classification.Families.SOeven
import N2Classification.Families.USp
import N2Classification.Semisimple.SUFacts

/-!
# Well-formedness of the classical factors at every rank

For `A n, B n, C n, D n` (all ranks; `D n` for `n ≥ 2`) the explicit coroot lists satisfy:

* every coroot has `rank` entries (`length_corootsB`, …), hence `dimDen = ddB n` etc. and
  `WF` (`wf_B`, `wf_C`, `wf_D`);
* the simple coroots `αᵢ^∨ = single n i 1` are in the list (`simple_corootsB`, …).

Consequence (`fundDims_of_simple`): every fundamental representation has dimension `≥ 2`
(`fundDimsB`), from the single Weyl factor `⟨ωᵢ + ρ, αᵢ^∨⟩ / ⟨ρ, αᵢ^∨⟩ = 2`.
-/

namespace N2
namespace Semisimple

/-! ## Simple coroots give `dim ωᵢ ≥ 2` -/

theorem single_eq_w1 (n i : Nat) : single n i 1 = w1 n i 1 := single_eq_wv _ _ _

theorem LeP_zero_single (n i : Nat) : LeP (List.replicate n 0) (single n i 1) := by
  have := LeP.zero_left (single n i 1)
  rwa [show (single n i 1).length = n by rw [single_eq_w1, w1_length]] at this

theorem two_le_dim_single {g : SimpleData} (hg : WF g) {i : Nat} (hi : i < g.rank)
    (hs : single g.rank i 1 ∈ g.coroots) : 2 ≤ g.dim (single g.rank i 1) := by
  have h := dimNum_factor g (LeP_zero_single g.rank i) hs
  have hz : g.dimNum (List.replicate g.rank 0) = g.dimDen := dimNum_zeroW hg
  rw [hz, single_eq_w1, dot_succ_w1 _ _ _ hi, dot_succ_w1 _ _ _ hi] at h
  have e1 : (List.replicate g.rank 0).getD i 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, hi]
  simp only [w1_length, List.length_replicate, hi, if_true, getD_w1 _ _ _ _ hi, e1] at h
  unfold SimpleData.dim
  rw [single_eq_w1]
  apply (Nat.le_div_iff_mul_le hg.1).mpr
  omega

theorem fundDims_of_simple {g : SimpleData} (hg : WF g)
    (hs : ∀ i < g.rank, single g.rank i 1 ∈ g.coroots) : fundDimsB g = true := by
  simp only [fundDimsB, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  exact two_le_dim_single hg hi (hs i hi)

/-- One step of the induction for the simple coroots. -/
theorem simple_step {L X : List (List Nat)} (m : Nat) (hL : ∀ i < m, single m i 1 ∈ L)
    (hX : (1 :: List.replicate m 0) ∈ X) :
    ∀ i < m + 1, single (m + 1) i 1 ∈ L.map (0 :: ·) ++ X := by
  intro i hi
  cases i with
  | zero => exact List.mem_append_right _ hX
  | succ i =>
    exact List.mem_append_left _ (List.mem_map_of_mem (hL i (by omega)))

/-! ## `A n` -/

theorem simple_rootsA : ∀ n, ∀ i < n, single n i 1 ∈ rootsA n
  | 0 => fun i hi => absurd hi (by omega)
  | m + 1 => simple_step m (simple_rootsA m) (by
      cases m <;> simp [prefixesA])

theorem fd_A (n : Nat) : fundDimsB (A n) = true :=
  fundDims_of_simple (wf_A n) (by rw [rank_A]; exact simple_rootsA n)

/-! ## `B n` -/

theorem length_twoE : ∀ L, (twoE L).length = L
  | 0 => rfl
  | L + 1 => by simp [twoE]

theorem length_blockB : ∀ L, ∀ c ∈ blockB L, c.length = L
  | 0 => by simp [blockB]
  | 1 => by simp [blockB]
  | L + 2 => by
      intro c hc
      simp only [blockB, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩ | rfl
      · simp
      · simp [length_blockB (L + 1) d hd]
      · simp [length_twoE]

theorem length_corootsB : ∀ n, ∀ c ∈ corootsB n, c.length = n
  | 0 => by simp [corootsB]
  | m + 1 => by
      intro c hc
      simp only [corootsB, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨d, hd, rfl⟩ | hc
      · simp [length_corootsB m d hd]
      · exact length_blockB _ c hc

theorem simple_corootsB : ∀ n, ∀ i < n, single n i 1 ∈ corootsB n
  | 0 => fun i hi => absurd hi (by omega)
  | m + 1 => simple_step m (simple_corootsB m) (by
      cases m <;> simp [blockB])

theorem dimDen_B (n : Nat) : (B n).dimDen = ddB n := by
  unfold SimpleData.dimDen ddB dnB SimpleData.coroots
  simp only [List.length_replicate, List.map_replicate]
  show lprod ((corootsB n).map _) = _
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [dot_replicate_one n c (by rw [length_corootsB n c hc]; exact Nat.le_refl _)]

theorem wf_B (n : Nat) : WF (B n) := by
  refine ⟨by rw [dimDen_B]; exact ddB_pos n, ?_⟩
  intro c hc
  rw [rank_B, length_corootsB n c hc]; exact Nat.le_refl _

theorem fd_B (n : Nat) : fundDimsB (B n) = true :=
  fundDims_of_simple (wf_B n) (by rw [rank_B]; exact simple_corootsB n)

/-! ## `C n` -/

theorem length_prefixesA : ∀ L, ∀ c ∈ prefixesA L, c.length = L
  | 0 => by simp [prefixesA]
  | L + 1 => by
      intro c hc
      simp only [prefixesA, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩
      · simp
      · simp [length_prefixesA L d hd]

theorem length_mixedC : ∀ L, ∀ c ∈ mixedC L, c.length = L
  | 0 => by simp [mixedC]
  | 1 => by simp [mixedC]
  | L + 2 => by
      intro c hc
      simp only [mixedC, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩
      · simp
      · simp [length_mixedC (L + 1) d hd]

theorem length_corootsC : ∀ n, ∀ c ∈ corootsC n, c.length = n
  | 0 => by simp [corootsC]
  | m + 1 => by
      intro c hc
      simp only [corootsC, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨d, hd, rfl⟩ | hc | hc
      · simp [length_corootsC m d hd]
      · exact length_prefixesA _ c hc
      · exact length_mixedC _ c hc

theorem simple_corootsC : ∀ n, ∀ i < n, single n i 1 ∈ corootsC n
  | 0 => fun i hi => absurd hi (by omega)
  | m + 1 => simple_step m (simple_corootsC m) (by
      apply List.mem_append_left; cases m <;> simp [prefixesA])

theorem dimDen_C (n : Nat) : (C n).dimDen = ddC n := by
  unfold SimpleData.dimDen ddC dnC SimpleData.coroots
  simp only [List.length_replicate, List.map_replicate]
  show lprod ((corootsC n).map _) = _
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [dot_replicate_one n c (by rw [length_corootsC n c hc]; exact Nat.le_refl _)]

theorem wf_C (n : Nat) : WF (C n) := by
  refine ⟨by rw [dimDen_C]; exact ddC_pos n, ?_⟩
  intro c hc
  rw [rank_C, length_corootsC n c hc]; exact Nat.le_refl _

theorem fd_C (n : Nat) : fundDimsB (C n) = true :=
  fundDims_of_simple (wf_C n) (by rw [rank_C]; exact simple_corootsC n)

/-! ## `D n` -/

theorem length_spD : ∀ L, 2 ≤ L → (spD L).length = L
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | L + 2, _ => by simp [spD]

theorem length_blockD : ∀ L, ∀ c ∈ blockD L, c.length = L
  | 0 => by simp [blockD]
  | 1 => by simp [blockD]
  | 2 => by simp [blockD]
  | L + 3 => by
      intro c hc
      simp only [blockD, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | ⟨d, hd, rfl⟩ | rfl
      · simp
      · simp [length_blockD (L + 2) d hd]
      · simp [length_spD (L + 2) (by omega)]

theorem length_rootsD : ∀ n, ∀ c ∈ rootsD n, c.length = n
  | 0 => by simp [rootsD]
  | m + 1 => by
      intro c hc
      simp only [rootsD, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨d, hd, rfl⟩ | hc
      · simp [length_rootsD m d hd]
      · exact length_blockD _ c hc

theorem simple_rootsD : ∀ n, 2 ≤ n → ∀ i < n, single n i 1 ∈ rootsD n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by decide
  | m + 3, _ => simple_step (m + 2) (simple_rootsD (m + 2) (by omega)) (by simp [blockD])

theorem dimDen_D (n : Nat) : (D n).dimDen = ddD n := by
  unfold SimpleData.dimDen ddD dnD SimpleData.coroots
  simp only [List.length_replicate, List.map_replicate]
  show lprod ((rootsD n).map _) = _
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [dot_replicate_one n c (by rw [length_rootsD n c hc]; exact Nat.le_refl _)]

theorem wf_D (n : Nat) (hn : 2 ≤ n) : WF (D n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨by rw [dimDen_D]; exact ddD_pos m, ?_⟩
  intro c hc
  rw [rank_D, length_rootsD _ c hc]; exact Nat.le_refl _

theorem fd_D (n : Nat) (hn : 2 ≤ n) : fundDimsB (D n) = true :=
  fundDims_of_simple (wf_D n hn) (by rw [rank_D]; exact simple_rootsD n hn)

end Semisimple
end N2
