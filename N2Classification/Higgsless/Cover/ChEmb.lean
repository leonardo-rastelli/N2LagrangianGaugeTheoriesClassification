import N2Classification.Higgsless.Cover.FbChain

/-!
# The trunk `trunk (tkX eA) eB (2K)` inside the chain `fa_skC (K + 1) a b` (`ch_`)

`fa_skC (K + 1) a b = E_a – USp(6) – (SO(8) – USp(6))^(K+1) – E_b` is, up to labels and the order of
nodes and edges, the trunk `trunk (tkX eA) eB (2K)` (`ea = tkX eA`: the first trunk `SO(8)` with
the end `eA`), where `eA`, `eB` are the catalogue ends of the gadgets `a`, `b` (`FbCEnd`).
`ch_trunkEmb`: the weak embedding (`FbEmb`, `Cover/FbEmb.lean`).

Node map (`n = eA.nodes.length + 1`): `0 ↦ 1` (`SO(8)`), `1 ↦ 0` (`USp(6)_a`), `j + 2 ↦ 2K + 3 + j`
(gadget `a`), `n + j ↦ 2 + j` (middle), `n + 2K ↦ 2K + 2` (`USp(6)_b`), `n + 2K + 1 + j ↦ offB + j`
(gadget `b`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section
variable {eA eB : Skeleton} {a b : Nat} (EA : FbCEnd eA a) (EB : FbCEnd eB b) (K : Nat)

/-- `n = (tkX eA).nodes.length`. -/
abbrev chN (eA : Skeleton) : Nat := eA.nodes.length + 1
/-- `m = (tkX eA).edges.length`. -/
abbrev chM (eA : Skeleton) : Nat := eA.edges.length + 1

/-- Node map. -/
def chι (eA : Skeleton) (K offB : Nat) (i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 0 else if i < chN eA then 2 * K + 3 + (i - 2)
  else if i < chN eA + 2 * K then 2 + (i - chN eA)
  else if i = chN eA + 2 * K then 2 * K + 2 else offB + (i - (chN eA + 2 * K + 1))

/-- Edge map. -/
def chκ (eA : Skeleton) (K eB0 : Nat) (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 2 * K + 2 else if k < chM eA then 2 * K + 3 + (k - 2)
  else if k ≤ chM eA + 2 * K then (k - chM eA) + 1
  else if k = chM eA + 2 * K + 1 then eB0 else eB0 + 1 + (k - (chM eA + 2 * K + 2))

/-- Edge flips. -/
def chfl (eA : Skeleton) (K : Nat) (k : Nat) : Bool :=
  k == 1 || k == chM eA + 2 * K + 1 || (decide (chM eA ≤ k) && decide (k ≤ chM eA + 2 * K) &&
    (k - chM eA) % 2 == 1)

/-! ### The source -/

theorem ch_s_nlen : (trunk (tkX eA) eB (2 * K)).nodes.length = chN eA + 2 * K + eB.nodes.length := by
  rw [trk_nodes_len]; simp [tkX]

theorem ch_s_elen : (trunk (tkX eA) eB (2 * K)).edges.length = chM eA + (2 * K + 1) + eB.edges.length := by
  rw [trk_edges_len]; simp [tkX]

theorem ch_s_n0 : (trunk (tkX eA) eB (2 * K)).nodes.getD 0 dfltNode = ⟨.fac (.D 4), 6, 0⟩ := by
  rw [show dfltNode = (⟨.so4, 0, 0⟩ : Node) from rfl, node_left _ _ _ (by simp [tkX])]; rfl

theorem ch_s_nA (j : Nat) (hj : j < eA.nodes.length) :
    (trunk (tkX eA) eB (2 * K)).nodes.getD (j + 1) dfltNode = eA.nodes.getD j dfltNode := by
  rw [show dfltNode = (⟨.so4, 0, 0⟩ : Node) from rfl, node_left _ _ _ (by simp [tkX]; omega)]
  exact fb_tkX_node eA j

theorem ch_s_nM {j : Nat} (hj : j < 2 * K) :
    (trunk (tkX eA) eB (2 * K)).nodes.getD (chN eA + j) dfltNode =
      if j % 2 = 0 then ⟨.fac (.C 3), 6, 0⟩ else ⟨.fac (.D 4), 6, 0⟩ := by
  have := node_mid (tkX eA) eB (2 * K) hj
  simp only [tkX, List.length_cons] at this
  exact this

theorem ch_s_nB (j : Nat) :
    (trunk (tkX eA) eB (2 * K)).nodes.getD (chN eA + 2 * K + j) dfltNode = eB.nodes.getD j dfltNode := by
  have := node_right (tkX eA) eB (2 * K) j
  simp only [tkX, List.length_cons] at this
  exact this

theorem ch_s_e0 : (trunk (tkX eA) eB (2 * K)).edges.getD 0 dE = ⟨0, 1, .V, .F, true⟩ := by
  rw [trk_edge_left _ _ _ (by simp [tkX])]; rfl

theorem ch_s_eA {k : Nat} (hk : k < eA.edges.length) :
    (trunk (tkX eA) eB (2 * K)).edges.getD (k + 1) dE = shiftE 1 (eA.edges.getD k dE) := by
  rw [trk_edge_left _ _ _ (by simp [tkX]; omega)]; exact fb_tkX_edge eA hk

theorem ch_s_eC {j : Nat} (hj : j ≤ 2 * K) :
    (trunk (tkX eA) eB (2 * K)).edges.getD (chM eA + j) dE = chainE (chN eA) j := by
  have := trk_edge_chain (tkX eA) eB (2 * K) hj
  simp only [tkX, List.length_cons, List.length_map] at this
  exact this

theorem ch_s_eB {j : Nat} (hj : j < eB.edges.length) :
    (trunk (tkX eA) eB (2 * K)).edges.getD (chM eA + (2 * K + 1) + j) dE =
      shiftE (chN eA + 2 * K) (eB.edges.getD j dE) := by
  have := trk_edge_right (tkX eA) eB (2 * K) hj
  simp only [tkX, List.length_cons, List.length_map] at this
  exact this

/-! ### The node map by regions -/

variable {K}
theorem chι_0 (o : Nat) : chι eA K o 0 = 1 := by unfold chι; simp
theorem chι_1 (o : Nat) : chι eA K o 1 = 0 := by simp [chι]
theorem chι_A (o : Nat) {j : Nat} (hj : j + 2 < chN eA) : chι eA K o (j + 2) = 2 * K + 3 + j := by
  unfold chι chN; (repeat' split) <;> omega
theorem chι_M (o : Nat) {j : Nat} (hA : 1 ≤ eA.nodes.length) (hj : j < 2 * K) : chι eA K o (chN eA + j) = 2 + j := by
  unfold chι chN; (repeat' split) <;> omega
theorem chι_B0 (o : Nat) (hA : 1 ≤ eA.nodes.length) : chι eA K o (chN eA + 2 * K) = 2 * K + 2 := by
  unfold chι chN; (repeat' split) <;> omega
theorem chι_B (o : Nat) (j : Nat) (hA : 1 ≤ eA.nodes.length) : chι eA K o (chN eA + 2 * K + 1 + j) = o + j := by
  unfold chι chN; (repeat' split) <;> omega
/-- The chain positions (`1 ≤ j ≤ 2K + 1`). -/
theorem chι_C (o : Nat) {j : Nat} (hA : 1 ≤ eA.nodes.length) (h1 : 1 ≤ j) (hj : j ≤ 2 * K + 1) :
    chι eA K o (chN eA + j - 1) = j + 1 := by
  unfold chι chN; (repeat' split) <;> omega

theorem ch_node_cases (i : Nat) :
    i = 0 ∨ i = 1 ∨ (∃ j, i = j + 2 ∧ j + 2 < chN eA) ∨ (∃ j, i = chN eA + j ∧ j < 2 * K) ∨
      i = chN eA + 2 * K ∨ ∃ j, i = chN eA + 2 * K + 1 + j := by
  by_cases h0 : i = 0; · exact Or.inl h0
  by_cases h1 : i = 1; · exact Or.inr (Or.inl h1)
  by_cases h2 : i < chN eA; · exact Or.inr (Or.inr (Or.inl ⟨i - 2, by omega, by omega⟩))
  by_cases h3 : i < chN eA + 2 * K
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i - chN eA, by omega, by omega⟩)))
  by_cases h4 : i = chN eA + 2 * K; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i - (chN eA + 2 * K + 1), by omega⟩))))

/-! ### The edge map by regions -/

theorem chκ_0 (o : Nat) : chκ eA K o 0 = 0 := by simp [chκ]
theorem chκ_1 (o : Nat) : chκ eA K o 1 = 2 * K + 2 := by simp [chκ]
theorem chκ_A (o : Nat) {j : Nat} (hj : j + 2 < chM eA) : chκ eA K o (j + 2) = 2 * K + 3 + j := by
  unfold chκ chM; (repeat' split) <;> omega
theorem chκ_C (o : Nat) {j : Nat} (hA : 1 ≤ eA.edges.length) (hj : j ≤ 2 * K) : chκ eA K o (chM eA + j) = j + 1 := by
  unfold chκ chM; (repeat' split) <;> omega
theorem chκ_B0 (o : Nat) (hA : 1 ≤ eA.edges.length) : chκ eA K o (chM eA + 2 * K + 1) = o := by
  unfold chκ chM; (repeat' split) <;> omega
theorem chκ_B (o : Nat) (j : Nat) (hA : 1 ≤ eA.edges.length) : chκ eA K o (chM eA + 2 * K + 2 + j) = o + 1 + j := by
  unfold chκ chM; (repeat' split) <;> omega

theorem chfl_0 : chfl eA K 0 = false := by simp [chfl]
theorem chfl_1 : chfl eA K 1 = true := by simp [chfl]
theorem chfl_A {j : Nat} (hj : j + 2 < chM eA) : chfl eA K (j + 2) = false := by
  simp only [chM] at hj; simp [chfl, chM]; omega
theorem chfl_C {j : Nat} (hA : 1 ≤ eA.edges.length) (hj : j ≤ 2 * K) : chfl eA K (chM eA + j) = (j % 2 == 1) := by
  simp only [chfl, chM]
  have h1 : (eA.edges.length + 1 + j == 1) = false := by simp; omega
  have h2 : (eA.edges.length + 1 + j == eA.edges.length + 1 + 2 * K + 1) = false := by simp; omega
  rw [h1, h2, show eA.edges.length + 1 + j - (eA.edges.length + 1) = j by omega]
  simp; omega
theorem chfl_B0 : chfl eA K (chM eA + 2 * K + 1) = true := by simp [chfl]
theorem chfl_B (j : Nat) : chfl eA K (chM eA + 2 * K + 2 + j) = false := by simp [chfl, chM]; omega

theorem ch_edge_cases (k : Nat) :
    k = 0 ∨ k = 1 ∨ (∃ j, k = j + 2 ∧ j + 2 < chM eA) ∨ (∃ j, k = chM eA + j ∧ j ≤ 2 * K) ∨
      k = chM eA + 2 * K + 1 ∨ ∃ j, k = chM eA + 2 * K + 2 + j := by
  by_cases h0 : k = 0; · exact Or.inl h0
  by_cases h1 : k = 1; · exact Or.inr (Or.inl h1)
  by_cases h2 : k < chM eA; · exact Or.inr (Or.inr (Or.inl ⟨k - 2, by omega, by omega⟩))
  by_cases h3 : k ≤ chM eA + 2 * K
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k - chM eA, by omega, by omega⟩)))
  by_cases h4 : k = chM eA + 2 * K + 1; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k - (chM eA + 2 * K + 2), by omega⟩))))

end

/-! ### The embedding -/

section
variable {eA eB : Skeleton} {a b : Nat} (EA : FbCEnd eA a) (EB : FbCEnd eB b) (K : Nat)
  (hgA : 0 < (faCE a).1.nodes.length) (hgEA : 0 < (faCE a).1.edges.length)

/-- `offB`: the first node of the gadget `b` in `fa_skC (K + 1) a b`. -/
abbrev chOB (K a b : Nat) : Nat := (fbCA (K + 1) a b).nodes.length
/-- `eB0`: the attaching edge of the gadget `b`. -/
abbrev chEB (K a b : Nat) : Nat := (fbCA (K + 1) a b).edges.length

theorem ch_kind_of {s t : Skeleton} {i j : Nat} {k : Kind}
    (hs : (s.nodes.getD i dfltNode).k = k) (ht : (t.nodes.getD j dfltNode).k = k) :
    kindAt t j = kindAt s i := by
  show (t.nodes.getD j dfltNode).k = (s.nodes.getD i dfltNode).k; rw [hs, ht]

theorem ch_t_node1 (a b : Nat) : (fa_skC (K + 1) a b).nodes.getD 1 dfltNode = faSo 8 0 := by
  rw [fbC_tnode (K + 1) a b (i := 1) (by omega), fbCT_node (K + 1) a b (i := 1) (by omega)]; rfl

theorem ch_t_nodeM (a b : Nat) {j : Nat} (hj : j < 2 * K) :
    (fa_skC (K + 1) a b).nodes.getD (2 + j) dfltNode =
      if j % 2 = 1 then faSo 8 0 else faSp 6 0 := by
  rw [fbC_tnode (K + 1) a b (i := 2 + j) (by omega), fbCT_node (K + 1) a b (i := 2 + j) (by omega)]
  by_cases h : j % 2 = 1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, if_neg (by omega), if_neg (by omega)]

theorem ch_t_edgeT {j : Nat} (hj : j < 2 * K + 2) :
    (fa_skC (K + 1) a b).edges.getD j dE =
      if j % 2 = 0 then ⟨j + 1, j, .V, .F, true⟩ else ⟨j, j + 1, .V, .F, true⟩ := by
  rw [fbC_tedge (K + 1) a b (i := j) (by omega), fbCT_edge (K + 1) a b (i := j) (by omega)]

omit hgA hgEA in
theorem ch_chain_img (o : Nat) (hA : 1 ≤ eA.nodes.length) {j : Nat} (hj : j ≤ 2 * K) :
    fbImgE (chι eA K o) (j % 2 == 1) (chainE (chN eA) j) =
      if (j + 1) % 2 = 0 then ⟨j + 1 + 1, j + 1, .V, .F, true⟩ else ⟨j + 1, j + 1 + 1, .V, .F, true⟩ := by
  have hc1 : chι eA K o (chN eA + j) = j + 1 + 1 := by
    have := chι_C (K := K) o hA (j := j + 1) (by omega) (by omega)
    rwa [show chN eA + (j + 1) - 1 = chN eA + j by omega] at this
  have hp1 : cpos (chN eA) (j + 1) = chN eA + (j + 1) - 1 := by simp [cpos]
  unfold chainE
  rw [hp1]
  by_cases h0 : j = 0
  · subst h0
    have : cpos (chN eA) 0 = 0 := rfl
    simp [fbImgE, this, chι_0]
    simpa using hc1
  · have hp0 : cpos (chN eA) j = chN eA + j - 1 := by simp [cpos, h0]
    have hc0 : chι eA K o (eA.nodes.length + j) = j + 1 := by
      have := chι_C (K := K) o hA (j := j) (by omega) (by omega)
      rwa [show chN eA + j - 1 = eA.nodes.length + j by simp only [chN]; omega] at this
    rw [hp0]
    by_cases h : j % 2 = 0
    · have h' : ¬ (j + 1) % 2 = 0 := by omega
      simp [fbImgE, h, h', hc0, hc1]
    · have h' : (j + 1) % 2 = 0 := by omega
      have h'' : j % 2 = 1 := by omega
      simp [fbImgE, h, h', h'', hc0, hc1]

include EA EB in
theorem ch_hA : 1 ≤ eA.nodes.length ∧ 1 ≤ eA.edges.length := by
  have := EA.nlen; have := EA.elen; omega

/-- **The trunk inside the chain.** -/
def ch_trunkEmb : FbEmb (trunk (tkX eA) eB (2 * K)) (fa_skC (K + 1) a b) where
  ι := chι eA K (chOB K a b)
  κ := chκ eA K (chEB K a b)
  fl := chfl eA K
  nlt i hi := by
    have hA := EA.nlen; have hB := EB.nlen
    rw [ch_s_nlen] at hi
    rw [fbC_nlen]
    have hob : chOB K a b = 2 * (K + 1) + 1 + (faCE a).1.nodes.length := fbCA_nlen _ _ _
    rcases ch_node_cases (eA := eA) (K := K) i with rfl | rfl | ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [chι_0]; omega
    · rw [chι_1]; omega
    · rw [chι_A _ hj]; simp only [chN] at hj; omega
    · rw [chι_M _ (by omega) hj]; omega
    · rw [chι_B0 _ (by omega)]; omega
    · rw [chι_B _ j (by omega), hob]; simp only [chN] at hi; omega
  kind i hi := by
    have hA := EA.nlen; have hB := EB.nlen
    rw [ch_s_nlen] at hi
    rcases ch_node_cases (eA := eA) (K := K) i with rfl | rfl | ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [chι_0]; exact ch_kind_of (by rw [ch_s_n0]) (by rw [ch_t_node1]; rfl)
    · rw [chι_1, (fbC_posA (K + 1) a b (Or.inl (by omega))).ku]
      show _ = ((trunk (tkX eA) eB (2 * K)).nodes.getD (0 + 1) dfltNode).k
      rw [ch_s_nA K 0 (by omega)]; exact EA.k0.symm
    · simp only [chN] at hj
      rw [chι_A _ (by simpa using hj), show 2 * K + 3 + j = 2 * (K + 1) + 1 + j by omega,
        (fbC_posA (K + 1) a b (Or.inl (by omega))).kg j (by omega)]
      show _ = ((trunk (tkX eA) eB (2 * K)).nodes.getD ((j + 1) + 1) dfltNode).k
      rw [ch_s_nA K (j + 1) (by omega)]; exact (EA.kg j (by omega)).symm
    · rw [chι_M _ (by omega) hj]
      show ((fa_skC (K + 1) a b).nodes.getD (2 + j) dfltNode).k =
        ((trunk (tkX eA) eB (2 * K)).nodes.getD (chN eA + j) dfltNode).k
      rw [ch_t_nodeM K a b hj, ch_s_nM K hj]
      by_cases h : j % 2 = 1
      · rw [if_pos h, if_neg (by omega)]; rfl
      · rw [if_neg h, if_pos (by omega)]; rfl
    · rw [chι_B0 _ (by omega), show 2 * K + 2 = 2 * (K + 1) by omega,
        (fbC_posB (K + 1) a b (Or.inl (by omega))).ku]
      show _ = ((trunk (tkX eA) eB (2 * K)).nodes.getD (chN eA + 2 * K + 0) dfltNode).k
      rw [ch_s_nB K 0]; exact EB.k0.symm
    · rw [chι_B _ j (by omega)]
      have hj : j < (faCE b).1.nodes.length := by simp only [chN] at hi; omega
      rw [(fbC_posB (K + 1) a b (Or.inl (by omega))).kg j hj,
        show chN eA + 2 * K + 1 + j = chN eA + 2 * K + (j + 1) by omega]
      show _ = ((trunk (tkX eA) eB (2 * K)).nodes.getD (chN eA + 2 * K + (j + 1)) dfltNode).k
      rw [ch_s_nB K (j + 1)]; exact (EB.kg j hj).symm
  res i hi hne := by
    have hA := EA.nlen; have hB := EB.nlen
    rw [ch_s_nlen] at hi
    rcases ch_node_cases (eA := eA) (K := K) i with rfl | rfl | ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [ch_s_n0] at hne; exact absurd rfl hne
    · rw [chι_1]
      rw [show (1 : Nat) = 0 + 1 from rfl, ch_s_nA K 0 (by omega), EA.r0] at hne ⊢
      exact (fbC_posA (K + 1) a b (Or.inl (by omega))).ru hne
    · simp only [chN] at hj
      rw [chι_A _ (by simpa using hj), show 2 * K + 3 + j = 2 * (K + 1) + 1 + j by omega,
        (fbC_posA (K + 1) a b (Or.inl (by omega))).rg j (by omega),
        show j + 2 = (j + 1) + 1 by omega, ch_s_nA K (j + 1) (by omega)]
      exact (EA.rg j (by omega)).symm
    · rw [ch_s_nM K hj] at hne; split at hne <;> exact absurd rfl hne
    · rw [chι_B0 _ (by omega), show 2 * K + 2 = 2 * (K + 1) by omega,
        show chN eA + 2 * K = chN eA + 2 * K + 0 by omega, ch_s_nB K 0, EB.r0] at *
      exact (fbC_posB (K + 1) a b (Or.inl (by omega))).ru hne
    · rw [chι_B _ j (by omega)]
      have hj : j < (faCE b).1.nodes.length := by simp only [chN] at hi; omega
      rw [(fbC_posB (K + 1) a b (Or.inl (by omega))).rg j hj,
        show chN eA + 2 * K + 1 + j = chN eA + 2 * K + (j + 1) by omega, ch_s_nB K (j + 1)]
      exact (EB.rg j hj).symm
  ιinj i hi j hj h := by
    have hA := EA.nlen
    have hob : chOB K a b = 2 * (K + 1) + 1 + (faCE a).1.nodes.length := fbCA_nlen _ _ _
    rw [ch_s_nlen] at hi hj
    have hv : ∀ x, x < chN eA + 2 * K + eB.nodes.length →
        (x = 0 ∧ chι eA K (chOB K a b) x = 1) ∨ (x = 1 ∧ chι eA K (chOB K a b) x = 0) ∨
        (2 ≤ x ∧ x < chN eA ∧ chι eA K (chOB K a b) x = 2 * K + 3 + (x - 2)) ∨
        (chN eA ≤ x ∧ x < chN eA + 2 * K ∧ chι eA K (chOB K a b) x = 2 + (x - chN eA)) ∨
        (x = chN eA + 2 * K ∧ chι eA K (chOB K a b) x = 2 * K + 2) ∨
        (chN eA + 2 * K < x ∧ chι eA K (chOB K a b) x = chOB K a b + (x - (chN eA + 2 * K + 1))) := by
      intro x _
      unfold chι; (repeat' split) <;> simp_all <;> omega
    rcases hv i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hv j hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    (rw [h2, h4] at h; simp only [chN] at *; omega)
  elt k hk := by
    have hA := EA.elen; have hB := EB.elen
    have heb : chEB K a b = 2 * (K + 1) + 1 + (faCE a).1.edges.length := fbCA_elen _ _ _
    rw [ch_s_elen] at hk
    rw [fbC_elen]
    rcases ch_edge_cases (eA := eA) (K := K) k with rfl | rfl | ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [chκ_0]; omega
    · rw [chκ_1]; omega
    · rw [chκ_A _ hj]; simp only [chM] at hj; omega
    · rw [chκ_C _ (by omega) hj]; omega
    · rw [chκ_B0 _ (by omega)]; omega
    · rw [chκ_B _ j (by omega), heb]; simp only [chM] at hk; omega
  edge k hk := by
    have hA := EA.elen; have hB := EB.elen; have hAn := EA.nlen
    rw [ch_s_elen] at hk
    rcases ch_edge_cases (eA := eA) (K := K) k with rfl | rfl | ⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [chκ_0, chfl_0, ch_s_e0, ch_t_edgeT K (by omega)]
      simp [fbImgE, chι_0, chι_1]
    · rw [chκ_1, chfl_1, show (1 : Nat) = 0 + 1 from rfl, ch_s_eA K (by omega), EA.e0,
        show 2 * K + 2 = 2 * (K + 1) by omega, (fbC_posA (K + 1) a b (Or.inl (by omega))).ee]
      simp only [fbImgE, shiftE, if_true]
      rw [show 1 + 1 = 0 + 2 from rfl, chι_A _ (by simp only [chN]; omega), show 0 + 1 = 1 from rfl,
        chι_1]
      congr 1
    · simp only [chM] at hj
      rw [chκ_A _ (by simpa using hj), chfl_A (by simpa using hj),
        show j + 2 = (j + 1) + 1 by omega, ch_s_eA K (by omega), EA.eg j (by omega),
        show 2 * K + 3 + j = 2 * (K + 1) + 1 + j by omega,
        (fbC_posA (K + 1) a b (Or.inl (by omega))).eg j (by omega)]
      have hg := EA.gends j (by omega)
      simp only [fbImgE, shiftE, faShE, Bool.false_eq_true, if_false]
      rw [show ((faCE a).1.edges.getD j dE).a + 1 + 1 = ((faCE a).1.edges.getD j dE).a + 2 by omega,
        show ((faCE a).1.edges.getD j dE).b + 1 + 1 = ((faCE a).1.edges.getD j dE).b + 2 by omega,
        chι_A _ (by simp only [chN]; omega), chι_A _ (by simp only [chN]; omega)]
      congr 1 <;> omega
    · rw [chκ_C _ (by omega) hj, chfl_C (by omega) hj, ch_s_eC K hj, ch_t_edgeT K (by omega),
        ch_chain_img K _ (by omega) hj]
    · rw [chκ_B0 _ (by omega), chfl_B0, show chM eA + 2 * K + 1 = chM eA + (2 * K + 1) + 0 by omega,
        ch_s_eB K (j := 0) (by omega), EB.e0,
        (fbC_posB (K + 1) a b (Or.inl (by omega))).ee]
      simp only [fbImgE, shiftE, if_true]
      rw [show 1 + (chN eA + 2 * K) = chN eA + 2 * K + 1 + 0 by omega,
        show 0 + (chN eA + 2 * K) = chN eA + 2 * K by omega, chι_B _ 0 (by omega),
        chι_B0 _ (by omega)]
      have : chOB K a b = (fbCA (K + 1) a b).nodes.length := rfl
      congr 1 <;> omega
    · have hj : j < (faCE b).1.edges.length := by simp only [chM] at hk; omega
      rw [chκ_B _ j (by omega), chfl_B, show chM eA + 2 * K + 2 + j = chM eA + (2 * K + 1) + (j + 1) by omega,
        ch_s_eB K (j := j + 1) (by omega), EB.eg j hj, (fbC_posB (K + 1) a b (Or.inl (by omega))).eg j hj]
      simp only [fbImgE, shiftE, faShE, Bool.false_eq_true, if_false]
      rw [show ((faCE b).1.edges.getD j dE).a + 1 + (chN eA + 2 * K) =
          chN eA + 2 * K + 1 + ((faCE b).1.edges.getD j dE).a by omega,
        show ((faCE b).1.edges.getD j dE).b + 1 + (chN eA + 2 * K) =
          chN eA + 2 * K + 1 + ((faCE b).1.edges.getD j dE).b by omega,
        chι_B _ _ (by omega), chι_B _ _ (by omega)]
      have : chOB K a b = (fbCA (K + 1) a b).nodes.length := rfl
      congr 1 <;> omega
  κinj k hk k' hk' h := by
    have hA := EA.elen
    have heb : chEB K a b = 2 * (K + 1) + 1 + (faCE a).1.edges.length := fbCA_elen _ _ _
    rw [ch_s_elen] at hk hk'
    have hv : ∀ x, x < chM eA + (2 * K + 1) + eB.edges.length →
        (x = 0 ∧ chκ eA K (chEB K a b) x = 0) ∨ (x = 1 ∧ chκ eA K (chEB K a b) x = 2 * K + 2) ∨
        (2 ≤ x ∧ x < chM eA ∧ chκ eA K (chEB K a b) x = 2 * K + 3 + (x - 2)) ∨
        (chM eA ≤ x ∧ x ≤ chM eA + 2 * K ∧ chκ eA K (chEB K a b) x = (x - chM eA) + 1) ∨
        (x = chM eA + 2 * K + 1 ∧ chκ eA K (chEB K a b) x = chEB K a b) ∨
        (chM eA + 2 * K + 1 < x ∧ chκ eA K (chEB K a b) x = chEB K a b + 1 + (x - (chM eA + 2 * K + 2))) := by
      intro x _
      unfold chκ; (repeat' split) <;> simp_all <;> omega
    rcases hv k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h1', h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hv k' hk' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h3', h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    (rw [h2, h4] at h; simp only [chM] at *; omega)

end

end N2.HU
