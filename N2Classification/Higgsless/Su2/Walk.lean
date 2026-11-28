import N2Classification.Higgsless.Su2.Flat

/-!
# The invariant: a trifundamental and its walk (`su2_`)

`s2_exT`: a flavor-free `SU(2)`-world content with at least one factor has a trifundamental (a node
is either on a trifundamental, or the triplet end of a handle, whose doublet end is on one).
`s2_walk`: on a trifundamental `k`, the closed walk `⟨k,false⟩⟨k,true⟩⟨k,false⟩⟨k,true⟩` (start at
its `USp(2)` node) has the non-zero trace `su2W4 (Q k)` (`su2_walk_ne`).
`s2_hasWitness`: **every flavor-free `SU(2)`-world content has a Higgs-branch witness.**
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem s2_ssum_pos {f : Nat → Nat} : ∀ {n : Nat}, ssum n f ≠ 0 → ∃ k < n, f k ≠ 0
  | 0, h => absurd rfl h
  | n + 1, h => by
    rw [ssum_succ] at h
    by_cases hn : f n = 0
    · obtain ⟨k, hk, hf⟩ := s2_ssum_pos (n := n) (by rw [hn, Nat.add_zero] at h; exact h)
      exact ⟨k, by omega, hf⟩
    · exact ⟨n, by omega, hn⟩

section
variable {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c)
include C

theorem s2_T_at {a : Nat} (h : su2N4 fs c a ≠ 0) : ∃ k < c.length, s2T fs c k = true := by
  rw [s2_N4 C] at h
  obtain ⟨k, hk, hf⟩ := s2_ssum_pos h
  refine ⟨k, hk, ?_⟩
  by_cases e : s2T fs c k = true ∧ a ∈ s2Dl fs c k
  · exact e.1
  · rw [if_neg e] at hf; exact absurd rfl hf

theorem s2_exT (hpos : 0 < fs.length) : ∃ k < c.length, s2T fs c k = true := by
  rcases C.node hpos with ⟨_, _, _, h8⟩ | ⟨_, _, h4, _⟩ | ⟨_, _, h4, _⟩
  · -- the triplet end of a handle: its doublet end carries a trifundamental
    unfold su2N8 at h8
    rw [s2_lsum_ssum] at h8
    obtain ⟨k, hk, hf⟩ := s2_ssum_pos (n := c.length)
      (f := fun k => su2iMt fs.length (hy c k) 0) (by rw [h8]; omega)
    unfold su2iMt at hf
    by_cases e : su2Tl fs.length (hy c k) = [0] ∧ (su2Dl fs.length (hy c k)).length = 1
    · have hM : s2M fs c k = true := by
        show ((su2Tl fs.length (hy c k)).length == 1) = true; rw [e.1]; rfl
      have hT : s2T fs c k = false := by
        show ((su2Tl fs.length (hy c k)).isEmpty && _) = false; rw [e.1]; rfl
      have hp := s2_p_lt C hk
      have h3 : su2N3 fs c (s2p fs c k) ≠ 0 := by
        rw [s2_N3 C]
        have := s2_ssum_ge (n := c.length)
          (f := fun k' => if s2T fs c k' = false ∧ s2M fs c k' = true ∧ s2p fs c k' = s2p fs c k
            then 1 else 0) hk
        simp only [hT, hM, and_self, if_true] at this; omega
      rcases C.node hp with ⟨_, h3', _⟩ | ⟨_, h3', _⟩ | ⟨_, _, h4, _⟩
      · exact absurd h3' h3
      · exact absurd h3' h3
      · exact s2_T_at C (a := s2p fs c k) (by omega)
    · rw [if_neg e] at hf; exact absurd rfl hf
  · exact s2_T_at C (a := 0) (by omega)
  · exact s2_T_at C (a := 0) (by omega)

/-- The walk. -/
def s2ss (k : Nat) : List Step := [⟨k, true⟩, ⟨k, false⟩, ⟨k, true⟩]

theorem s2_closed {k : Nat} (hk : k < c.length) : Closed (s2Γ fs c) ⟨k, false⟩ (s2ss k) := by
  simp [Closed, Chain, lastTgt, Step.src, Step.tgt, s2ss, s2Γ_eso _ _ hk, s2Γ_esp _ _ hk]

theorem s2_walk {k : Nat} (hk : k < c.length) (hT : s2T fs c k = true) :
    wtrace (s2Γ fs c) (s2Q fs c) ⟨k, false⟩ (s2ss k) ≠ 0 := by
  have e : wtrace (s2Γ fs c) (s2Q fs c) ⟨k, false⟩ (s2ss k) = su2W4 (s2Q fs c k) := by
    simp only [wtrace, Zw, X, pm, Pf, Step.src, Step.tgt, s2ss, Bool.false_eq_true, if_false,
      if_true, s2Γ_eso _ _ hk, s2Γ_esp _ _ hk, s2_so_odd, s2_so_even, s2_dim_odd, s2_dim_even, hT]
    rfl
  rw [e]
  have hQ : s2Q fs c k = su2Qt (s2σ fs c k (s2p fs c k)) (s2σ fs c k (s2q fs c k))
      (s2σ fs c k (s2r fs c k)) := by
    show (if s2T fs c k then _ else _) = _; rw [hT]; rfl
  rw [hQ]; exact su2_walk_ne _ _ _

end

/-- **A flavor-free `SU(2)`-world content with a factor has a Higgs-branch witness.** -/
theorem s2_hasWitness {fs : List Factor} {c : List SHyper} (hS : InSU2World fs c)
    (hff : FlavorFree fs c) (hpos : 0 < fs.length) : HasHiggsWitness fs c := by
  have C := Su2Ctx.of hS hff
  obtain ⟨k, hk, hT⟩ := s2_exT C hpos
  refine (s2QM C).hasWitness (s2Q fs c) ⟨k, false⟩ (s2ss k) ⟨by rw [s2Γ_ne]; exact hk, ?_⟩
    (s2_closed C hk) (s2_walk C hk hT) (s2_nodeFlat C)
  intro t ht; simp only [s2ss, List.mem_cons, List.not_mem_nil, or_false] at ht
  rw [s2Γ_ne]; rcases ht with rfl | rfl | rfl <;> exact hk

end N2.HU
