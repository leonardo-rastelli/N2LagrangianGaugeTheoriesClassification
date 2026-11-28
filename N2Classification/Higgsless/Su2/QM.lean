import N2Classification.Higgsless.Su2.Model

/-!
# The `QModel4` of a flavor-free `SU(2)`-world content (`su2_`)
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section
variable {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c)
include C

theorem s2_lt {v : Nat} (hv : v < 2 * c.length) : v / 2 < c.length := by omega

theorem s2_slot_le {v : Nat} (hv : v < 2 * c.length) : s2slot fs c v ≤ fs.length := by
  have hk := s2_lt C hv
  rcases s2_split v with e | e <;> rw [e]
  · rw [s2_slot_even]
    cases hT : s2T fs c (v / 2)
    · cases hM : s2M fs c (v / 2)
      · simp
      · simp only [Bool.false_eq_true, if_false, if_true]
        exact Nat.le_of_lt (s2_M_facts C hk hT hM).2.2.1
    · simp only [if_true]; have := s2_T_facts C hk hT; omega
  · rw [s2_slot_odd]; exact Nat.le_of_lt (s2_p_lt C hk)

theorem s2_modelled {k : Nat} (hk : k < c.length) : Modelled fs (hy c k) := by
  have hm := s2_hy_mem C hk
  refine ⟨C.valid _ hm, C.half _ hm, fun b hb => ?_, ?_⟩
  · unfold hmod
    rw [s2_A1 C hb]
    have := C.hw _ hm b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e | e <;> rw [e] <;> decide
  · have hodd := su2_Dl_odd C.hA (C.valid _ hm) (C.half _ hm) (C.hw _ hm)
    unfold nAsym
    have hodd' : ssum fs.length (fun a => if (wAt (hy c k) a == [1]) = true then 1 else 0) % 2 = 1 := by
      rw [su2_ssum_count]; exact hodd
    have e : ssum fs.length (fun b => if (mdl fs (hy c k) b).asym then 1 else 0) =
        ssum fs.length (fun a => if (wAt (hy c k) a == [1]) = true then 1 else 0) := by
      unfold ssum; congr 1
      apply List.map_congr_left
      intro b hb
      have hb := List.mem_range.mp hb
      unfold mdl hmod
      rw [s2_A1 C hb]
      have := C.hw _ hm b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e | e <;> rw [e] <;> decide
    rw [e]; exact hodd'

theorem s2_nodeM_odd {k : Nat} (hk : k < c.length) :
    nodeM fs (s2slot fs c (2 * k + 1)) [1] = a1M := by
  rw [s2_slot_odd]; unfold nodeM; rw [if_pos (s2_p_lt C hk), s2_A1 C (s2_p_lt C hk)]; rfl

theorem s2_nodeM_M {k : Nat} (hk : k < c.length) (hT : s2T fs c k = false)
    (hM : s2M fs c k = true) : nodeM fs (s2slot fs c (2 * k)) [2] = vecM 3 := by
  rw [s2_slot_even, hT, hM]; simp only [Bool.false_eq_true, if_false, if_true]
  have ht := (s2_M_facts C hk hT hM).2.2.1
  unfold nodeM; rw [if_pos ht, s2_A1 C ht]; rfl

theorem s2_nodeM_D {k : Nat} (hT : s2T fs c k = false) (hM : s2M fs c k = false) (w : List Nat) :
    nodeM fs (s2slot fs c (2 * k)) w = trivM := by
  rw [s2_slot_even, hT, hM]; simp [nodeM]

end

/-- **The `QModel4`.** -/
def s2QM {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c) : QModel4 (s2Γ fs c) fs c where
  nV := 2 * c.length
  slot := s2slot fs c
  slot2 v := s2r fs c (v / 2)
  s4 := s2s4 fs c
  w v := if v % 2 = 1 then [1] else [2]
  he e := e
  wf := ⟨fun e he => by
      rw [s2Γ_ne] at he; rw [s2Γ_eso _ _ he, s2Γ_esp _ _ he]
      exact ⟨s2_so_even e, s2_so_odd e⟩,
    fun v hv => by
      rcases s2_split v with e | e
      · rw [e, s2_so_even] at hv; cases hv
      · rw [e, s2_dim_odd]⟩
  bnd e he := by
    rw [s2Γ_ne] at he; rw [s2Γ_eso _ _ he, s2Γ_esp _ _ he]; omega
  slot_le v hv := s2_slot_le C hv
  virt v hv hs := by
    have hk := s2_lt C hv
    rcases s2_split v with e | e <;> rw [e] at hs ⊢
    · rw [s2_slot_even] at hs; rw [s2_dim_even]
      cases hT : s2T fs c (v / 2)
      · cases hM : s2M fs c (v / 2)
        · rfl
        · rw [hT, hM] at hs; simp only [Bool.false_eq_true, if_false, if_true] at hs
          have := (s2_M_facts C hk hT hM).2.2.1; omega
      · rw [hT] at hs; simp only [if_true] at hs; have := s2_T_facts C hk hT; omega
    · rw [s2_slot_odd] at hs; have := s2_p_lt C hk; omega
  s4_ok v hv h4 := by
    have hk := s2_lt C hv
    rcases s2_split v with e | e <;> rw [e] at h4 ⊢
    · rw [s2_s4_even] at h4
      obtain ⟨_, _, h1, h2, h3, _⟩ := s2_T_facts C hk h4
      refine ⟨s2_so_even _, by rw [s2_dim_even, h4]; rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [s2_slot_even, h4]; simp only [if_true]; omega
      · rw [s2_div_even]; exact h3
      · rw [s2_slot_even, h4, s2_div_even]; simp only [if_true]; omega
      · rw [s2_slot_even, h4]; simp only [if_true]; exact s2_A1 C (by omega)
      · rw [s2_div_even]; exact s2_A1 C h3
    · rw [s2_s4_odd] at h4; cases h4
  he_lt e he := by rw [s2Γ_ne] at he; exact he
  he_inj _ _ _ _ h := h
  ends e he := by
    rw [s2Γ_ne] at he; rw [s2Γ_eso _ _ he, s2Γ_esp _ _ he, s2_slot_even, s2_slot_odd]
    cases hT : s2T fs c e
    · cases hM : s2M fs c e
      · simp only [Bool.false_eq_true, if_false]; have := s2_p_lt C he; omega
      · simp only [Bool.false_eq_true, if_false, if_true]
        exact Ne.symm (s2_M_facts C he hT hM).2.2.2.1
    · simp only [if_true]; have := s2_T_facts C he hT; omega
  ends2 e he h4 := by
    rw [s2Γ_ne] at he; rw [s2Γ_eso _ _ he] at h4 ⊢; rw [s2Γ_esp _ _ he, s2_slot_odd, s2_div_even]
    rw [s2_s4_even] at h4
    have := s2_T_facts C he h4; omega
  modl e he := by rw [s2Γ_ne] at he; exact s2_modelled C he
  w_so e he h4 hs := by
    rw [s2Γ_ne] at he; rw [s2Γ_eso _ _ he] at h4 hs ⊢
    rw [s2_s4_even] at h4
    rw [if_neg (by omega)]
    cases hM : s2M fs c e
    · rw [s2_slot_even, h4, hM] at hs; simp at hs
    · rw [s2_slot_even, h4, hM]; simp only [Bool.false_eq_true, if_false, if_true]
      exact (s2_M_facts C he h4 hM).2.2.2.2.2
  w_s4 e he h4 := by
    rw [s2Γ_ne] at he; rw [s2Γ_eso _ _ he] at h4 ⊢
    rw [s2_s4_even] at h4
    obtain ⟨_, _, _, _, _, _, wq, wr⟩ := s2_T_facts C he h4
    rw [s2_slot_even, h4, s2_div_even]; exact ⟨wq, wr⟩
  w_sp e he _ := by
    rw [s2Γ_ne] at he; rw [s2Γ_esp _ _ he, s2_slot_odd, if_pos (s2_odd e)]
    rcases s2_cases C he with ⟨_, _, _, hD⟩ | ⟨_, _, _, hD⟩ | ⟨_, _, _, hD⟩ <;>
      exact (s2_w_mem C he (x := s2p fs c e) (by rw [hD]; simp)).2
  triv e he b hb h1 h2 h3 := by
    rw [s2Γ_ne] at he
    rw [s2Γ_eso _ _ he] at h1 h3; rw [s2Γ_esp _ _ he, s2_slot_odd] at h2
    rw [s2_slot_even] at h1; rw [s2_s4_even, s2_div_even] at h3
    apply s2_triv C he hb
    · cases hT : s2T fs c e
      · cases hM : s2M fs c e
        · rw [(s2_D_facts C he hT hM).2.1]; simpa using h2
        · rw [(s2_M_facts C he hT hM).2.1]; simpa using h2
      · rw [(s2_T_facts C he hT).2.1]; rw [hT] at h1; simp only [if_true] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨h2, h1, h3 hT⟩
    · cases hT : s2T fs c e
      · cases hM : s2M fs c e
        · rw [(s2_D_facts C he hT hM).1]; simp
        · rw [(s2_M_facts C he hT hM).1]; rw [hT, hM] at h1
          simp only [Bool.false_eq_true, if_false, if_true] at h1; simpa using h1
      · rw [(s2_T_facts C he hT).1]; simp
  ndim v hv h4 := by
    have hk := s2_lt C hv
    rcases s2_split v with e | e <;> rw [e] at h4 ⊢
    · rw [if_neg (by omega), s2_dim_even]
      rw [s2_s4_even] at h4; rw [h4]
      cases hM : s2M fs c (v / 2)
      · rw [s2_nodeM_D C h4 hM]; simp [trivM]
      · rw [s2_nodeM_M C hk h4 hM]; simp [vecM]
    · rw [if_pos (s2_odd _), s2_dim_odd, s2_nodeM_odd C hk]; rfl
  nform v hv h4 := by
    have hk := s2_lt C hv
    rcases s2_split v with e | e <;> rw [e] at h4 ⊢
    · rw [if_neg (by omega), s2_dim_even]
      rw [s2_s4_even] at h4; rw [h4]
      unfold Pf; rw [s2_so_even]
      cases hM : s2M fs c (v / 2)
      · rw [s2_nodeM_D C h4 hM]; simp only [Bool.false_eq_true, if_false, if_true]
        intro r hr t ht; simp [trivM, one]; omega
      · rw [s2_nodeM_M C hk h4 hM]; exact MEq.refl _ _ _
    · rw [if_pos (s2_odd _), s2_nodeM_odd C hk]; unfold Pf; rw [s2_so_odd]; exact MEq.refl _ _ _
  npres v hv h4 hs A hA := by
    have hk := s2_lt C hv
    rcases s2_split v with e | e <;> rw [e] at h4 hs hA ⊢
    · rw [if_neg (by omega), s2_dim_even]
      rw [s2_s4_even] at h4; rw [h4]
      unfold Pf; rw [s2_so_even]
      cases hM : s2M fs c (v / 2)
      · rw [s2_slot_even, h4, hM] at hs; simp at hs
      · rw [s2_nodeM_M C hk h4 hM]
        rw [s2_slot_even, h4, hM] at hA; simp only [Bool.false_eq_true, if_false, if_true] at hA
        rw [s2_A1 C (s2_M_facts C hk h4 hM).2.2.1] at hA
        obtain ⟨M, hM', _, _, _, hp⟩ := rm_A1_adj
        have e3 : irrepOf (.A 1) [2] = some (vecM 3) := rfl
        rw [e3] at hM'; cases hM'
        simp only [if_true]
        exact hp A hA
    · rw [if_pos (s2_odd _), s2_dim_odd, s2_nodeM_odd C hk]
      unfold Pf; rw [s2_so_odd]
      rw [s2_slot_odd, s2_A1 C (s2_p_lt C hk)] at hA
      obtain ⟨M, hM', _, _, _, hp⟩ := rm_A1_fund
      rw [irrepOf_a1] at hM'; cases hM'
      exact hp A hA

end N2.HU
