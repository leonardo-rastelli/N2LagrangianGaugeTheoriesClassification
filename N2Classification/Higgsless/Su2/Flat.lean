import N2Classification.Higgsless.Su2.QM

/-!
# F-flatness of the GHZ configuration (`su2_`)

`s2_nodeFlat`: `NodeFlat` of `s2QM` at `s2Q`.  The node pairing at a factor `a` is a sum over the
hypers (`s2_NF_sum`): a trifundamental leg at `a` gives `σ κ` (`su2_legP/Q/R`), the doublet of a
handle `cm`, a `½(2)` `cd`, a triplet `0`.  Summing with the node types (`Su2Ctx.node`): two
trifundamental legs (signs `+1`, `−1`), one leg and a handle (`κ + cm + cd = 0`), or a triplet.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## Sums -/

/-- `n · x`. -/
def s2rep (n : Nat) (x : GI) : GI := fsum n fun _ => x

theorem s2_fsum_pairs (g : Nat → GI) : ∀ N, fsum (2 * N) g = fsum N fun k => g (2 * k) + g (2 * k + 1)
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, fsum_succ, fsum_succ, s2_fsum_pairs g N,
      fsum_succ]
    grind

theorem s2_fsum_ind (x : GI) (P : Nat → Prop) [DecidablePred P] : ∀ N,
    fsum N (fun k => if P k then x else 0) = s2rep (ssum N fun k => if P k then 1 else 0) x
  | 0 => rfl
  | N + 1 => by
    rw [fsum_succ, s2_fsum_ind x P N, ssum_succ]
    by_cases h : P N
    · simp only [h, if_true]; unfold s2rep; rw [fsum_succ]
    · simp only [h, if_false]; unfold s2rep; simp only [Nat.add_zero]; grind

theorem s2_lsum_ssum (c : List SHyper) (f : SHyper → Nat) :
    lsum (c.map f) = ssum c.length fun k => f (hy c k) := by
  unfold ssum
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < c.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  show f c[i] = f (c.getD i dH)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-! ## Moments -/

section
variable {fs : List Factor} {c : List SHyper}

theorem s2_mom_even (Q : Config GI) {k : Nat} (hk : k < c.length) :
    mom (s2Γ fs c) Q (2 * k) = su2Mso (Q k) := by
  funext r t
  unfold mom
  rw [s2Γ_ne, fsum_single hk (fun e he hek => by
    unfold emom; rw [s2Γ_eso _ _ he, s2Γ_esp _ _ he]; rw [if_neg (by omega), if_neg (by omega)]
    grind)]
  unfold emom; rw [s2Γ_eso _ _ hk, s2Γ_esp _ _ hk, if_pos rfl, if_neg (by omega), s2_dim_odd]
  unfold su2Mso; grind

theorem s2_mom_odd (Q : Config GI) {k : Nat} (hk : k < c.length) :
    mom (s2Γ fs c) Q (2 * k + 1) = su2Msp ((s2Γ fs c).dim (2 * k)) (Q k) := by
  funext r t
  unfold mom
  rw [s2Γ_ne, fsum_single hk (fun e he hek => by
    unfold emom; rw [s2Γ_eso _ _ he, s2Γ_esp _ _ he]; rw [if_neg (by omega), if_neg (by omega)]
    grind)]
  unfold emom; rw [s2Γ_eso _ _ hk, s2Γ_esp _ _ hk, if_neg (by omega), if_pos rfl]
  unfold su2Msp; grind

end

/-! ## The contribution of one hyper -/

/-- Handle values. -/
def s2cm (A : Nat) : GI := fro 2 (su2Kp A) (su2Msp 3 su2Qm)
def s2cd (A : Nat) : GI := fro 2 (su2Kp A) (su2Msp 1 su2Qd)

section
variable {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c)
include C

/-- The `NF` summand of node `v`. -/
def s2g (a A v : Nat) : GI :=
  (if (s2QM C).slot v = a then fro ((s2Γ fs c).dim v) ((s2QM C).Kn v A) (mom (s2Γ fs c) (s2Q fs c) v)
    else 0) +
  (if (s2QM C).s4 v = true ∧ (s2QM C).slot2 v = a then
    fro ((s2Γ fs c).dim v) (so4Xc A) (mom (s2Γ fs c) (s2Q fs c) v) else 0)

theorem s2_term {k : Nat} (hk : k < c.length) {a : Nat} (ha : a < fs.length) {A : Nat}
    (hA : A < 9) :
    s2g C a A (2 * k) + s2g C a A (2 * k + 1) =
      (if s2T fs c k = true ∧ a ∈ s2Dl fs c k then su2sg (s2σ fs c k a) * su2κ A else 0) +
      (if s2T fs c k = false ∧ s2M fs c k = true ∧ s2p fs c k = a then s2cm A else 0) +
      (if s2T fs c k = false ∧ s2M fs c k = false ∧ s2p fs c k = a then s2cd A else 0) := by
  unfold s2g
  rw [s2_mom_even _ hk, s2_mom_odd _ hk]
  show ((if s2slot fs c (2 * k) = a then fro _ ((s2QM C).Kn (2 * k) A) _ else 0) +
    (if s2s4 fs c (2 * k) = true ∧ s2r fs c (2 * k / 2) = a then _ else 0)) +
    ((if s2slot fs c (2 * k + 1) = a then fro _ ((s2QM C).Kn (2 * k + 1) A) _ else 0) +
    (if s2s4 fs c (2 * k + 1) = true ∧ s2r fs c ((2 * k + 1) / 2) = a then _ else 0)) = _
  have hKo : (s2QM C).Kn (2 * k + 1) A = su2Kp A := by
    show (if s2s4 fs c (2 * k + 1) then _ else if (s2Γ fs c).so (2 * k + 1) then _ else
      mmul ((s2Γ fs c).dim (2 * k + 1)) Jm ((nodeM fs (s2slot fs c (2 * k + 1))
        (if (2 * k + 1) % 2 = 1 then [1] else [2])).gen A)) = _
    rw [s2_s4_odd, s2_so_odd, s2_dim_odd, if_pos (s2_odd k), s2_nodeM_odd C hk]; rfl
  rw [hKo, s2_slot_odd, s2_s4_odd, s2_slot_even, s2_s4_even, s2_div_even, s2_dim_odd]
  simp only [Bool.false_eq_true, false_and, if_false]
  have hQ : s2Q fs c k = if s2T fs c k then su2Qt (s2σ fs c k (s2p fs c k))
      (s2σ fs c k (s2q fs c k)) (s2σ fs c k (s2r fs c k))
      else if s2M fs c k then su2Qm else su2Qd := rfl
  cases hT : s2T fs c k
  · rw [hQ, hT]
    have hKe : (s2QM C).Kn (2 * k) A = (nodeM fs (s2slot fs c (2 * k)) [2]).gen A := by
      show (if s2s4 fs c (2 * k) then _ else if (s2Γ fs c).so (2 * k) then
        (nodeM fs (s2slot fs c (2 * k)) (if (2 * k) % 2 = 1 then [1] else [2])).gen A else _) = _
      rw [s2_s4_even, hT, s2_so_even]
      simp only [Bool.false_eq_true, if_false, if_true]
      rw [if_neg (show ¬ (2 * k) % 2 = 1 by omega)]
    rw [hKe, s2_dim_even, hT]
    cases hM : s2M fs c k
    · simp only [Bool.false_eq_true, if_false, true_and, and_true, false_and]
      rw [if_neg (by omega)]
      by_cases hp : s2p fs c k = a
      · rw [if_pos hp, if_pos hp]; unfold s2cd; grind
      · rw [if_neg hp, if_neg hp]; grind
    · simp only [Bool.false_eq_true, if_false, if_true, true_and, and_true, false_and]
      have ht := s2_M_facts C hk hT hM
      rw [s2_nodeM_M C hk hT hM]
      have h0 : fro 3 ((vecM 3).gen A) (su2Mso su2Qm) = 0 := su2_legMt A hA
      by_cases hta : s2t fs c k = a
      · rw [if_pos hta, h0]
        by_cases hp : s2p fs c k = a
        · rw [if_pos hp, if_pos hp]; unfold s2cm; grind
        · rw [if_neg hp, if_neg hp]; grind
      · rw [if_neg hta]
        by_cases hp : s2p fs c k = a
        · rw [if_pos hp, if_pos hp]; unfold s2cm; grind
        · rw [if_neg hp, if_neg hp]; grind
  · rw [hQ, hT]
    obtain ⟨_, hD, hpq, hqr, hr, _⟩ := s2_T_facts C hk hT
    have hKe : (s2QM C).Kn (2 * k) A = so4Xb A := by
      show (if s2s4 fs c (2 * k) then so4Xb A else _) = _
      rw [s2_s4_even, hT]; rfl
    rw [hKe, s2_dim_even, hT]
    simp only [if_true, true_and, Bool.true_eq_false, false_and, if_false]
    rw [hD]
    have eP := su2_legP (s2σ fs c k (s2p fs c k)) (s2σ fs c k (s2q fs c k)) (s2σ fs c k (s2r fs c k)) A hA
    have eQ := su2_legQ (s2σ fs c k (s2p fs c k)) (s2σ fs c k (s2q fs c k)) (s2σ fs c k (s2r fs c k)) A hA
    have eR := su2_legR (s2σ fs c k (s2p fs c k)) (s2σ fs c k (s2q fs c k)) (s2σ fs c k (s2r fs c k)) A hA
    rw [eP, eQ, eR]
    by_cases hap : a = s2p fs c k
    · subst hap
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by simp)]; grind
    by_cases haq : a = s2q fs c k
    · subst haq
      rw [if_pos rfl, if_neg (by omega), if_neg (Ne.symm hap), if_pos (by simp)]; grind
    by_cases har : a = s2r fs c k
    · subst har
      rw [if_neg (by omega), if_pos rfl, if_neg (Ne.symm hap), if_pos (by simp)]; grind
    rw [if_neg (Ne.symm haq), if_neg (Ne.symm har), if_neg (Ne.symm hap),
      if_neg (by simp; omega)]; grind

/-! ## Counting -/

theorem s2_iMd {k : Nat} (hk : k < c.length) {a : Nat} :
    su2iMd fs.length (hy c k) a =
      if s2T fs c k = false ∧ s2M fs c k = true ∧ s2p fs c k = a then 1 else 0 := by
  unfold su2iMd
  rcases s2_cases C hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [h1, h2] <;>
    rw [show su2Tl fs.length (hy c k) = s2Tl fs c k from rfl,
      show su2Dl fs.length (hy c k) = s2Dl fs c k from rfl, h3, h4] <;>
    by_cases hpa : s2p fs c k = a <;> simp [hpa]

theorem s2_iD {k : Nat} (hk : k < c.length) {a : Nat} :
    su2iD fs.length (hy c k) a =
      if s2T fs c k = false ∧ s2M fs c k = false ∧ s2p fs c k = a then 1 else 0 := by
  unfold su2iD
  rcases s2_cases C hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [h1, h2] <;>
    rw [show su2Tl fs.length (hy c k) = s2Tl fs c k from rfl,
      show su2Dl fs.length (hy c k) = s2Dl fs c k from rfl, h3, h4] <;>
    by_cases hpa : s2p fs c k = a <;> simp [hpa]

theorem s2_iT {k : Nat} (hk : k < c.length) {a : Nat} :
    su2iT fs.length (hy c k) a = if s2T fs c k = true ∧ a ∈ s2Dl fs c k then 1 else 0 := by
  unfold su2iT
  rcases s2_cases C hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [h1] <;>
    rw [show su2Tl fs.length (hy c k) = s2Tl fs c k from rfl,
      show su2Dl fs.length (hy c k) = s2Dl fs c k from rfl, h3, h4] <;> simp

theorem s2_N3 {a : Nat} : su2N3 fs c a =
    ssum c.length fun k => if s2T fs c k = false ∧ s2M fs c k = true ∧ s2p fs c k = a then 1 else 0 := by
  unfold su2N3; rw [s2_lsum_ssum]
  unfold ssum; congr 1; apply List.map_congr_left
  intro k hk; exact s2_iMd C (List.mem_range.mp hk)

theorem s2_N1 {a : Nat} : su2N1 fs c a =
    ssum c.length fun k => if s2T fs c k = false ∧ s2M fs c k = false ∧ s2p fs c k = a then 1 else 0 := by
  unfold su2N1; rw [s2_lsum_ssum]
  unfold ssum; congr 1; apply List.map_congr_left
  intro k hk; exact s2_iD C (List.mem_range.mp hk)

theorem s2_N4 {a : Nat} : su2N4 fs c a =
    ssum c.length fun k => if s2T fs c k = true ∧ a ∈ s2Dl fs c k then 1 else 0 := by
  unfold su2N4; rw [s2_lsum_ssum]
  unfold ssum; congr 1; apply List.map_congr_left
  intro k hk; exact s2_iT C (List.mem_range.mp hk)

end

theorem s2_ssum_zero {f : Nat → Nat} : ∀ {n : Nat}, (∀ k < n, f k = 0) → ssum n f = 0
  | 0, _ => rfl
  | n + 1, h => by rw [ssum_succ, s2_ssum_zero (fun k hk => h k (by omega)), h n (by omega)]

theorem s2_ssum_ge {f : Nat → Nat} : ∀ {n j : Nat}, j < n → f j ≤ ssum n f
  | 0, _, h => absurd h (by omega)
  | n + 1, j, h => by
    rw [ssum_succ]
    by_cases hj : j = n
    · subst hj; omega
    · have := s2_ssum_ge (f := f) (n := n) (j := j) (by omega); omega

theorem s2_first_count {fs : List Factor} {c : List SHyper} (a : Nat) :
    (ssum c.length fun k => if (s2T fs c k = true ∧ a ∈ s2Dl fs c k) ∧ s2σ fs c k a = true then 1 else 0) =
      if (ssum c.length fun k => if s2T fs c k = true ∧ a ∈ s2Dl fs c k then 1 else 0) = 0 then 0 else 1 := by
  unfold s2σ s2first
  cases hf : (List.range c.length).find? (fun k => s2T fs c k && decide (a ∈ s2Dl fs c k)) with
  | none =>
    have hn := List.find?_eq_none.mp hf
    have h0 : ∀ k < c.length, ¬ (s2T fs c k = true ∧ a ∈ s2Dl fs c k) := fun k hk h => by
      have := hn k (List.mem_range.mpr hk); simp [h.1, h.2] at this
    rw [s2_ssum_zero (fun k hk => by rw [if_neg (fun h => h0 k hk h.1)]),
      s2_ssum_zero (fun k hk => by rw [if_neg (h0 k hk)])]; rfl
  | some k0 =>
    have hk0 := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hk0' := List.mem_range.mp hk0
    rw [ssum_single (j := k0) hk0' (fun k _ hkk => by
      rw [if_neg]; simp only [beq_iff_eq, Option.some.injEq]; intro h; exact hkk h.2.symm)]
    simp only [hq, and_self, beq_self_eq_true, if_true]
    have : (ssum c.length fun k => if s2T fs c k = true ∧ a ∈ s2Dl fs c k then 1 else 0) ≠ 0 := by
      have := s2_ssum_ge (f := fun k => if s2T fs c k = true ∧ a ∈ s2Dl fs c k then 1 else 0) hk0'
      simp only [hq, and_self, if_true] at this; omega
    rw [if_neg this]

theorem s2rep_zero (x : GI) : s2rep 0 x = 0 := rfl
theorem s2rep_one (x : GI) : s2rep 1 x = x := by unfold s2rep; rw [fsum_succ, fsum_zero]; grind
theorem s2rep_two (x : GI) : s2rep 2 x = x + x := by
  unfold s2rep; rw [fsum_succ, fsum_succ, fsum_zero]; grind

/-- **The GHZ configuration is F-flat.** -/
theorem s2_nodeFlat {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c) :
    (s2QM C).NodeFlat (s2Q fs c) := by
  intro a ha A hA
  rw [s2_A1 C ha] at hA
  have hA9 : A < 9 := hA
  show fsum (2 * c.length) (fun v => s2g C a A v) = 0
  rw [s2_fsum_pairs, fsum_congr _ (fun k hk => s2_term C hk ha hA9), fsum_add, fsum_add]
  -- the handle parts
  rw [s2_fsum_ind (s2cm A) (fun k => s2T fs c k = false ∧ s2M fs c k = true ∧ s2p fs c k = a),
    s2_fsum_ind (s2cd A) (fun k => s2T fs c k = false ∧ s2M fs c k = false ∧ s2p fs c k = a),
    ← s2_N3 C, ← s2_N1 C]
  -- the trifundamental part
  have hT : (fsum c.length fun k => if s2T fs c k = true ∧ a ∈ s2Dl fs c k then
      su2sg (s2σ fs c k a) * su2κ A else 0) =
      s2rep (su2N4 fs c a) (- su2κ A) + s2rep (if su2N4 fs c a = 0 then 0 else 1) (su2κ A + su2κ A) := by
    rw [fsum_congr _ (fun k _ => (show (if s2T fs c k = true ∧ a ∈ s2Dl fs c k then
        su2sg (s2σ fs c k a) * su2κ A else 0) =
        (if s2T fs c k = true ∧ a ∈ s2Dl fs c k then - su2κ A else 0) +
        (if (s2T fs c k = true ∧ a ∈ s2Dl fs c k) ∧ s2σ fs c k a = true then su2κ A + su2κ A else 0)
        by
          by_cases h : s2T fs c k = true ∧ a ∈ s2Dl fs c k
          · cases hs : s2σ fs c k a
            · simp only [h, and_self, if_true, Bool.false_eq_true, and_false, if_false, su2sg]; grind
            · simp only [h, and_self, if_true, su2sg]; grind
          · simp only [h, false_and, if_false]; grind)), fsum_add,
      s2_fsum_ind _ (fun k => s2T fs c k = true ∧ a ∈ s2Dl fs c k),
      s2_fsum_ind _ (fun k => (s2T fs c k = true ∧ a ∈ s2Dl fs c k) ∧ s2σ fs c k a = true),
      s2_first_count, ← s2_N4 C]
  rw [hT]
  have hH := su2_legH A hA9
  rcases C.node ha with ⟨h1, h3, h4, _⟩ | ⟨h1, h3, h4, _⟩ | ⟨h1, h3, h4, _⟩ <;>
    rw [h1, h3, h4] <;> simp only [s2rep_zero, s2rep_one, s2rep_two, if_true, if_false,
      show (2 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ 0 by omega, s2cm, s2cd] <;> grind

end N2.HU
