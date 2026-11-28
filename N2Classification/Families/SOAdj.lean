import N2Classification.Families.SUAdj
import N2Classification.Families.SODual
import N2Classification.Families.SOCas

/-!
# `B n`, `D n`: highest root, adjoint, Frobenius–Schur parities, a one-factor comparison

* `highestRoot = e₁ + e₂`, `adjoint = ω₂` for `B n` (`n ≥ 4`) and `D n` (`n ≥ 5`);
* `⟨ω₁, 2ρ^∨⟩` and `⟨ω₂, 2ρ^∨⟩` are even, so `ω₁, 2ω₁, ω₂` are not pseudoreal;
* `dimNum_factor`: if `a ≤ b`, then for every coroot `c`,
  `dimNum a · ⟨b+ρ, c⟩ ≤ dimNum b · ⟨a+ρ, c⟩`.
-/

namespace N2

/-! ## Highest roots -/

theorem getLastD_cons_append_single {α : Type} (a b d : α) (l : List α) :
    (a :: (l ++ [b])).getLastD d = b := by
  rw [← List.cons_append, getLastD_append']; rfl

theorem highestRoot_B (m : Nat) : (B (m + 2)).highestRoot = 1 :: List.replicate (m + 1) 2 := by
  simp only [SimpleData.highestRoot, SimpleData.roots, B]
  show ((rootsB (m + 1)).map (0 :: ·) ++ rootBlockB (m + 2)).getLastD [] = _
  rw [getLastD_append']
  simp only [rootBlockB]
  rw [getLastD_cons_append_single]

theorem highestRoot_D (m : Nat) : (D (m + 3)).highestRoot = 1 :: spD (m + 2) := by
  simp only [SimpleData.highestRoot, SimpleData.roots, D]
  show ((rootsD (m + 2)).map (0 :: ·) ++ blockD (m + 3)).getLastD [] = _
  rw [getLastD_append']
  simp only [blockD]
  rw [getLastD_cons_append_single]

/-! ## Pairings with a Cartan matrix given by a function -/

theorem zipWith_map_map (l : List Nat) (g : Nat → Nat) (h : Nat → Int) :
    List.zipWith (fun (b : Nat) (x : Int) => (b : Int) * x) (l.map g) (l.map h) =
      l.map (fun j => (g j : Int) * h j) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

theorem pairing_chain (n : Nat) (f : Nat → Nat → Int) (θ : Nat → Nat) (i : Nat) (hi : i < n) :
    pairing (chainCartan n f) ((List.range n).map θ) i =
      isum ((List.range n).map fun j => (θ j : Int) * f i j) := by
  unfold pairing
  have hrow : (chainCartan n f).getD i [] = (List.range n).map (f i) := by
    simp [chainCartan, hi]
  simp only [hrow]
  rw [zipWith_map_map]; rfl

theorem isum_three (n a b c : Nat) (F : Nat → Int) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hF : ∀ j, j < n → j ≠ a → j ≠ b → j ≠ c → F j = 0) :
    isum ((List.range n).map F) = F a + F b + F c := by
  rw [List.map_congr_left (g := fun j => (if j = a then F a else 0) +
      ((if j = b then F b else 0) + (if j = c then F c else 0))) (by
    intro j hj
    have hj := List.mem_range.mp hj
    by_cases h1 : j = a
    · subst h1; simp [hab, hac]
    · by_cases h2 : j = b
      · subst h2; simp [h1, hbc]
      · by_cases h3 : j = c
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, hF j hj h1 h2 h3])]
  rw [isum_map_add, isum_map_add, isum_map_ite _ List.nodup_range, isum_map_ite _ List.nodup_range,
    isum_map_ite _ List.nodup_range]
  simp [ha, hb, hc]; omega

theorem isum_four (n a b c d : Nat) (F : Nat → Int) (ha : a < n) (hb : b < n) (hc : c < n)
    (hd : d < n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hF : ∀ j, j < n → j ≠ a → j ≠ b → j ≠ c → j ≠ d → F j = 0) :
    isum ((List.range n).map F) = F a + F b + F c + F d := by
  rw [List.map_congr_left (g := fun j => (if j = a then F a else 0) +
      ((if j = b then F b else 0) + ((if j = c then F c else 0) + (if j = d then F d else 0)))) (by
    intro j hj
    have hj := List.mem_range.mp hj
    by_cases h1 : j = a
    · subst h1; simp [hab, hac, had]
    · by_cases h2 : j = b
      · subst h2; simp [h1, hbc, hbd]
      · by_cases h3 : j = c
        · subst h3; simp [h1, h2, hcd]
        · by_cases h4 : j = d
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4, hF j hj h1 h2 h3 h4])]
  rw [isum_map_add, isum_map_add, isum_map_add, isum_map_ite _ List.nodup_range,
    isum_map_ite _ List.nodup_range, isum_map_ite _ List.nodup_range, isum_map_ite _ List.nodup_range]
  simp [ha, hb, hc, hd]; omega

/-! ## Adjoint -/

theorem adjoint_B (m : Nat) : (B (m + 4)).adjoint = w1 (m + 4) 1 1 := by
  unfold SimpleData.adjoint
  rw [show m + 4 = (m + 2) + 2 from rfl, highestRoot_B, rank_B]
  have hθ : 1 :: List.replicate (m + 2 + 1) 2 = wv (m + 2 + 2) (fun k => if k = 0 then 1 else 2) := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [wv, List.getElem_map, List.getElem_range]
    cases k with
    | zero => simp
    | succ k => simp
  rw [hθ]
  show List.map _ (List.range (m + 2 + 2)) = wv (m + 2 + 2) _
  unfold wv
  apply List.map_congr_left; intro i hi
  have hi := List.mem_range.mp hi
  simp only [B, cartanB]
  rw [pairing_chain _ _ _ i hi]
  have key : isum ((List.range (m + 4)).map fun j =>
      ((if j = 0 then 1 else 2 : Nat) : Int) *
        (if i = m + 4 - 2 ∧ j = m + 4 - 1 then -1 else if i = m + 4 - 1 ∧ j = m + 4 - 2 then -2
          else chain i j)) = if i = 1 then 1 else 0 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = m + 2 ∨ i = m + 3 ∨ (2 ≤ i ∧ i ≤ m + 1)) with
      h | h | h | h | ⟨h1, h2⟩
    · subst h
      rw [isum_three (m + 4) 0 1 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_three (m + 4) 0 1 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_three (m + 4) (m + 1) (m + 2) (m + 3) _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_three (m + 4) (m + 1) (m + 2) (m + 3) _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
      rw [isum_three (m + 4) t (t + 1) (t + 2) _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
  rw [show m + 2 + 2 = m + 4 from rfl, key]
  split <;> rfl

theorem adjoint_D (m : Nat) : (D (m + 5)).adjoint = w1 (m + 5) 1 1 := by
  unfold SimpleData.adjoint
  rw [show m + 5 = (m + 2) + 3 from rfl, highestRoot_D, rank_D]
  have hθ : 1 :: spD (m + 2 + 2) =
      wv (m + 2 + 3) (fun k => if k = 0 then 1 else if k + 2 ≥ m + 5 then 1 else 2) := by
    apply List.ext_getElem (by simp [spD])
    intro k h1 h2
    simp only [wv, List.getElem_map, List.getElem_range]
    cases k with
    | zero => simp
    | succ k =>
        simp only [List.getElem_cons_succ, spD]
        by_cases hk : k < m + 2
        · rw [List.getElem_append_left (by simpa using hk)]; simp; omega
        · rw [List.getElem_append_right (by simpa using hk)]
          simp only [List.length_replicate]
          have : k - (m + 2) = 0 ∨ k - (m + 2) = 1 := by simp [spD] at h1; omega
          rcases this with h | h <;> simp [h] <;> omega
  rw [hθ]
  show List.map _ (List.range (m + 2 + 3)) = wv (m + 2 + 3) _
  unfold wv
  apply List.map_congr_left; intro i hi
  have hi := List.mem_range.mp hi
  simp only [D, cartanD]
  rw [pairing_chain _ _ _ i hi]
  have key : isum ((List.range (m + 5)).map fun j =>
      ((if j = 0 then 1 else if j + 2 ≥ m + 5 then 1 else 2 : Nat) : Int) *
        (if i = j then 2
          else if (i = m + 5 - 1 ∧ j = m + 5 - 3) ∨ (i = m + 5 - 3 ∧ j = m + 5 - 1) then -1
          else if (i = m + 5 - 1 ∧ j = m + 5 - 2) ∨ (i = m + 5 - 2 ∧ j = m + 5 - 1) then 0
          else chain i j)) = if i = 1 then 1 else 0 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = m + 2 ∨ i = m + 3 ∨ i = m + 4 ∨ (2 ≤ i ∧ i ≤ m + 1)) with
      h | h | h | h | h | ⟨h1, h2⟩
    · subst h
      rw [isum_three (m + 5) 0 1 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_three (m + 5) 0 1 2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_four (m + 5) (m + 1) (m + 2) (m + 3) (m + 4) _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j _ h1 h2 h3 h4; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_three (m + 5) (m + 2) (m + 3) (m + 4) _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · subst h
      rw [isum_three (m + 5) (m + 2) (m + 3) (m + 4) _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
    · obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
      rw [isum_three (m + 5) t (t + 1) (t + 2) _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by intro j _ h1 h2 h3; simp only [chain]; grind)]
      simp only [chain]; grind
  rw [show m + 2 + 3 = m + 5 from rfl, key]
  split <;> rfl

/-! ## Target -/

theorem target_B (m : Nat) :
    (B (m + 4)).target = 2 * (dnB (w1 (m + 4) 1 1) * (B (m + 4)).casD (w1 (m + 4) 1 1)) := by
  unfold SimpleData.target SimpleData.ind
  rw [adjoint_B, dimNum_B _ _ (w1_length _ _ _)]

theorem target_D (m : Nat) :
    (D (m + 5)).target = 2 * (dnD (w1 (m + 5) 1 1) * (D (m + 5)).casD (w1 (m + 5) 1 1)) := by
  unfold SimpleData.target SimpleData.ind
  rw [adjoint_D, dimNum_D _ _ (w1_length _ _ _)]

/-! ## Frobenius–Schur parities -/

theorem dot_w1 : ∀ (n p x : Nat) (c : List Nat), p < n → dot (w1 n p x) c = x * c.getD p 0
  | 0, _, _, _, h => absurd h (by omega)
  | _ + 1, _, _, [], _ => by rw [dot_nil_right]; simp
  | n + 1, 0, x, y :: c, _ => by
      rw [w1_zero, dot, dot_comm, dot_replicate_zero]; simp
  | n + 1, p + 1, x, y :: c, h => by
      rw [w1_succ, dot, dot_w1 n p x c (by omega)]; simp

/-- Column sums: `∑_{c ∈ l} c_p`. -/
def colsum (p : Nat) (l : List (List Nat)) : Nat := lsum (l.map fun c => c.getD p 0)

theorem colsum_append (p : Nat) (l m : List (List Nat)) :
    colsum p (l ++ m) = colsum p l + colsum p m := by
  simp [colsum, lsum_append]

theorem colsum_cons (p : Nat) (c : List Nat) (l : List (List Nat)) :
    colsum p (c :: l) = c.getD p 0 + colsum p l := rfl

theorem colsum_map_succ (p a : Nat) (l : List (List Nat)) :
    colsum (p + 1) (l.map (a :: ·)) = colsum p l := by
  simp [colsum, List.map_map]; rfl

theorem colsum_map_zero (l : List (List Nat)) : colsum 0 (l.map (0 :: ·)) = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.map_cons, colsum_cons, ih]; rfl

theorem colsum_map_one (l : List (List Nat)) : colsum 0 (l.map (1 :: ·)) = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.map_cons, colsum_cons, ih, List.length_cons]; simp; omega

theorem colsum0_blockB (L : Nat) : colsum 0 (blockB (L + 2)) = 2 * L + 4 := by
  simp only [blockB, colsum_cons, colsum_append, colsum_map_one, blockB_length]
  simp [colsum, lsum]; omega

theorem colsum1_blockB (L : Nat) : colsum 1 (blockB (L + 3)) = 2 * L + 6 := by
  show colsum 1 ((1 :: List.replicate (L + 2) 0) ::
    ((blockB (L + 2)).map (1 :: ·) ++ [2 :: twoE (L + 2)])) = _
  rw [colsum_cons, colsum_append, colsum_map_succ 0 1, colsum0_blockB]
  simp [colsum, lsum, twoE]

theorem colsum0_corootsB (m : Nat) : colsum 0 (corootsB (m + 2)) = 2 * m + 4 := by
  show colsum 0 ((corootsB (m + 1)).map (0 :: ·) ++ blockB (m + 2)) = _
  rw [colsum_append, colsum_map_zero, colsum0_blockB]; omega

theorem colsum1_corootsB (m : Nat) : colsum 1 (corootsB (m + 3)) = 4 * m + 10 := by
  show colsum 1 ((corootsB (m + 2)).map (0 :: ·) ++ blockB (m + 3)) = _
  rw [colsum_append, colsum_map_succ, colsum0_corootsB, colsum1_blockB]; omega

theorem colsum0_blockD (L : Nat) : colsum 0 (blockD (L + 3)) = 2 * L + 4 := by
  simp only [blockD, colsum_cons, colsum_append, colsum_map_one, blockD_length]
  simp [colsum, lsum]; omega

theorem colsum1_blockD (L : Nat) : colsum 1 (blockD (L + 4)) = 2 * L + 6 := by
  show colsum 1 ((1 :: List.replicate (L + 3) 0) ::
    ((blockD (L + 3)).map (1 :: ·) ++ [1 :: spD (L + 3)])) = _
  rw [colsum_cons, colsum_append, colsum_map_succ 0 1, colsum0_blockD]
  simp [colsum, lsum, spD]

theorem colsum0_rootsD (m : Nat) : colsum 0 (rootsD (m + 3)) = 2 * m + 4 := by
  show colsum 0 ((rootsD (m + 2)).map (0 :: ·) ++ blockD (m + 3)) = _
  rw [colsum_append, colsum_map_zero, colsum0_blockD]; omega

theorem colsum1_rootsD (m : Nat) : colsum 1 (rootsD (m + 4)) = 4 * m + 10 := by
  show colsum 1 ((rootsD (m + 3)).map (0 :: ·) ++ blockD (m + 4)) = _
  rw [colsum_append, colsum_map_succ, colsum0_rootsD, colsum1_blockD]; omega

theorem height2rho_w1 (g : SimpleData) (n p x : Nat) (hp : p < n) :
    g.height2rho (w1 n p x) = x * colsum p g.coroots := by
  unfold SimpleData.height2rho colsum
  rw [← lsum_map_mul]
  apply lsum_map_congr; intro c _; exact dot_w1 n p x c hp

theorem pseudoreal_of_even (g : SimpleData) (w : List Nat) (h : g.height2rho w % 2 = 0) :
    g.pseudoreal w = false := by
  simp [SimpleData.pseudoreal, h]

theorem pseudoreal_B (m p x : Nat) (hp : p ≤ 1) (hx : x = 1 ∨ x = 2) :
    (B (m + 4)).pseudoreal (w1 (m + 4) p x) = false := by
  apply pseudoreal_of_even
  rw [height2rho_w1 _ _ _ _ (by omega)]
  show x * colsum p (corootsB (m + 4)) % 2 = 0
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · rw [colsum0_corootsB (m + 2)]; rcases hx with rfl | rfl <;> omega
  · rw [colsum1_corootsB (m + 1)]; rcases hx with rfl | rfl <;> omega

theorem pseudoreal_D (m p x : Nat) (hp : p ≤ 1) (hx : x = 1 ∨ x = 2) :
    (D (m + 5)).pseudoreal (w1 (m + 5) p x) = false := by
  apply pseudoreal_of_even
  rw [height2rho_w1 _ _ _ _ (by omega)]
  show x * colsum p (rootsD (m + 5)) % 2 = 0
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · rw [colsum0_rootsD (m + 2)]; rcases hx with rfl | rfl <;> omega
  · rw [colsum1_rootsD (m + 1)]; rcases hx with rfl | rfl <;> omega

/-! ## One-factor comparison of Weyl numerators -/

theorem dimNum_factor (g : SimpleData) {a b : List Nat} (h : LeP a b) {c : List Nat}
    (hc : c ∈ g.coroots) :
    g.dimNum a * dot (b.map (· + 1)) c ≤ g.dimNum b * dot (a.map (· + 1)) c := by
  unfold SimpleData.dimNum
  have hp := List.perm_cons_erase hc
  rw [lprod_perm (hp.map (fun c => dot (a.map (· + 1)) c)),
    lprod_perm (hp.map (fun c => dot (b.map (· + 1)) c))]
  simp only [List.map_cons, lprod]
  have hab : LeP (a.map (· + 1)) (b.map (· + 1)) :=
    LeP.map (fun x y hxy => Nat.add_le_add_right hxy 1) h
  have hm : lprod ((g.coroots.erase c).map fun c => dot (a.map (· + 1)) c) ≤
      lprod ((g.coroots.erase c).map fun c => dot (b.map (· + 1)) c) := by
    apply lprod_mono
    generalize g.coroots.erase c = cs
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (dot_mono_left c hab) ih
  have := Nat.mul_le_mul_left (dot (a.map (· + 1)) c * dot (b.map (· + 1)) c) hm
  grind

theorem dot_succ_w1 (n p : Nat) (a : List Nat) (hp : p < n) :
    dot (a.map (· + 1)) (w1 n p 1) = if p < a.length then a.getD p 0 + 1 else 0 := by
  rw [dot_comm, dot_w1 n p 1 _ hp]
  by_cases h : p < a.length <;> simp [h]

theorem mem_corootsB_first (m : Nat) : w1 (m + 2) 0 1 ∈ (B (m + 2)).coroots := by
  show w1 (m + 2) 0 1 ∈ (corootsB (m + 1)).map (0 :: ·) ++ blockB (m + 2)
  rw [w1_zero]; simp [blockB]

theorem mem_corootsB_second (m : Nat) : w1 (m + 3) 1 1 ∈ (B (m + 3)).coroots := by
  show w1 (m + 3) 1 1 ∈ (corootsB (m + 2)).map (0 :: ·) ++ blockB (m + 3)
  rw [w1_succ, w1_zero]
  apply List.mem_append_left
  apply List.mem_map_of_mem
  show _ ∈ (corootsB (m + 1)).map (0 :: ·) ++ blockB (m + 2)
  simp [blockB]

theorem mem_rootsD_first (m : Nat) : w1 (m + 3) 0 1 ∈ (D (m + 3)).coroots := by
  show w1 (m + 3) 0 1 ∈ (rootsD (m + 2)).map (0 :: ·) ++ blockD (m + 3)
  rw [w1_zero]; simp [blockD]

theorem mem_rootsD_second (m : Nat) : w1 (m + 4) 1 1 ∈ (D (m + 4)).coroots := by
  show w1 (m + 4) 1 1 ∈ (rootsD (m + 3)).map (0 :: ·) ++ blockD (m + 4)
  rw [w1_succ, w1_zero]
  apply List.mem_append_left
  apply List.mem_map_of_mem
  show _ ∈ (rootsD (m + 2)).map (0 :: ·) ++ blockD (m + 3)
  simp [blockD]

end N2
