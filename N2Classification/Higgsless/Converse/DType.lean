import N2Classification.Higgsless.Converse.AChain
import N2Classification.Higgsless.Converse.NilTrace

/-!
# The `D` graphs, any rank: preprojective vanishing by unfolding to `A_{2M+1}`

The graph `D_{M+2}`: two leaves `c₁ = 0`, `c₂ = 1` attached to `u₁ = 2`, and a chain
`u₁ – u₂ – ⋯ – u_M` (`u_j` is node `j + 1`).  Edge `0 = (c₁, u₁)`, edge `1 = (c₂, u₁)`, edge
`j + 1` joins `u_j` and `u_{j+1}` (the `SO` end is the even one of `u_j, u_{j+1}`; leaves and
`u_{even}` are `SO`, `u_{odd}` are `USp`).

An F-flat configuration of any orthosymplectic quiver on this graph is *unfolded* into an F-flat
representation of the chain `A_{2M+1}` (`cvDA`): the centre `M` carries `V_{c₁} ⊕ V_{c₂}`, the
vertices `M ± j` carry `V_{u_j}`, and the two arrows `u₁ ⇄ centre` on the `−` side are twisted by
`diag(1, -1)`.  The leaf relations make the relation at the centre hold (`2·diag(α₁β₁, α₂β₂)`),
and every passage `u₁ → c_i → u₁` satisfies `2 β_i α_i = dn·up ± dn·dn` (resp. on the `−` side),
i.e. twice a `D`-walk is a signed sum of two `A`-walks.  With `cvA_long_zero` this gives
(`cvD_paths`): **if `2` is not a zero divisor in `R`, every walk on `D_{M+2}` with at least
`4M + 2` steps has zero path matrix.**
-/

namespace N2.HW

/-! ## The graph -/

/-- Edge `e` of the `D` graph. -/
def dEdge (e : Nat) : Nat × Nat :=
  if e = 0 then (0, 2) else if e = 1 then (1, 2) else if (e - 1) % 2 = 1 then (e + 1, e) else (e, e + 1)

/-- The edge list of `D_{M+2}`. -/
def dEdges (M : Nat) : List (Nat × Nat) := (List.range (M + 1)).map dEdge

theorem dEdges_getD (M e : Nat) (he : e < M + 1) : (dEdges M).getD e (0, 0) = dEdge e := by
  unfold dEdges
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]; rfl

theorem dEdge_chain (j : Nat) (hj : 1 ≤ j) :
    dEdge (j + 1) = if j % 2 = 1 then (j + 2, j + 1) else (j + 1, j + 2) := by
  unfold dEdge
  rw [if_neg (by omega), if_neg (by omega), show j + 1 - 1 = j by omega]

theorem dEdges_length (M : Nat) : (dEdges M).length = M + 1 := by simp [dEdges]

/-- Steps: `α i : c_i → u₁`, `β i : u₁ → c_i`, `aS j : u_j → u_{j+1}`, `bS j : u_{j+1} → u_j`. -/
def αS (i : Nat) : Step := ⟨i, true⟩
def βS (i : Nat) : Step := ⟨i, false⟩
def aS (j : Nat) : Step := ⟨j + 1, decide (j % 2 = 0)⟩
def bS (j : Nat) : Step := ⟨j + 1, decide (j % 2 = 1)⟩

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- Hypotheses on the quiver: its edges are those of `D_{M+2}`. -/
structure IsD (q : OSQ) (M : Nat) : Prop where
  edges : q.edges = dEdges M
  two : 2 ≤ M

namespace IsD
variable {q : OSQ} {M : Nat} (hD : IsD q M)
include hD

theorem ne_eq : q.ne = M + 1 := by unfold OSQ.ne; rw [hD.edges, dEdges_length]
theorem eso_eq (e : Nat) (he : e < M + 1) : q.eso e = (dEdge e).1 := by
  unfold OSQ.eso; rw [hD.edges, dEdges_getD M e he]
theorem esp_eq (e : Nat) (he : e < M + 1) : q.esp e = (dEdge e).2 := by
  unfold OSQ.esp; rw [hD.edges, dEdges_getD M e he]

theorem src_a (j : Nat) (hj : 1 ≤ j) (hjM : j < M) : (aS j).src q = j + 1 := by
  unfold Step.src aS; dsimp only
  rw [hD.eso_eq (j + 1) (by omega), hD.esp_eq (j + 1) (by omega), dEdge_chain j hj]
  by_cases h : j % 2 = 0
  · simp [h]
  · simp [h, show j % 2 = 1 by omega]
theorem tgt_a (j : Nat) (hj : 1 ≤ j) (hjM : j < M) : (aS j).tgt q = j + 2 := by
  unfold Step.tgt aS; dsimp only
  rw [hD.eso_eq (j + 1) (by omega), hD.esp_eq (j + 1) (by omega), dEdge_chain j hj]
  by_cases h : j % 2 = 0
  · simp [h]
  · simp [h, show j % 2 = 1 by omega]
theorem src_b (j : Nat) (hj : 1 ≤ j) (hjM : j < M) : (bS j).src q = j + 2 := by
  unfold Step.src bS; dsimp only
  rw [hD.eso_eq (j + 1) (by omega), hD.esp_eq (j + 1) (by omega), dEdge_chain j hj]
  by_cases h : j % 2 = 1
  · simp [h]
  · simp [h]
theorem tgt_b (j : Nat) (hj : 1 ≤ j) (hjM : j < M) : (bS j).tgt q = j + 1 := by
  unfold Step.tgt bS; dsimp only
  rw [hD.eso_eq (j + 1) (by omega), hD.esp_eq (j + 1) (by omega), dEdge_chain j hj]
  by_cases h : j % 2 = 1
  · simp [h]
  · simp [h]
theorem src_α (i : Nat) (hi : i < 2) : (αS i).src q = i := by
  unfold Step.src αS; simp only [if_true]; rw [hD.eso_eq i (by have := hD.two; omega)]; unfold dEdge
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
theorem tgt_α (i : Nat) (hi : i < 2) : (αS i).tgt q = 2 := by
  unfold Step.tgt αS; simp only [if_true]; rw [hD.esp_eq i (by have := hD.two; omega)]; unfold dEdge
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
theorem src_β (i : Nat) (hi : i < 2) : (βS i).src q = 2 := by
  unfold Step.src βS; simp only [Bool.false_eq_true, if_false]; rw [hD.esp_eq i (by have := hD.two; omega)]
  unfold dEdge; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
theorem tgt_β (i : Nat) (hi : i < 2) : (βS i).tgt q = i := by
  unfold Step.tgt βS; simp only [Bool.false_eq_true, if_false]; rw [hD.eso_eq i (by have := hD.two; omega)]
  unfold dEdge; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl

/-- Classification of the steps of a walk. -/
theorem step_cases (s : Step) (hs : s.e < q.ne) :
    (∃ i < 2, s = αS i) ∨ (∃ i < 2, s = βS i) ∨ (∃ j, 1 ≤ j ∧ j < M ∧ s = aS j) ∨
      (∃ j, 1 ≤ j ∧ j < M ∧ s = bS j) := by
  rw [hD.ne_eq] at hs
  obtain ⟨e, f⟩ := s
  by_cases he : e < 2
  · cases f
    · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
    · exact Or.inl ⟨e, he, rfl⟩
  · right; right
    by_cases hf : f = decide ((e - 1) % 2 = 0)
    · left; refine ⟨e - 1, by omega, by simp at hs; omega, ?_⟩
      unfold aS; rw [hf]; congr 1; omega
    · right; refine ⟨e - 1, by omega, by simp at hs; omega, ?_⟩
      unfold bS; congr 1
      · omega
      · cases f <;> simp at hf ⊢ <;> omega

end IsD

/-! ## The relations, node by node -/

/-- The summand of `cvRel` for edge `e` at node `v`. -/
def relT (q : OSQ) (Q : Config R) (v e : Nat) : Mat R := fun a b =>
  (if q.eso e = v then mmul (q.dim (q.esp e)) (cvA q Q ⟨e, true⟩) (cvA q Q ⟨e, false⟩) a b else 0) +
  (if q.esp e = v then mmul (q.dim (q.eso e)) (cvA q Q ⟨e, false⟩) (cvA q Q ⟨e, true⟩) a b else 0)

theorem cvRel_eq (q : OSQ) (Q : Config R) (v : Nat) :
    cvRel q Q v = fun a b => fsum q.ne (fun e => relT q Q v e a b) := rfl

theorem fsum_ite_and (N c : Nat) (P : Prop) [Decidable P] (x : R) :
    fsum N (fun e => if e = c ∧ P then x else 0) = if c < N ∧ P then x else 0 := by
  by_cases hP : P
  · simp only [hP, and_true]; rw [fsum_ite_eq]
  · simp only [hP, and_false, if_false]; exact fsum_const_zero N

namespace IsD
variable {q : OSQ} {M : Nat} (hD : IsD q M) (Q : Config R)
include hD

/-- The relation at a leaf: `cvRel c_i = α_i β_i`. -/
theorem rel_leaf (i : Nat) (hi : i < 2) (a b : Nat) :
    cvRel q Q i a b = mmul (q.dim 2) (cvA q Q (αS i)) (cvA q Q (βS i)) a b := by
  rw [cvRel_eq, hD.ne_eq]
  show fsum (M + 1) (fun e => relT q Q i e a b) = _
  rw [fsum_congr (M + 1) (g := fun e => if e = i ∧ True then
      mmul (q.dim 2) (cvA q Q (αS i)) (cvA q Q (βS i)) a b else 0) (fun e he => by
    unfold relT
    rw [hD.eso_eq e he, hD.esp_eq e he]
    rcases (show e = 0 ∨ e = 1 ∨ 2 ≤ e by omega) with h | h | h
    · subst h; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [dEdge, αS, βS] <;> grind
    · subst h; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [dEdge, αS, βS] <;> grind
    · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      rw [dEdge_chain k (by omega)]
      by_cases hp : k % 2 = 1 <;> simp [hp] <;> grind)]
  rw [fsum_ite_and]; rw [if_pos ⟨by have := hD.two; omega, trivial⟩]

/-- The relation at `u_j`. -/
theorem rel_u (j : Nat) (hj : 1 ≤ j) (hjM : j ≤ M) (a b : Nat) :
    cvRel q Q (j + 1) a b =
      (if j < M then mmul (q.dim (j + 2)) (cvA q Q (aS j)) (cvA q Q (bS j)) a b else 0) +
      (if 2 ≤ j then mmul (q.dim j) (cvA q Q (bS (j - 1))) (cvA q Q (aS (j - 1))) a b else 0) +
      ((if j = 1 then mmul (q.dim 0) (cvA q Q (βS 0)) (cvA q Q (αS 0)) a b else 0) +
       (if j = 1 then mmul (q.dim 1) (cvA q Q (βS 1)) (cvA q Q (αS 1)) a b else 0)) := by
  rw [cvRel_eq, hD.ne_eq]
  show fsum (M + 1) (fun e => relT q Q (j + 1) e a b) = _
  rw [fsum_congr (M + 1) (g := fun e =>
      ((if e = j + 1 ∧ True then mmul (q.dim (j + 2)) (cvA q Q (aS j)) (cvA q Q (bS j)) a b else 0) +
       (if e = j ∧ 2 ≤ j then mmul (q.dim j) (cvA q Q (bS (j - 1))) (cvA q Q (aS (j - 1))) a b else 0)) +
      ((if e = 0 ∧ j = 1 then mmul (q.dim 0) (cvA q Q (βS 0)) (cvA q Q (αS 0)) a b else 0) +
       (if e = 1 ∧ j = 1 then mmul (q.dim 1) (cvA q Q (βS 1)) (cvA q Q (αS 1)) a b else 0)))
    (fun e he => by
      unfold relT
      rw [hD.eso_eq e he, hD.esp_eq e he]
      rcases (show e = 0 ∨ e = 1 ∨ 2 ≤ e by omega) with h | h | h
      · subst h
        by_cases hj1 : j = 1
        · subst hj1; simp [dEdge, αS, βS]; grind
        · simp [dEdge, hj1]; rw [if_neg (by omega)]; grind
      · subst h
        by_cases hj1 : j = 1
        · subst hj1; simp [dEdge, αS, βS]; grind
        · simp [dEdge, hj1]; rw [if_neg (by omega)]; grind
      · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
        rw [dEdge_chain k (by omega)]
        have ha : aS (j - 1) = ⟨j, decide ((j - 1) % 2 = 0)⟩ := by
          unfold aS; congr 1; omega
        have hb : bS (j - 1) = ⟨j, decide ((j - 1) % 2 = 1)⟩ := by
          unfold bS; congr 1; omega
        rw [ha, hb]
        by_cases hu : k = j
        · subst hu
          by_cases hp : k % 2 = 1
          · have h0 : ¬ k % 2 = 0 := by omega
            simp [hp, h0, aS, bS] <;> grind
          · have h0 : k % 2 = 0 := by omega
            simp [hp, h0, aS, bS] <;> grind
        · by_cases hd : k + 1 = j
          · subst hd
            simp only [Nat.add_sub_cancel]
            by_cases hp : k % 2 = 1
            · have h0 : ¬ k % 2 = 0 := by omega
              simp [hp, h0, hu] <;> grind
            · have h0 : k % 2 = 0 := by omega
              simp [hp, h0, hu] <;> grind
          · by_cases hp : k % 2 = 1 <;> simp [hp, hu, hd] <;> grind)]
  rw [fsum_add, fsum_add, fsum_add, fsum_ite_and, fsum_ite_and, fsum_ite_and, fsum_ite_and]
  have h2 := hD.two
  have c1 : (j + 1 < M + 1 ∧ True) ↔ j < M := ⟨fun h => by omega, fun h => ⟨by omega, trivial⟩⟩
  have c2 : (j < M + 1 ∧ 2 ≤ j) ↔ 2 ≤ j := by omega
  have c3 : (0 < M + 1 ∧ j = 1) ↔ j = 1 := by omega
  have c4 : (1 < M + 1 ∧ j = 1) ↔ j = 1 := by omega
  simp only [c1, c2, c3, c4]

end IsD
end

/-! ## Block matrices -/

section
variable {R : Type} [Lean.Grind.CommRing R]

def rowBlk (m : Nat) (X Y : Mat R) : Mat R := fun a b => if a < m then X a b else Y (a - m) b
def colBlk (m : Nat) (X Y : Mat R) : Mat R := fun a b => if b < m then X a b else Y a (b - m)
def mneg (X : Mat R) : Mat R := fun a b => - X a b

theorem fsum_split (f : Nat → R) (m : Nat) : ∀ n : Nat,
    fsum (m + n) f = fsum m f + fsum n (fun l => f (m + l)) := by
  intro n; induction n with
  | zero => simp only [Nat.add_zero, fsum_zero]; grind
  | succ n ih => rw [← Nat.add_assoc, fsum_succ, ih, fsum_succ]; grind

theorem colBlk_rowBlk (m n : Nat) (X Y Z W : Mat R) (a b : Nat) :
    mmul (m + n) (colBlk m X Y) (rowBlk m Z W) a b = mmul m X Z a b + mmul n Y W a b := by
  unfold mmul
  rw [fsum_split]
  congr 1
  · exact fsum_congr m (fun l hl => by simp [colBlk, rowBlk, hl])
  · exact fsum_congr n (fun l _ => by
      simp only [colBlk, rowBlk, show ¬ m + l < m by omega, if_false, Nat.add_sub_cancel_left])

theorem rowBlk_colBlk (k m : Nat) (X Y Z W : Mat R) (a b : Nat) :
    mmul k (rowBlk m Z W) (colBlk m X Y) a b =
      if a < m then (if b < m then mmul k Z X a b else mmul k Z Y a (b - m))
      else (if b < m then mmul k W X (a - m) b else mmul k W Y (a - m) (b - m)) := by
  unfold mmul rowBlk colBlk
  by_cases ha : a < m <;> by_cases hb : b < m <;> simp [ha, hb]

theorem mmul_mneg_left (k : Nat) (X Y : Mat R) (a b : Nat) :
    mmul k (mneg X) Y a b = - mmul k X Y a b := by
  unfold mmul mneg; rw [← fsum_neg]; exact fsum_congr k (fun _ _ => by grind)

theorem mmul_mneg_right (k : Nat) (X Y : Mat R) (a b : Nat) :
    mmul k X (mneg Y) a b = - mmul k X Y a b := by
  unfold mmul mneg; rw [← fsum_neg]; exact fsum_congr k (fun _ _ => by grind)

/-! ## The unfolded chain `A_{2M+1}` -/

/-- The unfolding of a configuration on `D_{M+2}` to a representation of `A_{2M+1}`. -/
def cvDA (q : OSQ) (Q : Config R) (M : Nat) : ARep R where
  N := 2 * M + 1
  d k := if k = M then q.dim 0 + q.dim 1 else if M < k then q.dim (k - M + 1) else q.dim (M - k + 1)
  up k :=
    if M < k then cvA q Q (aS (k - M))
    else if k = M then rowBlk (q.dim 0) (cvA q Q (αS 0)) (cvA q Q (αS 1))
    else if k + 1 = M then colBlk (q.dim 0) (cvA q Q (βS 0)) (mneg (cvA q Q (βS 1)))
    else cvA q Q (bS (M - 1 - k))
  dn k :=
    if M < k then cvA q Q (bS (k - M))
    else if k = M then colBlk (q.dim 0) (cvA q Q (βS 0)) (cvA q Q (βS 1))
    else if k + 1 = M then rowBlk (q.dim 0) (cvA q Q (αS 0)) (mneg (cvA q Q (αS 1)))
    else cvA q Q (aS (M - 1 - k))

namespace IsD
variable {q : OSQ} {M : Nat} (hD : IsD q M) (Q : Config R)
include hD

set_option backward.isDefEq.respectTransparency false in
/-- **The unfolded chain representation is F-flat.** -/
theorem cvDA_flat (hq : q.WF) (hQ : FFlat q Q) : (cvDA q Q M).Flat := by
  have h2 := hD.two
  intro k hk
  simp only [cvDA] at hk
  intro a ha b hb
  unfold ARep.rel madd
  simp only [cvDA, zm]
  rcases (show M < k ∨ k = M ∨ k < M by omega) with hkM | hkM | hkM
  · -- vertex `u_j` on the `+` side
    obtain ⟨j, rfl⟩ : ∃ j, k = M + j := ⟨k - M, by omega⟩
    have hdk : (if M + j = M then q.dim 0 + q.dim 1 else if M < M + j then q.dim (M + j - M + 1)
        else q.dim (M - (M + j) + 1)) = q.dim (j + 1) := by
      rw [if_neg (by omega), if_pos hkM]; congr 1; omega
    simp only [cvDA] at ha hb
    rw [hdk] at ha hb
    have hz := cv_rel_zero q hq Q hQ (j + 1) a ha b hb
    rw [hD.rel_u Q j (by omega) (by omega)] at hz
    simp only [zm] at hz
    rw [← hz]
    have e1 : M + j - M = j := by omega
    by_cases hjM : j < M
    · rw [if_pos (show M + j + 1 < 2 * M + 1 by omega), if_pos hjM, if_pos (show 0 < M + j by omega)]
      rw [if_pos (show M < M + j by omega), if_pos (show M < M + j by omega), e1]
      rw [if_neg (show ¬ M + j + 1 = M by omega), if_pos (show M < M + j + 1 by omega)]
      have e2 : M + j + 1 - M + 1 = j + 2 := by omega
      rw [e2]
      by_cases hj1 : j = 1
      · subst hj1
        simp only [show M + 1 - 1 = M by omega, if_true, show ¬ M < M by omega, if_false,
          show ¬ (2 ≤ 1) by omega]
        rw [colBlk_rowBlk]; grind
      · have hj2 : 2 ≤ j := by omega
        simp only [hj1, if_false, if_pos hj2, show M < M + j - 1 by omega,
          show ¬ M + j - 1 = M by omega, if_true]
        rw [show M + j - 1 - M = j - 1 by omega, show j - 1 + 1 = j by omega]; grind
    · have hjM' : j = M := by omega
      subst hjM'
      rw [if_neg (show ¬ j + j + 1 < 2 * j + 1 by omega), if_neg hjM, if_pos (show 0 < j + j by omega)]
      simp only [show j ≠ 1 by omega, if_false, show 2 ≤ j by omega, if_true,
        show j < j + j - 1 by omega, show ¬ j + j - 1 = j by omega]
      rw [show j + j - 1 - j = j - 1 by omega, show j - 1 + 1 = j by omega]; simp only [zm]; grind
  · -- the centre
    subst hkM
    simp only [cvDA, if_true] at ha hb
    rw [if_pos (show k + 1 < 2 * k + 1 by omega), if_pos (show 0 < k by omega)]
    simp only [show ¬ k < k by omega, if_false, if_true, show k < k + 1 by omega,
      show ¬ k + 1 = k by omega, show ¬ k - 1 = k by omega, show ¬ k < k - 1 by omega,
      show k - 1 + 1 = k by omega, Nat.add_sub_cancel_left]
    rw [show k - (k - 1) + 1 = 1 + 1 by omega]
    rw [rowBlk_colBlk, rowBlk_colBlk]
    by_cases ha0 : a < q.dim 0 <;> by_cases hb0 : b < q.dim 0 <;> simp only [ha0, hb0, if_true, if_false]
    · have := cv_rel_zero q hq Q hQ 0 a ha0 b hb0
      rw [hD.rel_leaf Q 0 (by omega)] at this
      simp only [zm] at this; rw [this]; grind
    · rw [mmul_mneg_right]; grind
    · rw [mmul_mneg_left]; grind
    · rw [mmul_mneg_left, mmul_mneg_right]
      have := cv_rel_zero q hq Q hQ 1 (a - q.dim 0) (by omega) (b - q.dim 0) (by omega)
      rw [hD.rel_leaf Q 1 (by omega)] at this
      simp only [zm] at this; rw [this]; grind
  · -- vertex `u_j` on the `-` side
    obtain ⟨j, hj⟩ : ∃ j, j = M - k := ⟨M - k, rfl⟩
    have hdk : (if k = M then q.dim 0 + q.dim 1 else if M < k then q.dim (k - M + 1)
        else q.dim (M - k + 1)) = q.dim (j + 1) := by
      rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
    simp only [cvDA] at ha hb
    rw [hdk] at ha hb
    have hz := cv_rel_zero q hq Q hQ (j + 1) a ha b hb
    rw [hD.rel_u Q j (by omega) (by omega)] at hz
    simp only [zm] at hz
    rw [← hz]
    rw [if_pos (show k + 1 < 2 * M + 1 by omega)]
    simp only [show ¬ M < k by omega, show ¬ k = M by omega, if_false]
    by_cases hk1 : k + 1 = M
    · have hj1 : j = 1 := by omega
      subst hj1
      simp only [hk1, if_true, show ¬ (2 ≤ 1) by omega, if_false]
      rw [colBlk_rowBlk, mmul_mneg_left, mmul_mneg_right]
      by_cases hk0 : 0 < k
      · simp only [hk0, if_true, show (1 < M) by omega, show ¬ M < k - 1 by omega,
          show ¬ k - 1 = M by omega, show ¬ k - 1 + 1 = M by omega, if_false]
        rw [show M - 1 - (k - 1) = 1 by omega, show M - (k - 1) + 1 = 1 + 2 by omega]; grind
      · simp only [hk0, if_false, show ¬ (1 < M) by omega]; simp only [zm]; grind
    · simp only [hk1, if_false, show ¬ M < k + 1 by omega, show j ≠ 1 by omega,
        show 2 ≤ j by omega, if_true]
      rw [show M - 1 - k = j - 1 by omega, show M - (k + 1) + 1 = j by omega]
      by_cases hk0 : 0 < k
      · simp only [hk0, if_true, show j < M by omega, show ¬ M < k - 1 by omega,
          show ¬ k - 1 = M by omega, show ¬ k - 1 + 1 = M by omega, if_false]
        rw [show M - 1 - (k - 1) = j by omega, show M - (k - 1) + 1 = j + 2 by omega]; grind
      · simp only [hk0, if_false, show ¬ j < M by omega]; simp only [zm]; grind

end IsD
end
/-! ## `D`-walks through the unfolded chain -/

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- The vertex of `A_{2M+1}` over `u_j` on side `σ`. -/
def dpos (M : Nat) (σ : Bool) (j : Nat) : Nat := if σ then M + j else M - j

namespace IsD
variable {q : OSQ} {M : Nat} (hD : IsD q M) (Q : Config R)
include hD

theorem d_pos (σ : Bool) (j : Nat) (hj : 1 ≤ j) (hjM : j ≤ M) :
    (cvDA q Q M).d (dpos M σ j) = q.dim (j + 1) := by
  simp only [cvDA, dpos]
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
  · simp only [if_true]
    rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem up_pos_a (j : Nat) (hj : 1 ≤ j) : (cvDA q Q M).up (M + j) = cvA q Q (aS j) := by
  simp only [cvDA]; rw [if_pos (by omega)]; congr 2; omega
theorem dn_neg_a (j : Nat) (hj : 1 ≤ j) (hjM : j < M) :
    (cvDA q Q M).dn (M - j - 1) = cvA q Q (aS j) := by
  simp only [cvDA]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega
theorem dn_pos_b (j : Nat) (hj : 1 ≤ j) : (cvDA q Q M).dn (M + j) = cvA q Q (bS j) := by
  simp only [cvDA]; rw [if_pos (by omega)]; congr 2; omega
theorem up_neg_b (j : Nat) (hj : 1 ≤ j) (hjM : j < M) :
    (cvDA q Q M).up (M - j - 1) = cvA q Q (bS j) := by
  simp only [cvDA]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 2; omega

/-- Appending one letter multiplies by the arrow. -/
theorem snocT (y : Nat) (w : List Bool) (hv : (cvDA q Q M).valid y w) :
    MEq ((cvDA q Q M).d y) ((cvDA q Q M).d ((cvDA q Q M).fin y w + 1))
      ((cvDA q Q M).ρ y (w ++ [true]))
      (mmul ((cvDA q Q M).d ((cvDA q Q M).fin y w)) ((cvDA q Q M).ρ y w)
        ((cvDA q Q M).up ((cvDA q Q M).fin y w))) := by
  have h := (cvDA q Q M).ρ_snoc y w true hv
  rw [ARep.fin_append] at h
  refine MEq.trans h (mmul_congr (MEq.refl _ _ _) ?_)
  exact mmul_one _ _ _

theorem snocF (y : Nat) (w : List Bool) (hv : (cvDA q Q M).valid y w) :
    MEq ((cvDA q Q M).d y) ((cvDA q Q M).d ((cvDA q Q M).fin y w - 1))
      ((cvDA q Q M).ρ y (w ++ [false]))
      (mmul ((cvDA q Q M).d ((cvDA q Q M).fin y w)) ((cvDA q Q M).ρ y w)
        ((cvDA q Q M).dn ((cvDA q Q M).fin y w - 1))) := by
  have h := (cvDA q Q M).ρ_snoc y w false hv
  rw [ARep.fin_append] at h
  refine MEq.trans h (mmul_congr (MEq.refl _ _ _) ?_)
  exact mmul_one _ _ _

end IsD
end

section
variable {R : Type} [Lean.Grind.CommRing R]

theorem colBlk_entry (k m : Nat) (X Y Z : Mat R) (a b : Nat) :
    mmul k X (colBlk m Y Z) a b = if b < m then mmul k X Y a b else mmul k X Z a (b - m) := by
  unfold mmul colBlk; by_cases hb : b < m <;> simp [hb]

end

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- Generic leaf-visit lemma: `2 B = U V₁ + c U V₂` and both continuations vanish. -/
theorem cv_leaf_visit (h2 : ∀ x : R, x + x = 0 → x = 0) (ry ce d2 dM : Nat) (ρ U V1 V2 B P : Mat R)
    (c : R)
    (hB : ∀ a < d2, ∀ b < d2, B a b + B a b = mmul dM U V1 a b + c * mmul dM U V2 a b)
    (hZ1 : MEq ry ce (mmul d2 (mmul dM (mmul d2 ρ U) V1) P) zm)
    (hZ2 : MEq ry ce (mmul d2 (mmul dM (mmul d2 ρ U) V2) P) zm) :
    MEq ry ce (mmul d2 ρ (mmul d2 B P)) zm := by
  intro a ha b hb
  apply h2
  have hBB : MEq d2 d2 (madd B B) (madd (mmul dM U V1) (msmul c (mmul dM U V2))) := by
    intro x hx y hy; simp only [madd, msmul]; exact hB x hx y hy
  have e1 : mmul d2 ρ (mmul d2 B P) a b + mmul d2 ρ (mmul d2 B P) a b =
      mmul d2 ρ (mmul d2 (madd B B) P) a b := by
    rw [mmul_madd_left, mmul_madd_right]; rfl
  rw [e1, mmul_congr (MEq.refl ry d2 ρ) (mmul_congr hBB (MEq.refl d2 ce P)) a ha b hb]
  rw [mmul_madd_left, mmul_madd_right]
  simp only [madd]
  rw [mmul_smul_left, mmul_smul_right]
  simp only [msmul]
  have z1 := hZ1 a ha b hb
  have z2 := hZ2 a ha b hb
  simp only [mmul_assoc] at z1 z2 ⊢
  simp only [zm] at z1 z2 ⊢
  rw [z1, z2]; grind

/-- Generic leaf-end lemma. -/
theorem cv_leaf_end (ry d2 m n : Nat) (ρ X Y : Mat R) (c : R) (hc : c * c = 1)
    (h : MEq ry (m + n) (mmul d2 ρ (colBlk m X Y)) zm) :
    MEq ry m (mmul d2 ρ X) zm ∧ MEq ry n (mmul d2 ρ (msmul c Y)) zm := by
  constructor
  · intro a ha b hb
    have := h a ha b (by omega)
    rw [colBlk_entry, if_pos hb] at this; exact this
  · intro a ha b hb
    have := h a ha (b + m) (by omega)
    rw [colBlk_entry, if_neg (by omega), Nat.add_sub_cancel] at this
    rw [mmul_smul_right]; simp only [msmul, zm] at this ⊢; rw [this]; grind

end

section
variable {R : Type} [Lean.Grind.CommRing R]
namespace IsD
variable {q : OSQ} {M : Nat} (hD : IsD q M) (Q : Config R)
include hD

theorem d_M : (cvDA q Q M).d M = q.dim 0 + q.dim 1 := by simp [cvDA]
theorem dn_M : (cvDA q Q M).dn M = colBlk (q.dim 0) (cvA q Q (βS 0)) (cvA q Q (βS 1)) := by
  simp [cvDA]
theorem up_M : (cvDA q Q M).up M = rowBlk (q.dim 0) (cvA q Q (αS 0)) (cvA q Q (αS 1)) := by
  simp [cvDA]
theorem up_M1 : (cvDA q Q M).up (M - 1) = colBlk (q.dim 0) (cvA q Q (βS 0)) (mneg (cvA q Q (βS 1))) := by
  have := hD.two
  simp only [cvDA]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem dn_M1 : (cvDA q Q M).dn (M - 1) = rowBlk (q.dim 0) (cvA q Q (αS 0)) (mneg (cvA q Q (αS 1))) := by
  have := hD.two
  simp only [cvDA]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- Pushing one chain step of the `D`-walk into the `A`-word. -/
theorem push (y : Nat) (w : List Bool) (l : Bool) (j j' : Nat) (s : Step) (p' : List Step)
    (hts : s.tgt q = j' + 1)
    (h : MEq ((cvDA q Q M).d y) (q.dim (j' + 1)) ((cvDA q Q M).ρ y (w ++ [l]))
      (mmul (q.dim (j + 1)) ((cvDA q Q M).ρ y w) (cvA q Q s)))
    (ih : MEq ((cvDA q Q M).d y) (q.dim (cvEnd q (j' + 1) p'))
      (mmul (q.dim (j' + 1)) ((cvDA q Q M).ρ y (w ++ [l])) (cvP q Q p')) zm) :
    MEq ((cvDA q Q M).d y) (q.dim (cvEnd q (j + 1) (s :: p')))
      (mmul (q.dim (j + 1)) ((cvDA q Q M).ρ y w) (cvP q Q (s :: p'))) zm := by
  simp only [cvEnd, cvP]
  rw [hts, ← mmul_assoc]
  exact MEq.trans (mmul_congr h.symm (MEq.refl _ _ _)) ih

/-- **Core lemma**: an `A`-word ending over the start of a `D`-walk, followed by the walk, vanishes
once the total length is at least `4M + 1` (if `2` is not a zero divisor). -/
theorem walk_core (hq : q.WF) (hQ : FFlat q Q) (h2 : ∀ x : R, x + x = 0 → x = 0) :
    ∀ (n : Nat) (p : List Step) (j : Nat) (σ : Bool) (y : Nat) (w : List Bool),
      p.length ≤ n → 1 ≤ j → j ≤ M → cvWalk q (j + 1) p → (cvDA q Q M).valid y w →
      (cvDA q Q M).fin y w = dpos M σ j → 2 * (2 * M + 1) ≤ w.length + p.length + 1 →
      MEq ((cvDA q Q M).d y) (q.dim (cvEnd q (j + 1) p))
        (mmul (q.dim (j + 1)) ((cvDA q Q M).ρ y w) (cvP q Q p)) zm := by
  have hM := hD.two
  have hflat := hD.cvDA_flat Q hq hQ
  -- the empty walk
  have hnil : ∀ (j : Nat) (σ : Bool) (y : Nat) (w : List Bool), 1 ≤ j → j ≤ M →
      (cvDA q Q M).valid y w → (cvDA q Q M).fin y w = dpos M σ j →
      2 * (2 * M + 1) ≤ w.length + 1 →
      MEq ((cvDA q Q M).d y) (q.dim (j + 1)) ((cvDA q Q M).ρ y w) zm := by
    intro j σ y w hj hjM hv hf hl
    have := (cvDA q Q M).long_zero hflat y w hv (by simp only [cvDA]; omega)
    rw [hf, hD.d_pos Q σ j hj hjM] at this
    exact this
  intro n
  induction n with
  | zero =>
    intro p j σ y w hp hj hjM _ hv hf hl
    cases p with
    | cons _ _ => simp at hp
    | nil =>
      simp only [cvEnd, cvP]
      exact MEq.trans (mmul_one _ _ _) (hnil j σ y w hj hjM hv hf (by simpa using hl))
  | succ n ih =>
    intro p j σ y w hp hj hjM hw hv hf hl
    cases p with
    | nil =>
      simp only [cvEnd, cvP]
      exact MEq.trans (mmul_one _ _ _) (hnil j σ y w hj hjM hv hf (by simpa using hl))
    | cons s p' =>
      obtain ⟨hs, hsrc, hw'⟩ := hw
      have hlen : p'.length ≤ n := by simp at hp; omega
      have hl' : 2 * (2 * M + 1) ≤ w.length + 1 + p'.length + 1 := by simp at hl; omega
      rcases hD.step_cases s hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j', hj1, hj2, rfl⟩ | ⟨j', hj1, hj2, rfl⟩
      · -- `α i` cannot start at `u_j`
        rw [hD.src_α i hi] at hsrc; omega
      · -- `β i`: a visit to the leaf `c_i`
        rw [hD.src_β i hi] at hsrc
        have hj1 : j = 1 := by omega
        subst hj1
        have htβ := hD.tgt_β i hi
        rw [htβ] at hw'
        have hd2p : (cvDA q Q M).d (M + 1) = q.dim (1 + 1) := by
          have := hD.d_pos Q true 1 (Nat.le_refl 1) (by omega); simpa [dpos] using this
        have hd2m : (cvDA q Q M).d (M - 1) = q.dim (1 + 1) := by
          have := hD.d_pos Q false 1 (Nat.le_refl 1) (by omega); simpa [dpos] using this
        have hdM := hD.d_M Q
        have hfp : σ = true → (cvDA q Q M).fin y w = M + 1 := fun h => by rw [hf, h]; rfl
        have hfm : σ = false → (cvDA q Q M).fin y w = M - 1 := fun h => by rw [hf, h]; rfl
        -- the four words through the centre
        have vT : ∀ (z : Nat) (u : List Bool), (cvDA q Q M).valid y u → (cvDA q Q M).fin y u = z →
            z + 1 < 2 * M + 1 → (cvDA q Q M).valid y (u ++ [true]) := by
          intro z u hu hz hz1
          rw [ARep.valid_append]; refine ⟨hu, ?_⟩; rw [hz]; simp only [ARep.valid, cvDA]; omega
        have vF : ∀ (z : Nat) (u : List Bool), (cvDA q Q M).valid y u → (cvDA q Q M).fin y u = z →
            0 < z → z < 2 * M + 1 → (cvDA q Q M).valid y (u ++ [false]) := by
          intro z u hu hz hz0 hz1
          rw [ARep.valid_append]; refine ⟨hu, ?_⟩; rw [hz]; simp only [ARep.valid, cvDA]; omega
        have fT : ∀ (z : Nat) (u : List Bool), (cvDA q Q M).fin y u = z →
            (cvDA q Q M).fin y (u ++ [true]) = z + 1 := by
          intro z u hz; rw [ARep.fin_append, hz]; rfl
        have fF : ∀ (z : Nat) (u : List Bool), (cvDA q Q M).fin y u = z →
            (cvDA q Q M).fin y (u ++ [false]) = z - 1 := by
          intro z u hz; rw [ARep.fin_append, hz]; rfl
        cases p' with
        | nil =>
          simp only [cvEnd, cvP]
          rw [htβ]
          refine MEq.trans (mmul_congr (MEq.refl _ _ _) (mmul_one _ _ _)) ?_
          cases σ
          · have hf0 := hfm rfl
            have hv' := vT _ w hv hf0 (by omega)
            have hz := (cvDA q Q M).long_zero hflat y (w ++ [true]) hv' (by simp only [cvDA]; simp at hl ⊢; omega)
            rw [fT _ w hf0, show M - 1 + 1 = M by omega, hdM] at hz
            have hs := hD.snocT Q y w hv
            rw [hf0, show M - 1 + 1 = M by omega, hdM, hd2m, hD.up_M1 Q] at hs
            have h0 := MEq.trans hs.symm hz
            obtain ⟨c0, c1⟩ := cv_leaf_end _ _ _ _ _ _ _ (-1 : R) (by grind) h0
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · exact c0
            · have e : msmul (-1 : R) (mneg (cvA q Q (βS 1))) = cvA q Q (βS 1) := by
                funext x z; simp only [msmul, mneg]; grind
              rw [e] at c1; exact c1
          · have hf0 := hfp rfl
            have hv' := vF _ w hv hf0 (by omega) (by omega)
            have hz := (cvDA q Q M).long_zero hflat y (w ++ [false]) hv' (by simp only [cvDA]; simp at hl ⊢; omega)
            rw [fF _ w hf0, show M + 1 - 1 = M by omega, hdM] at hz
            have hs := hD.snocF Q y w hv
            rw [hf0, show M + 1 - 1 = M by omega, hdM, hd2p, hD.dn_M Q] at hs
            have h0 := MEq.trans hs.symm hz
            obtain ⟨c0, c1⟩ := cv_leaf_end _ _ _ _ _ _ _ (1 : R) (by grind) h0
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · exact c0
            · have e : msmul (1 : R) (cvA q Q (βS 1)) = cvA q Q (βS 1) := by
                funext x z; simp only [msmul]; grind
              rw [e] at c1; exact c1
        | cons t p'' =>
          obtain ⟨ht, htsrc, hw''⟩ := hw'
          have ht' : t = αS i := by
            rcases hD.step_cases t ht with ⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨j', hj1', hj2', rfl⟩ |
                ⟨j', hj1', hj2', rfl⟩
            · rw [hD.src_α i' hi'] at htsrc; rw [htsrc]
            · rw [hD.src_β i' hi'] at htsrc; omega
            · rw [hD.src_a j' hj1' hj2'] at htsrc; omega
            · rw [hD.src_b j' hj1' hj2'] at htsrc; omega
          subst ht'
          have htα := hD.tgt_α i hi
          rw [htα] at hw''
          have hlen2 : p''.length ≤ n := by simp at hp; omega
          simp only [cvEnd, cvP]
          rw [htβ, htα, ← mmul_assoc (q.dim i) (q.dim 2) (cvA q Q (βS i))]
          have hl2 : 2 * (2 * M + 1) ≤ (w ++ [true, true]).length + p''.length + 1 := by
            simp at hl ⊢; omega
          -- the sign
          have hc : ∃ c : R, (i = 0 → c = 1) ∧ (i = 1 → c = -1) :=
            ⟨if i = 0 then 1 else -1, fun h => by simp [h], fun h => by simp [h]⟩
          obtain ⟨c, hc0, hc1⟩ := hc
          cases σ
          · -- `-` side: `U = up (M-1)`, `V₁ = dn (M-1)`, `V₂ = up M`
            have hf0 := hfm rfl
            have hvT := vT _ w hv hf0 (by omega)
            have hfT := fT _ w hf0
            rw [show M - 1 + 1 = M by omega] at hfT
            have hv1 := vF _ _ hvT hfT (by omega) (by omega)
            have hv2 := vT _ _ hvT hfT (by omega)
            have hf1 := fF _ _ hfT
            have hf2 := fT _ _ hfT
            rw [List.append_assoc] at hv1 hv2 hf1 hf2
            have ih1 := ih p'' 1 false y _ hlen2 (Nat.le_refl 1) (by omega) hw'' hv1
              (by rw [hf1]; rfl) (by simp at hl ⊢; omega)
            have ih2 := ih p'' 1 true y _ hlen2 (Nat.le_refl 1) (by omega) hw'' hv2
              (by rw [hf2]; rfl) (by simp at hl ⊢; omega)
            have s0 := hD.snocT Q y w hv
            rw [hf0, show M - 1 + 1 = M by omega, hdM, hd2m, hD.up_M1 Q] at s0
            have s1 := hD.snocF Q y _ hvT
            rw [hfT, List.append_assoc, show M - 1 = M - 1 from rfl, hd2m, hdM, hD.dn_M1 Q] at s1
            have s2 := hD.snocT Q y _ hvT
            rw [hfT, List.append_assoc, hd2p, hdM, hD.up_M Q] at s2
            refine cv_leaf_visit h2 _ _ (q.dim (1 + 1)) (q.dim 0 + q.dim 1) _
              (colBlk (q.dim 0) (cvA q Q (βS 0)) (mneg (cvA q Q (βS 1))))
              (rowBlk (q.dim 0) (cvA q Q (αS 0)) (mneg (cvA q Q (αS 1))))
              (rowBlk (q.dim 0) (cvA q Q (αS 0)) (cvA q Q (αS 1))) _ _ c ?_ ?_ ?_
            · intro a _ b _
              rw [colBlk_rowBlk, colBlk_rowBlk, mmul_mneg_left, mmul_mneg_left, mmul_mneg_right]
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
              · rw [hc0 rfl]; grind
              · rw [hc1 rfl]; grind
            · skip
              refine MEq.trans (mmul_congr ?_ (MEq.refl _ _ _)) ih1
              exact MEq.trans (mmul_congr s0.symm (MEq.refl _ _ _)) s1.symm
            · skip
              refine MEq.trans (mmul_congr ?_ (MEq.refl _ _ _)) ih2
              exact MEq.trans (mmul_congr s0.symm (MEq.refl _ _ _)) s2.symm
          · -- `+` side: `U = dn M`, `V₁ = up M`, `V₂ = dn (M-1)`
            have hf0 := hfp rfl
            have hvF := vF _ w hv hf0 (by omega) (by omega)
            have hfF := fF _ w hf0
            rw [show M + 1 - 1 = M by omega] at hfF
            have hv1 := vT _ _ hvF hfF (by omega)
            have hv2 := vF _ _ hvF hfF (by omega) (by omega)
            have hf1 := fT _ _ hfF
            have hf2 := fF _ _ hfF
            rw [List.append_assoc] at hv1 hv2 hf1 hf2
            have ih1 := ih p'' 1 true y _ hlen2 (Nat.le_refl 1) (by omega) hw'' hv1
              (by rw [hf1]; rfl) (by simp at hl ⊢; omega)
            have ih2 := ih p'' 1 false y _ hlen2 (Nat.le_refl 1) (by omega) hw'' hv2
              (by rw [hf2]; rfl) (by simp at hl ⊢; omega)
            have s0 := hD.snocF Q y w hv
            rw [hf0, show M + 1 - 1 = M by omega, hdM, hd2p, hD.dn_M Q] at s0
            have s1 := hD.snocT Q y _ hvF
            rw [hfF, List.append_assoc, hd2p, hdM, hD.up_M Q] at s1
            have s2 := hD.snocF Q y _ hvF
            rw [hfF, List.append_assoc, hd2m, hdM, hD.dn_M1 Q] at s2
            refine cv_leaf_visit h2 _ _ (q.dim (1 + 1)) (q.dim 0 + q.dim 1) _
              (colBlk (q.dim 0) (cvA q Q (βS 0)) (cvA q Q (βS 1)))
              (rowBlk (q.dim 0) (cvA q Q (αS 0)) (cvA q Q (αS 1)))
              (rowBlk (q.dim 0) (cvA q Q (αS 0)) (mneg (cvA q Q (αS 1)))) _ _ c ?_ ?_ ?_
            · intro a _ b _
              rw [colBlk_rowBlk, colBlk_rowBlk, mmul_mneg_right]
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
              · rw [hc0 rfl]; grind
              · rw [hc1 rfl]; grind
            · skip
              refine MEq.trans (mmul_congr ?_ (MEq.refl _ _ _)) ih1
              exact MEq.trans (mmul_congr s0.symm (MEq.refl _ _ _)) s1.symm
            · skip
              refine MEq.trans (mmul_congr ?_ (MEq.refl _ _ _)) ih2
              exact MEq.trans (mmul_congr s0.symm (MEq.refl _ _ _)) s2.symm
      · -- `a j'`: up the chain
        rw [hD.src_a j' hj1 hj2] at hsrc
        have hjj : j' = j := by omega
        subst hjj
        have ht := hD.tgt_a j' hj1 hj2
        rw [ht] at hw'
        cases σ
        · -- `-` side: the word goes down
          have hv' : (cvDA q Q M).valid y (w ++ [false]) := by
            rw [ARep.valid_append]; refine ⟨hv, ?_⟩; rw [hf]; simp only [ARep.valid, dpos, cvDA]
            simp only [Bool.false_eq_true, if_false]; omega
          have hf' : (cvDA q Q M).fin y (w ++ [false]) = dpos M false (j' + 1) := by
            rw [ARep.fin_append, hf]; simp only [dpos, Bool.false_eq_true, if_false]; rfl
          refine hD.push Q y w false j' (j' + 1) _ p' ht ?_
            (ih p' (j' + 1) false y _ hlen (by omega) (by omega) hw' hv' hf' (by simp; omega))
          have h := hD.snocF Q y w hv
          rw [hf] at h
          simp only [dpos, Bool.false_eq_true, if_false] at h
          rw [show M - j' - 1 = M - (j' + 1) by omega] at h
          have hd1 := hD.d_pos Q false (j' + 1) (by omega) (by omega)
          have hd0 := hD.d_pos Q false j' hj1 (by omega)
          simp only [dpos, Bool.false_eq_true, if_false] at hd1 hd0
          rw [hd1, hd0] at h
          rw [show M - (j' + 1) = M - j' - 1 by omega, hD.dn_neg_a Q j' hj1 hj2] at h
          exact h
        · -- `+` side: the word goes up
          have hv' : (cvDA q Q M).valid y (w ++ [true]) := by
            rw [ARep.valid_append]; refine ⟨hv, ?_⟩; rw [hf]; simp only [ARep.valid, dpos, cvDA]
            simp only [if_true]; omega
          have hf' : (cvDA q Q M).fin y (w ++ [true]) = dpos M true (j' + 1) := by
            rw [ARep.fin_append, hf]; simp only [dpos, if_true]; rfl
          refine hD.push Q y w true j' (j' + 1) _ p' ht ?_
            (ih p' (j' + 1) true y _ hlen (by omega) (by omega) hw' hv' hf' (by simp; omega))
          have h := hD.snocT Q y w hv
          rw [hf] at h
          have hd1 := hD.d_pos Q true (j' + 1) (by omega) (by omega)
          have hd0 := hD.d_pos Q true j' hj1 (by omega)
          simp only [dpos, if_true] at h hd1 hd0
          rw [show M + j' + 1 = M + (j' + 1) by omega, hd1, hd0, hD.up_pos_a Q j' hj1] at h
          exact h
      · -- `b j'`: down the chain
        rw [hD.src_b j' hj1 hj2] at hsrc
        have hjj : j = j' + 1 := by omega
        subst hjj
        have ht := hD.tgt_b j' hj1 hj2
        rw [ht] at hw'
        cases σ
        · -- `-` side: the word goes up
          have hv' : (cvDA q Q M).valid y (w ++ [true]) := by
            rw [ARep.valid_append]; refine ⟨hv, ?_⟩; rw [hf]; simp only [ARep.valid, dpos, cvDA]
            simp only [Bool.false_eq_true, if_false]; omega
          have hf' : (cvDA q Q M).fin y (w ++ [true]) = dpos M false j' := by
            rw [ARep.fin_append, hf]; simp only [dpos, Bool.false_eq_true, if_false, ARep.fin]; omega
          refine hD.push Q y w true (j' + 1) j' _ p' ht ?_
            (ih p' j' false y _ hlen hj1 (by omega) hw' hv' hf' (by simp; omega))
          have h := hD.snocT Q y w hv
          rw [hf] at h
          have hd1 := hD.d_pos Q false j' hj1 (by omega)
          have hd0 := hD.d_pos Q false (j' + 1) (by omega) hjM
          simp only [dpos, Bool.false_eq_true, if_false] at h hd1 hd0
          rw [show M - (j' + 1) + 1 = M - j' by omega, hd1, hd0,
            show M - (j' + 1) = M - j' - 1 by omega, hD.up_neg_b Q j' hj1 hj2] at h
          exact h
        · -- `+` side: the word goes down
          have hv' : (cvDA q Q M).valid y (w ++ [false]) := by
            rw [ARep.valid_append]; refine ⟨hv, ?_⟩; rw [hf]; simp only [ARep.valid, dpos, cvDA]
            simp only [if_true]; omega
          have hf' : (cvDA q Q M).fin y (w ++ [false]) = dpos M true j' := by
            rw [ARep.fin_append, hf]; simp only [dpos, if_true, ARep.fin]; omega
          refine hD.push Q y w false (j' + 1) j' _ p' ht ?_
            (ih p' j' true y _ hlen hj1 (by omega) hw' hv' hf' (by simp; omega))
          have h := hD.snocF Q y w hv
          rw [hf] at h
          have hd1 := hD.d_pos Q true j' hj1 (by omega)
          have hd0 := hD.d_pos Q true (j' + 1) (by omega) hjM
          simp only [dpos, if_true] at h hd1 hd0
          rw [show M + (j' + 1) - 1 = M + j' by omega, hd1, hd0, hD.dn_pos_b Q j' hj1] at h
          exact h

end IsD
end

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- **`D`-type preprojective vanishing** (any rank `M + 2 ≥ 4`, any dimension vector): if `2` is
not a zero divisor in `R`, every walk with at least `4M + 2` steps has zero path matrix on every
F-flat configuration. -/
theorem cvD_paths {q : OSQ} {M : Nat} (hD : IsD q M) (hq : q.WF) (Q : Config R) (hQ : FFlat q Q)
    (h2 : ∀ x : R, x + x = 0 → x = 0) :
    ∀ (p : List Step) (v : Nat), cvWalk q v p → 4 * M + 2 ≤ p.length →
      MEq (q.dim v) (q.dim (cvEnd q v p)) (cvP q Q p) zm := by
  have hM := hD.two
  -- walks from `u_j`
  have hu : ∀ (p : List Step) (j : Nat), 1 ≤ j → j ≤ M → cvWalk q (j + 1) p → 4 * M + 1 ≤ p.length →
      MEq (q.dim (j + 1)) (q.dim (cvEnd q (j + 1) p)) (cvP q Q p) zm := by
    intro p j hj hjM hw hl
    have h := hD.walk_core Q hq hQ h2 p.length p j true (M + j) [] (Nat.le_refl _) hj hjM hw
      (by simp only [ARep.valid, cvDA]; omega) rfl (by simp; omega)
    have hd := hD.d_pos Q true j hj hjM
    simp only [dpos, if_true] at hd
    rw [hd] at h
    exact MEq.trans (one_mmul _ _ _).symm h
  intro p v hw hl
  cases p with
  | nil => simp at hl
  | cons s p' =>
    obtain ⟨hs, hsrc, hw'⟩ := hw
    rcases hD.step_cases s hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, rfl⟩
    · have ht := hD.tgt_α i hi
      rw [ht] at hw'
      have h := hu p' 1 (Nat.le_refl 1) (by omega) hw' (by simp at hl; omega)
      simp only [cvP, cvEnd]
      rw [ht]
      intro a ha b hb
      rw [mmul_congr (MEq.refl (q.dim v) (q.dim (1 + 1)) (cvA q Q (αS i))) h a ha b hb, mmul_zm_right]
    · rw [hD.src_β i hi] at hsrc; subst hsrc
      exact hu _ 1 (Nat.le_refl 1) (by omega) ⟨hs, hD.src_β i hi, hw'⟩ (by omega)
    · rw [hD.src_a j hj1 hj2] at hsrc; subst hsrc
      exact hu _ j hj1 (by omega) ⟨hs, hD.src_a j hj1 hj2, hw'⟩ (by omega)
    · rw [hD.src_b j hj1 hj2] at hsrc; subst hsrc
      exact hu _ (j + 1) (by omega) (by omega) ⟨hs, hD.src_b j hj1 hj2, hw'⟩ (by omega)

end

end N2.HW
