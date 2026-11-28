import N2Classification.Quiver.Decorated

/-!
# Q5 (a): decorated SU quivers — the bounded / Dynkin dichotomy

One-dimensional "arm" lemmas (concave sequences ending in a virtual zero), used to bound
the labels of decorated SU quivers whose bare graph is a path or a `T(p,q,r)`.
-/

namespace N2.Quiver
namespace DecBound

open Shifted

/-- An arm `0, 1, …, ℓ` (position `0` = the vertex it hangs from), virtual `f (ℓ+1) = 0`,
concave with non-negative decrements `c`. -/
structure Arm (ℓ : Nat) (f c : Nat → Int) : Prop where
  zero : f (ℓ + 1) = 0
  nonneg : ∀ i, i ≤ ℓ → 0 ≤ f i
  cnn : ∀ i, 1 ≤ i → i ≤ ℓ → 0 ≤ c i
  conc : ∀ i, 1 ≤ i → i ≤ ℓ → f (i - 1) + f (i + 1) + c i ≤ 2 * f i

variable {ℓ : Nat} {f c : Nat → Int}

theorem Arm.slope_mono (h : Arm ℓ f c) : ∀ m i, 1 ≤ i → i + m ≤ ℓ + 1 →
    f (i + m) - f (i + m - 1) ≤ f i - f (i - 1) := by
  intro m
  induction m with
  | zero => intro i _ _; simp
  | succ m ih =>
      intro i h1 h2
      have e1 := ih i h1 (by omega)
      have e2 := h.conc (i + m) (by omega) (by omega)
      have e3 := h.cnn (i + m) (by omega) (by omega)
      rw [show i + (m + 1) - 1 = i + m by omega, show i + (m + 1) = i + m + 1 by omega]
      omega

theorem Arm.slope_le (h : Arm ℓ f c) {i j : Nat} (h1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ ℓ + 1) :
    f j - f (j - 1) ≤ f i - f (i - 1) := by
  have := h.slope_mono (j - i) i h1 (by omega)
  rwa [show i + (j - i) = j by omega] at this

/-- After a non-positive slope the arm is non-increasing. -/
theorem Arm.noninc (h : Arm ℓ f c) {i : Nat} (h1 : 1 ≤ i) (hD : f i - f (i - 1) ≤ 0) :
    ∀ m, i + m ≤ ℓ + 1 → f (i + m) ≤ f i := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have e1 := ih (by omega)
      have e2 := h.slope_le (i := i) (j := i + m + 1) h1 (by omega) hm
      rw [show i + m + 1 - 1 = i + m by omega] at e2
      rw [show i + (m + 1) = i + m + 1 by omega]
      omega

theorem Arm.tail_le (h : Arm ℓ f c) {i : Nat} (h1 : 1 ≤ i) (hi : i ≤ ℓ + 1)
    (hD : f i - f (i - 1) ≤ 0) : f (ℓ + 1) ≤ f i := by
  have := h.noninc h1 hD (ℓ + 1 - i) (by omega)
  rwa [show i + (ℓ + 1 - i) = ℓ + 1 by omega] at this

/-- Two-step chord: `−f j ≤ 2 (f (j+1) − f j)` when the slope is negative. -/
theorem Arm.two_step (h : Arm ℓ f c) {j : Nat} (hj : j + 2 ≤ ℓ + 1)
    (hD : f (j + 1) - f j ≤ 0) : - f j ≤ 2 * (f (j + 1) - f j) := by
  have s2 := h.slope_le (i := j + 1) (j := j + 2) (by omega) (by omega) hj
  simp only [show j + 1 - 1 = j by omega, show j + 2 - 1 = j + 1 by omega] at s2
  have t := h.tail_le (i := j + 2) (by omega) hj (by
    simp only [show j + 2 - 1 = j + 1 by omega]; omega)
  have z := h.zero
  omega

theorem Arm.three_step (h : Arm ℓ f c) {j : Nat} (hj : j + 3 ≤ ℓ + 1)
    (hD : f (j + 1) - f j ≤ 0) : - f j ≤ 3 * (f (j + 1) - f j) := by
  have s2 := h.slope_le (i := j + 1) (j := j + 2) (by omega) (by omega) (by omega)
  have s3 := h.slope_le (i := j + 1) (j := j + 3) (by omega) (by omega) hj
  simp only [show j + 1 - 1 = j by omega, show j + 2 - 1 = j + 1 by omega,
    show j + 3 - 1 = j + 2 by omega] at s2 s3
  have t := h.tail_le (i := j + 3) (by omega) hj (by
    simp only [show j + 3 - 1 = j + 2 by omega]; omega)
  have z := h.zero
  omega

/-- `f 0 ≤ 2 f 1` on a non-empty arm. -/
theorem Arm.s1 (h : Arm ℓ f c) (hℓ : 1 ≤ ℓ) : f 0 ≤ 2 * f 1 := by
  have := h.nonneg 0 (by omega)
  by_cases hD : f 1 - f 0 ≤ 0
  · have := h.two_step (j := 0) (by omega) hD; simp only [Nat.zero_add] at this; omega
  · omega

/-- `2 f 0 ≤ 3 f 1` on an arm of length `≥ 2`. -/
theorem Arm.s2 (h : Arm ℓ f c) (hℓ : 2 ≤ ℓ) : 2 * f 0 ≤ 3 * f 1 := by
  have := h.nonneg 0 (by omega)
  by_cases hD : f 1 - f 0 ≤ 0
  · have := h.three_step (j := 0) (by omega) hD; simp only [Nat.zero_add] at this; omega
  · omega

/-- At an interior position: `2 (f j − f (j−1)) ≥ 2 c j − f j`. -/
theorem Arm.int (h : Arm ℓ f c) {j : Nat} (h1 : 1 ≤ j) (h2 : j < ℓ) :
    2 * c j - f j ≤ 2 * (f j - f (j - 1)) := by
  have e := h.conc j h1 (by omega)
  have := h.nonneg j (by omega)
  by_cases hD : f (j + 1) - f j ≤ 0
  · have := h.two_step (j := j) (by omega) hD; omega
  · omega

/-- At the end: `f ℓ − f (ℓ−1) ≥ c ℓ − f ℓ`. -/
theorem Arm.fin (h : Arm ℓ f c) (hℓ : 1 ≤ ℓ) : c ℓ - f ℓ ≤ f ℓ - f (ℓ - 1) := by
  have e := h.conc ℓ (by omega) (Nat.le_refl _)
  have z := h.zero
  omega

/-- A half-loop (`f ≤ c + 2`, `f ≤ 2c`) anywhere on the arm: `f 1 ≥ f 0 − 2`. -/
theorem Arm.half (h : Arm ℓ f c) {j : Nat} (h1 : 1 ≤ j) (h2 : j ≤ ℓ)
    (ha : f j ≤ c j + 2) (hb : f j ≤ 2 * c j) : f 0 - 2 ≤ f 1 := by
  have m := h.slope_le (i := 1) (j := j) (by omega) h1 (by omega)
  simp only [show (1 : Nat) - 1 = 0 by rfl] at m
  rcases Nat.lt_or_ge j ℓ with hj | hj
  · have := h.int h1 hj; omega
  · have := h.fin (show 1 ≤ ℓ by omega)
    rw [show ℓ = j by omega] at this; omega

/-- First slope `≤ 0` and an interior half-loop force `f 0 ≤ 4`. -/
theorem Arm.half_int_le (h : Arm ℓ f c) (hD : f 1 - f 0 ≤ 0) {j : Nat} (h1 : 1 ≤ j)
    (h2 : j < ℓ) (ha : f j ≤ c j + 2) (hb : f j ≤ 2 * c j) : f 0 ≤ 4 := by
  have hi := h.int h1 h2
  have m : ∀ i, 1 ≤ i → i ≤ j → f j - f (j - 1) ≤ f i - f (i - 1) :=
    fun i hi1 hij => h.slope_le hi1 hij (by omega)
  -- all slopes up to `j` vanish, so `f 0 = f j`
  have hz : ∀ i, i ≤ j → f i = f 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hij
        have a := m (i + 1) (by omega) hij
        have b := h.slope_le (i := 1) (j := i + 1) (by omega) (by omega) (by omega)
        simp only [show i + 1 - 1 = i by omega, show (1 : Nat) - 1 = 0 by rfl] at a b
        have := ih (by omega); omega
  have := hz j (Nat.le_refl _)
  have := m 1 (by omega) h1
  simp only [show (1 : Nat) - 1 = 0 by rfl] at this
  omega

/-- First slope `≤ 0` and two half-loops' worth at the end (`2 f ℓ ≤ c ℓ + 4`, `4 ≤ f ℓ`)
force `f 0 ≤ 4`. -/
theorem Arm.double_end_le (h : Arm ℓ f c) (hℓ : 1 ≤ ℓ) (hD : f 1 - f 0 ≤ 0)
    (ha : 2 * f ℓ ≤ c ℓ + 4) (hb : 4 ≤ f ℓ) : f 0 ≤ 4 := by
  have hf := h.fin hℓ
  have m : ∀ i, 1 ≤ i → i ≤ ℓ → f ℓ - f (ℓ - 1) ≤ f i - f (i - 1) :=
    fun i hi1 hij => h.slope_le hi1 hij (by omega)
  have hz : ∀ i, i ≤ ℓ → f i = f 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hij
        have a := m (i + 1) (by omega) hij
        have b := h.slope_le (i := 1) (j := i + 1) (by omega) (by omega) (by omega)
        simp only [show i + 1 - 1 = i by omega, show (1 : Nat) - 1 = 0 by rfl] at a b
        have := ih (by omega); omega
  have := hz ℓ (Nat.le_refl _)
  have := m 1 (by omega) hℓ
  simp only [show (1 : Nat) - 1 = 0 by rfl] at this
  omega

/-- First slope `≤ 0`: the whole arm is bounded by `f 0`. -/
theorem Arm.le_base (h : Arm ℓ f c) (hD : f 1 - f 0 ≤ 0) : ∀ i, i ≤ ℓ → f i ≤ f 0 := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact Int.le_refl _
  · have := h.noninc (i := 1) (Nat.le_refl 1) (by simpa using hD) (i - 1) (by omega)
    rw [show 1 + (i - 1) = i by omega] at this
    omega

/-- Doubling along the arm. -/
theorem Arm.dbl (h : Arm ℓ f c) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ ℓ) : f (i + 1) ≤ 2 * f i := by
  have := h.conc i h1 h2; have := h.cnn i h1 h2; have := h.nonneg (i - 1) (by omega); omega


/-! ## From the quiver to arms -/

theorem fsum_two' (m : Nat) (g : Nat → Nat) {x z : Nat} (hx : x < m) (hz : z < m)
    (hxz : x ≠ z) : g x + g z ≤ fsum m g := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [fsum_succ]
      by_cases h1 : x = m
      · subst h1; have := single_le_fsum x g (show z < x by omega); omega
      · by_cases h2 : z = m
        · subst h2; have := single_le_fsum z g (show x < z by omega); omega
        · have := ih (by omega) (by omega); omega

theorem fsum_three' (m : Nat) (g : Nat → Nat) {x y z : Nat} (hx : x < m) (hy : y < m)
    (hz : z < m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : g x + g y + g z ≤ fsum m g := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [fsum_succ]
      by_cases h1 : x = m
      · subst h1; have := fsum_two' x g (show y < x by omega) (show z < x by omega) hyz; omega
      · by_cases h2 : y = m
        · subst h2; have := fsum_two' y g (show x < y by omega) (show z < y by omega) hxz; omega
        · by_cases h3 : z = m
          · subst h3; have := fsum_two' z g (show x < z by omega) (show y < z by omega) hxy
            omega
          · have := ih (by omega) (by omega) (by omega); omega

/-- The decoration load `aᵢ(Nᵢ−2) + sᵢ(Nᵢ+2)`. -/
def load (N a s : Nat → Nat) (i : Nat) : Nat := a i * (N i - 2) + s i * (N i + 2)

section
variable {n : Nat} {A : Nat → Nat → Nat} {N a s : Nat → Nat}

theorem load_x1 (_hN : 2 ≤ N i) (ha : 0 < a i → 4 ≤ N i) (hx : 1 ≤ a i + s i) :
    N i ≤ load N a s i + 2 ∧ N i ≤ 2 * load N a s i := by
  unfold load
  rcases Nat.eq_zero_or_pos (a i) with h0 | h0
  · rw [h0]; have : 1 ≤ s i := by omega
    have := Nat.mul_le_mul_right (N i + 2) this; omega
  · have h4 := ha h0
    have := Nat.mul_le_mul_right (N i - 2) (show 1 ≤ a i by omega); omega

theorem load_x2 (_hN : 2 ≤ N i) (ha : 0 < a i → 4 ≤ N i) (hx : 2 ≤ a i + s i)
    (hc : load N a s i ≤ 2 * N i) :
    2 * N i ≤ load N a s i + 4 ∧ 4 ≤ N i := by
  unfold load at hc ⊢
  rcases Nat.eq_zero_or_pos (a i) with h0 | h0
  · rw [h0] at hc ⊢; have : 2 ≤ s i := by omega
    have := Nat.mul_le_mul_right (N i + 2) this; omega
  · have h4 := ha h0
    rcases Nat.eq_zero_or_pos (s i) with h1 | h1
    · rw [h1] at hc ⊢; have := Nat.mul_le_mul_right (N i - 2) (show 2 ≤ a i by omega); omega
    · have := Nat.mul_le_mul_right (N i - 2) (show 1 ≤ a i by omega)
      have := Nat.mul_le_mul_right (N i + 2) (show 1 ≤ s i by omega); omega

variable {P : Pattern} {vs : List Nat} (hiso : IsoTo n A P vs)
  (hbal : Decorated.DecBal n A N a s)

/-- Labels, loads and decorations at pattern vertices. -/
def nn (N : Nat → Nat) (vs : List Nat) (b : Nat) : Int := (N (vs.getD b 0) : Int)
def cc (N a s : Nat → Nat) (vs : List Nat) (b : Nat) : Int := (load N a s (vs.getD b 0) : Int)

include hiso hbal

theorem bal0 {b : Nat} (hb : b < P.m) : cc N a s vs b ≤ 2 * nn N vs b := by
  obtain ⟨hf, _, _⟩ := Decorated.iso_data hiso
  have := hbal _ (hf.lt b hb)
  unfold cc nn load; omega

theorem bal1 {b b1 : Nat} (hb : b < P.m) (hb1 : b1 < P.m) (h1 : 1 ≤ P.adj b b1) :
    nn N vs b1 + cc N a s vs b ≤ 2 * nn N vs b := by
  obtain ⟨hf, _, hadj⟩ := Decorated.iso_data hiso
  have hB := hbal _ (hf.lt b hb)
  have := single_le_fsum n (fun j => A (vs.getD b 0) j * N j) (hf.lt b1 hb1)
  have hA := hadj b hb b1 hb1
  have : N (vs.getD b1 0) ≤ A (vs.getD b 0) (vs.getD b1 0) * N (vs.getD b1 0) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold cc nn load; (try simp only at *); omega

theorem bal2 {b b1 b2 : Nat} (hb : b < P.m) (hb1 : b1 < P.m) (hb2 : b2 < P.m) (h12 : b1 ≠ b2)
    (h1 : 1 ≤ P.adj b b1) (h2 : 1 ≤ P.adj b b2) :
    nn N vs b1 + nn N vs b2 + cc N a s vs b ≤ 2 * nn N vs b := by
  obtain ⟨hf, _, hadj⟩ := Decorated.iso_data hiso
  have hB := hbal _ (hf.lt b hb)
  have := fsum_two' n (fun j => A (vs.getD b 0) j * N j) (hf.lt b1 hb1) (hf.lt b2 hb2)
    (fun h => h12 (hf.inj _ hb1 _ hb2 h))
  have := hadj b hb b1 hb1; have := hadj b hb b2 hb2
  have : N (vs.getD b1 0) ≤ A (vs.getD b 0) (vs.getD b1 0) * N (vs.getD b1 0) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have : N (vs.getD b2 0) ≤ A (vs.getD b 0) (vs.getD b2 0) * N (vs.getD b2 0) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold cc nn load; (try simp only at *); omega

theorem bal3 {b b1 b2 b3 : Nat} (hb : b < P.m) (hb1 : b1 < P.m) (hb2 : b2 < P.m)
    (hb3 : b3 < P.m) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (h1 : 1 ≤ P.adj b b1) (h2 : 1 ≤ P.adj b b2) (h3 : 1 ≤ P.adj b b3) :
    nn N vs b1 + nn N vs b2 + nn N vs b3 + cc N a s vs b ≤ 2 * nn N vs b := by
  obtain ⟨hf, _, hadj⟩ := Decorated.iso_data hiso
  have hB := hbal _ (hf.lt b hb)
  have := fsum_three' n (fun j => A (vs.getD b 0) j * N j) (hf.lt b1 hb1) (hf.lt b2 hb2)
    (hf.lt b3 hb3) (fun h => h12 (hf.inj _ hb1 _ hb2 h)) (fun h => h13 (hf.inj _ hb1 _ hb3 h))
    (fun h => h23 (hf.inj _ hb2 _ hb3 h))
  have := hadj b hb b1 hb1; have := hadj b hb b2 hb2; have := hadj b hb b3 hb3
  have : N (vs.getD b1 0) ≤ A (vs.getD b 0) (vs.getD b1 0) * N (vs.getD b1 0) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have : N (vs.getD b2 0) ≤ A (vs.getD b 0) (vs.getD b2 0) * N (vs.getD b2 0) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have : N (vs.getD b3 0) ≤ A (vs.getD b 0) (vs.getD b3 0) * N (vs.getD b3 0) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold cc nn load; (try simp only at *); omega

end

section
variable {n : Nat} {A : Nat → Nat → Nat} {N a s : Nat → Nat} {vs : List Nat}
  (hbal : Decorated.DecBal n A N a s)

theorem tri_adj1 {p q r b b' : Nat} (h : Graph.TriAdj p q r b b') : 1 ≤ (tri p q r).adj b b' := by
  rw [Graph.tri_adj, if_pos h]; exact Nat.le_refl 1

theorem path_adj1 {k b b' : Nat} (h : (b' = b + 1 ∧ b' < k) ∨ (b = b' + 1 ∧ b < k)) :
    1 ≤ (path k).adj b b' := by
  rw [Graph.path_adj, if_pos h]; exact Nat.le_refl 1

include hbal

/-- An arm of `T(p,q,r)`, starting at `s0`, of length `ℓ`. -/
theorem tri_arm {p q r s0 ℓ : Nat} (hiso : IsoTo n A (tri p q r) vs)
    (hs : (s0 = 1 ∧ ℓ = p) ∨ (s0 = p + 1 ∧ ℓ = q) ∨ (s0 = p + q + 1 ∧ ℓ = r)) :
    Arm ℓ (fun i => if i = 0 then nn N vs 0 else if i ≤ ℓ then nn N vs (s0 + i - 1) else 0)
      (fun i => cc N a s vs (s0 + i - 1)) := by
  have hm : (tri p q r).m = 1 + p + q + r := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [show ℓ + 1 ≠ 0 by omega, show ¬ ℓ + 1 ≤ ℓ by omega, if_false]
  · intro i _; try dsimp only
    by_cases h0 : i = 0
    · rw [if_pos h0]; unfold nn; omega
    · rw [if_neg h0]; split <;> (try unfold nn) <;> omega
  · intro i _ _; unfold cc; omega
  · intro i h1 h2
    let pr : Nat := if i = 1 then 0 else s0 + i - 2
    have hpr : (if i - 1 = 0 then nn N vs 0 else if i - 1 ≤ ℓ then nn N vs (s0 + (i - 1) - 1)
        else 0) = nn N vs pr := by
      simp only [pr]; by_cases h : i = 1
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_pos (by omega), if_neg h, show s0 + (i - 1) - 1 = s0 + i - 2 by omega]
    have key : ∀ u w, Graph.ArmE s0 ℓ u w → Graph.TriAdj p q r u w ∧ Graph.TriAdj p q r w u := by
      intro u w h
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl (Or.inl h), Or.inl (Or.inr h)⟩
      · exact ⟨Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inl (Or.inr h))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))⟩
    have hpr1 : Graph.TriAdj p q r (s0 + i - 1) pr := by
      simp only [pr]; split
      · exact (key 0 (s0 + i - 1) (by unfold Graph.ArmE; omega)).2
      · exact (key (s0 + i - 2) (s0 + i - 1) (by unfold Graph.ArmE; omega)).2
    have hprl : pr < 1 + p + q + r := by simp only [pr]; split <;> omega
    have hprn : pr ≠ s0 + i := by simp only [pr]; split <;> omega
    simp only [show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, if_false, if_pos h2]
    rw [hpr]
    by_cases hl : i + 1 ≤ ℓ
    · rw [if_pos hl, show s0 + (i + 1) - 1 = s0 + i by omega]
      have := bal2 (P := tri p q r) hiso hbal (b := s0 + i - 1) (b1 := pr) (b2 := s0 + i)
        (by rw [hm]; omega) (by rw [hm]; exact hprl) (by rw [hm]; omega) hprn
        (tri_adj1 (p := p) (q := q) (r := r) hpr1)
        (tri_adj1 (p := p) (q := q) (r := r) (b := s0 + i - 1) (b' := s0 + i)
          (key (s0 + i - 1) (s0 + i) (by unfold Graph.ArmE; omega)).1)
      omega
    · rw [if_neg hl]
      have := bal1 (P := tri p q r) hiso hbal (b := s0 + i - 1) (b1 := pr)
        (by rw [hm]; omega) (by rw [hm]; exact hprl) (tri_adj1 (p := p) (q := q) (r := r) hpr1)
      omega

/-- The arm of the path `0 … k−1` to the right of `p`. -/
theorem path_arm_r {k p : Nat} (hiso : IsoTo n A (path k) vs) (hp : p < k) :
    Arm (k - 1 - p) (fun i => if i ≤ k - 1 - p then nn N vs (p + i) else 0)
      (fun i => cc N a s vs (p + i)) := by
  have hm : (path k).m = k := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [show ¬ (k - 1 - p + 1 ≤ k - 1 - p) by omega, if_false]
  · intro i _; (try dsimp only); split <;> (try unfold nn) <;> omega
  · intro i _ _; unfold cc; omega
  · intro i h1 h2
    simp only [if_pos h2, if_pos (show i - 1 ≤ k - 1 - p by omega)]
    by_cases hl : i + 1 ≤ k - 1 - p
    · rw [if_pos hl]
      have := bal2 hiso hbal (b := p + i) (b1 := p + (i - 1)) (b2 := p + (i + 1))
        (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega) (by omega)
        (path_adj1 (by omega)) (path_adj1 (by omega))
      omega
    · rw [if_neg hl]
      have := bal1 hiso hbal (b := p + i) (b1 := p + (i - 1))
        (by rw [hm]; omega) (by rw [hm]; omega) (path_adj1 (by omega))
      omega

/-- The arm of the path to the left of `p`. -/
theorem path_arm_l {k p : Nat} (hiso : IsoTo n A (path k) vs) (hp : p < k) :
    Arm p (fun i => if i ≤ p then nn N vs (p - i) else 0) (fun i => cc N a s vs (p - i)) := by
  have hm : (path k).m = k := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [show ¬ (p + 1 ≤ p) by omega, if_false]
  · intro i _; (try dsimp only); split <;> (try unfold nn) <;> omega
  · intro i _ _; unfold cc; omega
  · intro i h1 h2
    simp only [if_pos h2, if_pos (show i - 1 ≤ p by omega)]
    by_cases hl : i + 1 ≤ p
    · rw [if_pos hl]
      have := bal2 hiso hbal (b := p - i) (b1 := p - (i - 1)) (b2 := p - (i + 1))
        (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega) (by omega)
        (path_adj1 (by omega)) (path_adj1 (by omega))
      omega
    · rw [if_neg hl]
      have := bal1 hiso hbal (b := p - i) (b1 := p - (i - 1))
        (by rw [hm]; omega) (by rw [hm]; omega) (path_adj1 (by omega))
      omega

end

/-! ## Named arm functions -/

def armF (N : Nat → Nat) (vs : List Nat) (s0 ℓ i : Nat) : Int :=
  if i = 0 then nn N vs 0 else if i ≤ ℓ then nn N vs (s0 + i - 1) else 0
def armC (N a s : Nat → Nat) (vs : List Nat) (s0 i : Nat) : Int := cc N a s vs (s0 + i - 1)
def pathR (N : Nat → Nat) (vs : List Nat) (p ℓ i : Nat) : Int :=
  if i ≤ ℓ then nn N vs (p + i) else 0
def pathRC (N a s : Nat → Nat) (vs : List Nat) (p i : Nat) : Int := cc N a s vs (p + i)
def pathL (N : Nat → Nat) (vs : List Nat) (p i : Nat) : Int :=
  if i ≤ p then nn N vs (p - i) else 0
def pathLC (N a s : Nat → Nat) (vs : List Nat) (p i : Nat) : Int := cc N a s vs (p - i)

theorem armF_zero {N : Nat → Nat} {vs : List Nat} {s0 ℓ : Nat} :
    armF N vs s0 ℓ 0 = nn N vs 0 := by simp [armF]
theorem armF_of {N : Nat → Nat} {vs : List Nat} {s0 ℓ i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ ℓ) :
    armF N vs s0 ℓ i = nn N vs (s0 + i - 1) := by
  unfold armF; rw [if_neg (by omega), if_pos h2]
theorem pathR_of {N : Nat → Nat} {vs : List Nat} {p ℓ i : Nat} (h2 : i ≤ ℓ) :
    pathR N vs p ℓ i = nn N vs (p + i) := by unfold pathR; rw [if_pos h2]
theorem pathL_of {N : Nat → Nat} {vs : List Nat} {p i : Nat} (h2 : i ≤ p) :
    pathL N vs p i = nn N vs (p - i) := by unfold pathL; rw [if_pos h2]

section
variable {n : Nat} {A : Nat → Nat → Nat} {N a s : Nat → Nat} {vs : List Nat}
  (hbal : Decorated.DecBal n A N a s)
include hbal

theorem tri_arm' {p q r s0 ℓ : Nat} (hiso : IsoTo n A (tri p q r) vs)
    (hs : (s0 = 1 ∧ ℓ = p) ∨ (s0 = p + 1 ∧ ℓ = q) ∨ (s0 = p + q + 1 ∧ ℓ = r)) :
    Arm ℓ (armF N vs s0 ℓ) (armC N a s vs s0) := tri_arm hbal hiso hs
theorem path_arm_r' {k p : Nat} (hiso : IsoTo n A (path k) vs) (hp : p < k) :
    Arm (k - 1 - p) (pathR N vs p (k - 1 - p)) (pathRC N a s vs p) := path_arm_r hbal hiso hp
theorem path_arm_l' {k p : Nat} (hiso : IsoTo n A (path k) vs) (hp : p < k) :
    Arm p (pathL N vs p) (pathLC N a s vs p) := path_arm_l hbal hiso hp

end

/-! ## Vertex facts -/

/-- Number of rank-two tensors at a pattern vertex. -/
def xx (a s : Nat → Nat) (vs : List Nat) (b : Nat) : Nat := a (vs.getD b 0) + s (vs.getD b 0)

section
variable {n : Nat} {A : Nat → Nat → Nat} {N a s : Nat → Nat} {P : Pattern} {vs : List Nat}
  (hiso : IsoTo n A P vs) (hbal : Decorated.DecBal n A N a s)
  (hN : ∀ i < n, 2 ≤ N i) (ha4 : ∀ i < n, 0 < a i → 4 ≤ N i)
include hiso hbal hN ha4

theorem vN {b : Nat} (hb : b < P.m) : 2 ≤ nn N vs b := by
  obtain ⟨hf, _, _⟩ := Decorated.iso_data hiso
  have := hN _ (hf.lt b hb); unfold nn; omega

theorem vx1 {b : Nat} (hb : b < P.m) (hx : 1 ≤ xx a s vs b) :
    nn N vs b ≤ cc N a s vs b + 2 ∧ nn N vs b ≤ 2 * cc N a s vs b := by
  obtain ⟨hf, _, _⟩ := Decorated.iso_data hiso
  have := load_x1 (hN _ (hf.lt b hb)) (ha4 _ (hf.lt b hb)) hx
  unfold nn cc; omega

theorem vx2 {b : Nat} (hb : b < P.m) (hx : 2 ≤ xx a s vs b) :
    2 * nn N vs b ≤ cc N a s vs b + 4 ∧ 4 ≤ nn N vs b := by
  obtain ⟨hf, _, _⟩ := Decorated.iso_data hiso
  have h0 := bal0 hiso hbal hb
  have := load_x2 (hN _ (hf.lt b hb)) (ha4 _ (hf.lt b hb)) hx (by unfold nn cc at h0; omega)
  unfold nn cc; omega

theorem vx3 {b : Nat} (hb : b < P.m) (hx : 3 ≤ xx a s vs b) :
    3 * nn N vs b ≤ cc N a s vs b + 6 := by
  obtain ⟨hf, _, _⟩ := Decorated.iso_data hiso
  have hN' := hN _ (hf.lt b hb)
  unfold nn cc load; unfold xx at hx
  have : 3 * (N (vs.getD b 0) - 2) ≤ (a (vs.getD b 0) + s (vs.getD b 0)) * (N (vs.getD b 0) - 2) :=
    Nat.mul_le_mul_right _ hx
  have : s (vs.getD b 0) * (N (vs.getD b 0) - 2) ≤ s (vs.getD b 0) * (N (vs.getD b 0) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul] at *
  omega

end

theorem cc_nn {N a s : Nat → Nat} {vs : List Nat} {b : Nat} : 0 ≤ cc N a s vs b := by
  unfold cc; omega

/-! ## The `D` case: `T(1,1,r)` -/

section
variable {n : Nat} {A : Nat → Nat → Nat} {N a s : Nat → Nat} {vs : List Nat}
  (hbal : Decorated.DecBal n A N a s)
  (hN : ∀ i < n, 2 ≤ N i) (ha4 : ∀ i < n, 0 < a i → 4 ≤ N i)
include hbal hN ha4

theorem dcase {r : Nat} (hr : 1 ≤ r) (hiso : IsoTo n A (tri 1 1 r) vs)
    (hdec : ∃ b < 3 + r, 1 ≤ xx a s vs b) :
    (∀ b < 3 + r, nn N vs b ≤ 24) ∨
      ∃ e, (e = 2 + r ∨ (r = 1 ∧ (e = 1 ∨ e = 2))) ∧
        ∀ b < 3 + r, xx a s vs b = if b = e then 1 else 0 := by
  have hm : (tri 1 1 r).m = 3 + r := by show 1 + 1 + 1 + r = 3 + r; omega
  have Aα := tri_arm' (s0 := 1) (ℓ := 1) hbal hiso (by omega)
  have Aβ := tri_arm' (s0 := 2) (ℓ := 1) hbal hiso (by omega)
  have Aγ := tri_arm' (s0 := 3) (ℓ := r) hbal hiso (by omega)
  have ctr := bal3 (P := tri 1 1 r) hiso hbal (b := 0) (b1 := 1) (b2 := 2) (b3 := 3)
    (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega)
    (by omega) (by omega) (by omega)
    (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
    (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
    (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
  have c0 : 0 ≤ cc N a s vs 0 := cc_nn
  have sα := Aα.s1 (by omega)
  have sβ := Aβ.s1 (by omega)
  have sγ := Aγ.s1 hr
  rw [armF_zero, armF_of (by omega) (by omega)] at sα sβ sγ
  simp only [show 1 + 1 - 1 = 1 from rfl, show 2 + 1 - 1 = 2 from rfl,
    show 3 + 1 - 1 = 3 from rfl] at sα sβ sγ
  have sγ2 : 2 ≤ r → 2 * nn N vs 0 ≤ 3 * nn N vs 3 := by
    intro h2; have := Aγ.s2 h2
    rw [armF_zero, armF_of (by omega) (by omega)] at this; simpa using this
  have hDγ : armF N vs 3 r 1 - armF N vs 3 r 0 ≤ 0 := by
    rw [armF_zero, armF_of (by omega) hr]; simp only [show 3 + 1 - 1 = 3 from rfl]; omega
  have γb : ∀ j, 1 ≤ j → j ≤ r → nn N vs (2 + j) ≤ nn N vs 0 := by
    intro j h1 h2
    have := Aγ.le_base hDγ j h2
    rw [armF_zero, armF_of h1 h2, show 3 + j - 1 = 2 + j by omega] at this; exact this
  -- half-loops
  have x1 : ∀ b, b < 3 + r → 1 ≤ xx a s vs b →
      nn N vs b ≤ cc N a s vs b + 2 ∧ nn N vs b ≤ 2 * cc N a s vs b :=
    fun b hb hx => vx1 hiso hbal hN ha4 (by rw [hm]; exact hb) hx
  have x2 : ∀ b, b < 3 + r → 2 ≤ xx a s vs b →
      2 * nn N vs b ≤ cc N a s vs b + 4 ∧ 4 ≤ nn N vs b :=
    fun b hb hx => vx2 hiso hbal hN ha4 (by rw [hm]; exact hb) hx
  have h0 : 1 ≤ xx a s vs 0 → nn N vs 0 ≤ 4 := by
    intro hx; have := x1 0 (by omega) hx; omega
  have hα : 1 ≤ xx a s vs 1 → nn N vs 0 - 2 ≤ nn N vs 1 := by
    intro hx; have := x1 1 (by omega) hx
    have := Aα.half (j := 1) (by omega) (by omega)
      (by rw [armF_of (by omega) (by omega)]; unfold armC; exact this.1)
      (by rw [armF_of (by omega) (by omega)]; unfold armC; exact this.2)
    rw [armF_zero, armF_of (by omega) (by omega)] at this; exact this
  have hβ : 1 ≤ xx a s vs 2 → nn N vs 0 - 2 ≤ nn N vs 2 := by
    intro hx; have := x1 2 (by omega) hx
    have := Aβ.half (j := 1) (by omega) (by omega)
      (by rw [armF_of (by omega) (by omega)]; unfold armC; exact this.1)
      (by rw [armF_of (by omega) (by omega)]; unfold armC; exact this.2)
    rw [armF_zero, armF_of (by omega) (by omega)] at this; exact this
  have hγ : ∀ j, 1 ≤ j → j ≤ r → 1 ≤ xx a s vs (2 + j) → nn N vs 0 - 2 ≤ nn N vs 3 := by
    intro j h1 h2 hx; have := x1 (2 + j) (by omega) hx
    have := Aγ.half (j := j) h1 h2
      (by rw [armF_of h1 h2]; unfold armC; rw [show 3 + j - 1 = 2 + j by omega]; exact this.1)
      (by rw [armF_of h1 h2]; unfold armC; rw [show 3 + j - 1 = 2 + j by omega]; exact this.2)
    rw [armF_zero, armF_of (by omega) hr] at this; exact this
  have hγi : ∀ j, 1 ≤ j → j < r → 1 ≤ xx a s vs (2 + j) → nn N vs 0 ≤ 4 := by
    intro j h1 h2 hx; have := x1 (2 + j) (by omega) hx
    have := Aγ.half_int_le hDγ (j := j) h1 h2
      (by rw [armF_of h1 (by omega)]; unfold armC; rw [show 3 + j - 1 = 2 + j by omega]; exact this.1)
      (by rw [armF_of h1 (by omega)]; unfold armC; rw [show 3 + j - 1 = 2 + j by omega]; exact this.2)
    rwa [armF_zero] at this
  have hγe : 2 ≤ xx a s vs (2 + r) → nn N vs 0 ≤ 4 := by
    intro hx; have := x2 (2 + r) (by omega) hx
    have := Aγ.double_end_le hr hDγ
      (by rw [armF_of hr (Nat.le_refl _)]; unfold armC; rw [show 3 + r - 1 = 2 + r by omega]; exact this.1)
      (by rw [armF_of hr (Nat.le_refl _)]; rw [show 3 + r - 1 = 2 + r by omega]; exact this.2)
    rwa [armF_zero] at this
  have hα2 : 2 ≤ xx a s vs 1 → nn N vs 0 ≤ 4 := by
    intro hx; have := x2 1 (by omega) hx
    have := bal1 (P := tri 1 1 r) hiso hbal (b := 1) (b1 := 0) (by rw [hm]; omega)
      (by rw [hm]; omega) (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
    omega
  have hβ2 : 2 ≤ xx a s vs 2 → nn N vs 0 ≤ 4 := by
    intro hx; have := x2 2 (by omega) hx
    have := bal1 (P := tri 1 1 r) hiso hbal (b := 2) (b1 := 0) (by rw [hm]; omega)
      (by rw [hm]; omega) (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
    omega
  by_cases hsmall : nn N vs 0 ≤ 12
  · left
    intro b hb
    have := cc_nn (N := N) (a := a) (s := s) (vs := vs) (b := 0)
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | rfl | h3
    · omega
    · omega
    · omega
    · have := γb (b - 2) (by omega) (by omega); rw [show 2 + (b - 2) = b by omega] at this; omega
  · right
    have e0 : xx a s vs 0 = 0 := by
      apply Classical.byContradiction; intro h; have := h0 (by omega); omega
    have ei : ∀ j, 1 ≤ j → j < r → xx a s vs (2 + j) = 0 := by
      intro j h1 h2; apply Classical.byContradiction; intro h; have := hγi j h1 h2 (by omega); omega
    have ee : xx a s vs (2 + r) ≤ 1 := by
      apply Classical.byContradiction; intro h; have := hγe (by omega); omega
    have e1 : xx a s vs 1 ≤ 1 := by
      apply Classical.byContradiction; intro h; have := hα2 (by omega); omega
    have e2 : xx a s vs 2 ≤ 1 := by
      apply Classical.byContradiction; intro h; have := hβ2 (by omega); omega
    have g1 : 1 ≤ xx a s vs 1 → r = 1 := by
      intro hx; have := hα hx
      apply Classical.byContradiction; intro hr1; have := sγ2 (by omega); omega
    have g2 : 1 ≤ xx a s vs 2 → r = 1 := by
      intro hx; have := hβ hx
      apply Classical.byContradiction; intro hr1; have := sγ2 (by omega); omega
    have g12 : ¬ (1 ≤ xx a s vs 1 ∧ 1 ≤ xx a s vs 2) := by
      rintro ⟨h1, h2⟩; have := hα h1; have := hβ h2; omega
    have g1e : ¬ (1 ≤ xx a s vs 1 ∧ 1 ≤ xx a s vs (2 + r)) := by
      rintro ⟨h1, h2⟩; have := hα h1; have := hγ r hr (Nat.le_refl _) h2; omega
    have g2e : ¬ (1 ≤ xx a s vs 2 ∧ 1 ≤ xx a s vs (2 + r)) := by
      rintro ⟨h1, h2⟩; have := hβ h1; have := hγ r hr (Nat.le_refl _) h2; omega
    obtain ⟨b0, hb0, hx0⟩ := hdec
    have hall : ∀ e, xx a s vs e = 1 → (∀ b, b < 3 + r → b ≠ e → xx a s vs b = 0) →
        ∀ b < 3 + r, xx a s vs b = if b = e then 1 else 0 := by
      intro e he hz b hb; split
      · subst_vars; exact he
      · exact hz b hb (by assumption)
    have zrest : ∀ b, b < 3 + r → b ≠ 0 → b ≠ 1 → b ≠ 2 → b ≠ 2 + r → xx a s vs b = 0 := by
      intro b hb h0' h1' h2' he'
      have := ei (b - 2) (by omega) (by omega); rwa [show 2 + (b - 2) = b by omega] at this
    by_cases hE : 1 ≤ xx a s vs (2 + r)
    · refine ⟨2 + r, Or.inl rfl, hall _ (by omega) ?_⟩
      intro b hb hne
      by_cases hb1 : b = 1
      · subst hb1; apply Classical.byContradiction; intro h; exact g1e ⟨by omega, hE⟩
      by_cases hb2 : b = 2
      · subst hb2; apply Classical.byContradiction; intro h; exact g2e ⟨by omega, hE⟩
      by_cases hb0' : b = 0
      · subst hb0'; exact e0
      exact zrest b hb hb0' hb1 hb2 hne
    · by_cases h1 : 1 ≤ xx a s vs 1
      · have hr1 := g1 h1
        refine ⟨1, Or.inr ⟨hr1, Or.inl rfl⟩, hall _ (by omega) ?_⟩
        intro b hb hne
        by_cases hb2 : b = 2
        · subst hb2; apply Classical.byContradiction; intro h; exact g12 ⟨h1, by omega⟩
        by_cases hb0' : b = 0
        · subst hb0'; exact e0
        by_cases hbe : b = 2 + r
        · subst hbe; omega
        exact zrest b hb hb0' hne hb2 hbe
      · have h2 : 1 ≤ xx a s vs 2 := by
          apply Classical.byContradiction; intro h2
          by_cases hb0e : b0 = 0
          · subst hb0e; omega
          by_cases hb01 : b0 = 1
          · subst hb01; omega
          by_cases hb02 : b0 = 2
          · subst hb02; omega
          by_cases hb0r : b0 = 2 + r
          · subst hb0r; omega
          have := zrest b0 hb0 hb0e hb01 hb02 hb0r; omega
        have hr1 := g2 h2
        refine ⟨2, Or.inr ⟨hr1, Or.inr rfl⟩, hall _ (by omega) ?_⟩
        intro b hb hne
        by_cases hb1 : b = 1
        · subst hb1; omega
        by_cases hb0' : b = 0
        · subst hb0'; exact e0
        by_cases hbe : b = 2 + r
        · subst hbe; omega
        exact zrest b hb hb0' hb1 hne hbe

/-! ## The `E` cases: `T(1,2,q)`, `2 ≤ q ≤ 4` -/

theorem ecase {q : Nat} (hq : 2 ≤ q) (hq4 : q ≤ 4) (hiso : IsoTo n A (tri 1 2 q) vs)
    (hdec : ∃ b < 4 + q, 1 ≤ xx a s vs b) : ∀ b < 4 + q, nn N vs b ≤ 192 := by
  have hm : (tri 1 2 q).m = 4 + q := by show 1 + 1 + 2 + q = 4 + q; omega
  have Aα := tri_arm' (s0 := 1) (ℓ := 1) hbal hiso (by omega)
  have Aβ := tri_arm' (s0 := 2) (ℓ := 2) hbal hiso (by omega)
  have Aγ := tri_arm' (s0 := 4) (ℓ := q) hbal hiso (by omega)
  have ctr := bal3 (P := tri 1 2 q) hiso hbal (b := 0) (b1 := 1) (b2 := 2) (b3 := 4)
    (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega) (by rw [hm]; omega)
    (by omega) (by omega) (by omega)
    (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
    (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
    (tri_adj1 (by unfold Graph.TriAdj Graph.ArmE; omega))
  have c0 : 0 ≤ cc N a s vs 0 := cc_nn
  have sα := Aα.s1 (by omega)
  have sβ := Aβ.s2 (by omega)
  have sγ := Aγ.s2 hq
  rw [armF_zero, armF_of (by omega) (by omega)] at sα sβ sγ
  simp only [show 1 + 1 - 1 = 1 from rfl, show 2 + 1 - 1 = 2 from rfl,
    show 4 + 1 - 1 = 4 from rfl] at sα sβ sγ
  have x1 : ∀ b, b < 4 + q → 1 ≤ xx a s vs b →
      nn N vs b ≤ cc N a s vs b + 2 ∧ nn N vs b ≤ 2 * cc N a s vs b :=
    fun b hb hx => vx1 hiso hbal hN ha4 (by rw [hm]; exact hb) hx
  have hb0 : nn N vs 0 ≤ 12 := by
    obtain ⟨b, hb, hx⟩ := hdec
    have hxb := x1 b hb hx
    rcases (show b = 0 ∨ b = 1 ∨ (2 ≤ b ∧ b ≤ 3) ∨ 4 ≤ b by omega) with rfl | rfl | hb2 | hb4
    · omega
    · have := Aα.half (j := 1) (by omega) (by omega)
        (by rw [armF_of (by omega) (by omega)]; unfold armC; exact hxb.1)
        (by rw [armF_of (by omega) (by omega)]; unfold armC; exact hxb.2)
      rw [armF_zero, armF_of (by omega) (by omega)] at this; simp at this; omega
    · have := Aβ.half (j := b - 1) (by omega) (by omega)
        (by rw [armF_of (by omega) (by omega)]; unfold armC
            rw [show 2 + (b - 1) - 1 = b by omega]; exact hxb.1)
        (by rw [armF_of (by omega) (by omega)]; unfold armC
            rw [show 2 + (b - 1) - 1 = b by omega]; exact hxb.2)
      rw [armF_zero, armF_of (by omega) (by omega)] at this; simp at this; omega
    · have := Aγ.half (j := b - 3) (by omega) (by omega)
        (by rw [armF_of (by omega) (by omega)]; unfold armC
            rw [show 4 + (b - 3) - 1 = b by omega]; exact hxb.1)
        (by rw [armF_of (by omega) (by omega)]; unfold armC
            rw [show 4 + (b - 3) - 1 = b by omega]; exact hxb.2)
      rw [armF_zero, armF_of (by omega) (by omega)] at this; simp at this; omega
  have dβ := Aβ.dbl (i := 1) (by omega) (by omega)
  rw [armF_of (by omega) (by omega), armF_of (by omega) (by omega)] at dβ
  have dγ : ∀ i, 1 ≤ i → i < q → nn N vs (4 + i) ≤ 2 * nn N vs (3 + i) := by
    intro i h1 h2
    have := Aγ.dbl (i := i) h1 (by omega)
    rw [armF_of (by omega) (by omega), armF_of (by omega) (by omega),
      show 4 + (i + 1) - 1 = 4 + i by omega, show 4 + i - 1 = 3 + i by omega] at this
    exact this
  simp only [show 2 + (1 + 1) - 1 = 3 from rfl, show 2 + 1 - 1 = 2 from rfl] at dβ
  intro b hb
  have := cc_nn (N := N) (a := a) (s := s) (vs := vs) (b := 0)
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := dγ 1 (by omega) (by omega); simp only [Nat.reduceAdd] at this; omega
  · have := dγ 1 (by omega) (by omega); have := dγ 2 (by omega) (by omega)
    simp only [Nat.reduceAdd] at *; omega
  · have := dγ 1 (by omega) (by omega); have := dγ 2 (by omega) (by omega)
    have := dγ 3 (by omega) (by omega); simp only [Nat.reduceAdd] at *; omega

/-! ## The path case -/

theorem ppivot {k p : Nat} (hk2 : 2 ≤ k) (hp : p < k) (hiso : IsoTo n A (path k) vs) :
    (2 ≤ xx a s vs p → ∀ b < k, nn N vs b ≤ 8) ∧
    (1 ≤ xx a s vs p → 0 < p → p + 1 < k →
      (4 ≤ k ∨ 1 ≤ xx a s vs (p - 1) ∨ 1 ≤ xx a s vs (p + 1)) → ∀ b < k, nn N vs b ≤ 12) := by
  have hm : (path k).m = k := rfl
  have AL := path_arm_l' hbal hiso hp
  have AR := path_arm_r' hbal hiso hp
  have L0 : pathL N vs p 0 = nn N vs p := by rw [pathL_of (by omega)]; rfl
  have R0 : pathR N vs p (k - 1 - p) 0 = nn N vs p := by rw [pathR_of (by omega)]; rfl
  have L1 : 1 ≤ p → pathL N vs p 1 = nn N vs (p - 1) := fun h => pathL_of h
  have R1 : p + 1 < k → pathR N vs p (k - 1 - p) 1 = nn N vs (p + 1) :=
    fun h => pathR_of (by omega)
  have L1z : p = 0 → pathL N vs p 1 = 0 := by intro h; unfold pathL; rw [if_neg (by omega)]
  have R1z : p + 1 = k → pathR N vs p (k - 1 - p) 1 = 0 := by
    intro h; unfold pathR; rw [if_neg (by omega)]
  -- all labels are bounded by the pivot once both first slopes are `≤ 0`
  have pall : (1 ≤ p → nn N vs (p - 1) ≤ nn N vs p) → (p + 1 < k → nn N vs (p + 1) ≤ nn N vs p) →
      ∀ b < k, nn N vs b ≤ nn N vs p := by
    intro hL hR b hb
    rcases Nat.lt_or_ge b p with hbp | hbp
    · have := AL.le_base (by
          rcases Nat.eq_zero_or_pos p with h | h
          · rw [L1z h, L0]; have := vN hiso hbal hN ha4 (b := p) (by rw [hm]; omega); omega
          · rw [L1 h, L0]; have := hL h; omega) (p - b) (by omega)
      rw [pathL_of (by omega), L0, show p - (p - b) = b by omega] at this; exact this
    · have := AR.le_base (by
          rcases Nat.lt_or_ge (p + 1) k with h | h
          · rw [R1 h, R0]; have := hR h; omega
          · rw [R1z (by omega), R0]; have := vN hiso hbal hN ha4 (b := p) (by rw [hm]; omega); omega)
        (b - p) (by omega)
      rw [pathR_of (by omega), R0, show p + (b - p) = b by omega] at this; exact this
  have sL : 1 ≤ p → nn N vs p ≤ 2 * nn N vs (p - 1) := by
    intro h; have := AL.s1 h; rwa [L0, L1 h] at this
  have sR : p + 1 < k → nn N vs p ≤ 2 * nn N vs (p + 1) := by
    intro h; have := AR.s1 (by omega); rwa [R0, R1 h] at this
  have cp : 0 ≤ cc N a s vs p := cc_nn
  constructor
  · intro hx
    have x2 := vx2 hiso hbal hN ha4 (b := p) (by rw [hm]; exact hp) hx
    -- neighbours are at most `4`
    have nL : 1 ≤ p → nn N vs (p - 1) + cc N a s vs p ≤ 2 * nn N vs p := fun h =>
      bal1 hiso hbal (by rw [hm]; exact hp) (by rw [hm]; omega) (path_adj1 (by omega))
    have nR : p + 1 < k → nn N vs (p + 1) + cc N a s vs p ≤ 2 * nn N vs p := fun h =>
      bal1 hiso hbal (by rw [hm]; exact hp) (by rw [hm]; omega) (path_adj1 (by omega))
    have hall := pall (fun h => by have := nL h; omega) (fun h => by have := nR h; omega)
    have hp8 : nn N vs p ≤ 8 := by
      rcases Nat.eq_zero_or_pos p with h | h
      · have := nR (by omega); have := sR (by omega); omega
      · have := nL h; have := sL h; omega
    intro b hb; have := hall b hb; omega
  · intro hx h0 hk hcase
    have x1 := vx1 hiso hbal hN ha4 (b := p) (by rw [hm]; exact hp) hx
    have ctr := bal2 hiso hbal (b := p) (b1 := p - 1) (b2 := p + 1) (by rw [hm]; exact hp)
      (by rw [hm]; omega) (by rw [hm]; omega) (by omega) (path_adj1 (by omega))
      (path_adj1 (by omega))
    have s1 := sL h0; have s2 := sR hk
    have hall := pall (fun _ => by omega) (fun _ => by omega)
    have hp12 : nn N vs p ≤ 12 := by
      rcases hcase with h4 | hl | hr
      · rcases Nat.lt_or_ge 1 p with h | h
        · have := AL.s2 h; rw [L0, L1 (by omega)] at this; omega
        · have := AR.s2 (by omega); rw [R0, R1 hk] at this; omega
      · have xl := vx1 hiso hbal hN ha4 (b := p - 1) (by rw [hm]; omega) hl
        have := AL.half (j := 1) (by omega) h0
          (by rw [L1 h0]; unfold pathLC; exact xl.1) (by rw [L1 h0]; unfold pathLC; exact xl.2)
        rw [L0, L1 h0] at this; omega
      · have xr := vx1 hiso hbal hN ha4 (b := p + 1) (by rw [hm]; omega) hr
        have := AR.half (j := 1) (by omega) (by omega)
          (by rw [R1 hk]; unfold pathRC; exact xr.1) (by rw [R1 hk]; unfold pathRC; exact xr.2)
        rw [R0, R1 hk] at this; omega
    intro b hb; have := hall b hb; omega

theorem pcase {k : Nat} (hk : 1 ≤ k) (hiso : IsoTo n A (path k) vs) :
    (∀ b < k, nn N vs b ≤ 12) ∨
    (∀ b < k, xx a s vs b ≤ 1 ∧ (1 ≤ xx a s vs b → b = 0 ∨ b = k - 1)) ∨
    (k = 3 ∧ ∀ b < 3, xx a s vs b = if b = 1 then 1 else 0) ∨ (k = 1 ∧ xx a s vs 0 ≤ 2) := by
  have hm : (path k).m = k := rfl
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- one vertex
    have hk1' : k = 1 := by omega
    subst hk1'
    by_cases h3 : 3 ≤ xx a s vs 0
    · left; intro b hb
      have := vx3 hiso hbal hN ha4 (b := 0) (by rw [hm]; omega) h3
      have := bal0 hiso hbal (P := path 1) (b := 0) (by rw [hm]; omega)
      rw [show b = 0 by omega]; omega
    · by_cases h2 : 2 ≤ xx a s vs 0
      · right; right; right; exact ⟨rfl, by omega⟩
      · right; left; intro b hb; rw [show b = 0 by omega]; omega
  · by_cases hx2 : ∃ p < k, 2 ≤ xx a s vs p
    · obtain ⟨p, hp, hx⟩ := hx2
      left; intro b hb; have := (ppivot hbal hN ha4 hk2 hp hiso).1 hx b hb; omega
    have hle : ∀ b < k, xx a s vs b ≤ 1 := fun b hb => by
      apply Classical.byContradiction; intro h; exact hx2 ⟨b, hb, by omega⟩
    by_cases hint : ∃ p < k, 0 < p ∧ p + 1 < k ∧ 1 ≤ xx a s vs p
    · obtain ⟨p, hp, h0, hk', hx⟩ := hint
      by_cases hc : 4 ≤ k ∨ 1 ≤ xx a s vs (p - 1) ∨ 1 ≤ xx a s vs (p + 1)
      · left; exact (ppivot hbal hN ha4 hk2 hp hiso).2 hx h0 hk' hc
      · right; right; left
        have hk3 : k = 3 := by omega
        have hp1 : p = 1 := by omega
        subst hk3 hp1
        simp only [Nat.reduceSub, Nat.reduceAdd] at hc
        refine ⟨rfl, fun b hb => ?_⟩
        have := hle 1 (by omega)
        rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
        · simp only [show (0 : Nat) ≠ 1 by decide, if_false]; omega
        · simp only [if_true]; omega
        · simp only [show (2 : Nat) ≠ 1 by decide, if_false]; omega
    · right; left
      intro b hb
      refine ⟨hle b hb, fun hx => ?_⟩
      apply Classical.byContradiction; intro hne
      exact hint ⟨b, hb, by omega, by omega, hx⟩

end

/-! ## Transfer to quiver vertices -/

section
variable {n : Nat} {A : Nat → Nat → Nat} {P : Pattern} {vs : List Nat}
  (hiso : IsoTo n A P vs)
include hiso

theorem transfer_le {N : Nat → Nat} {C : Nat} (h : ∀ b < P.m, nn N vs b ≤ C) :
    ∀ i < n, N i ≤ C := by
  obtain ⟨_, hcov, _⟩ := Decorated.iso_data hiso
  intro i hi
  obtain ⟨b, hb, rfl⟩ := hcov i hi
  have := h b hb; unfold nn at this; omega

theorem transfer_ind {a s : Nat → Nat} {e : Nat} (he : e < P.m)
    (h : ∀ b < P.m, xx a s vs b = if b = e then 1 else 0) :
    ∀ i < n, a i + s i = if i = vs.getD e 0 then 1 else 0 := by
  obtain ⟨hf, hcov, _⟩ := Decorated.iso_data hiso
  intro i hi
  obtain ⟨b, hb, rfl⟩ := hcov i hi
  have := h b hb; unfold xx at this; rw [this]
  by_cases hbe : b = e
  · subst hbe; simp
  · rw [if_neg hbe, if_neg (fun h' => hbe (hf.inj _ hb _ he h'))]

end

end DecBound

open DecBound

/-- The decorated shapes that admit unbounded labels ("Dynkin type with half-loops"):
with `x = a + s` the number of rank-two tensors at each node,
* a path with `x ≤ 1`, supported on its end nodes (one end: finite `T_k`; both ends: the
  twisted affine `hpathB`, BT's "affine D" SU chain with two orientifold ends);
* `D_{r+3} = T(1,1,r)`, `r ≥ 1`, with a single half-loop at the end of the long arm (for
  `r = 1` at any of the three leaves): the folded `D̃` (`forkB`);
* the path on three vertices with one half-loop in the middle (`forkB 0`);
* a single node with `x ≤ 2` (`2Λ²`, `Λ² + S²`, …). -/
def DecDynkin (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Nat) : Prop :=
  (∃ k vs, IsoTo n A (path k) vs ∧ ∀ i < n, x i ≤ 1 ∧
      (0 < x i → i = vs.getD 0 0 ∨ i = vs.getD (k - 1) 0)) ∨
  (∃ r vs e, 1 ≤ r ∧ IsoTo n A (tri 1 1 r) vs ∧ (e = 2 + r ∨ (r = 1 ∧ (e = 1 ∨ e = 2))) ∧
      ∀ i < n, x i = if i = vs.getD e 0 then 1 else 0) ∨
  (∃ vs, IsoTo n A (path 3) vs ∧ ∀ i < n, x i = if i = vs.getD 1 0 then 1 else 0) ∨
  (n = 1 ∧ x 0 ≤ 2)

/-- **Decorated SU quivers: Dynkin shape or bounded ranks** (rank-free, size-free; BT §4.4,
"SU trunks"). A connected SU quiver with bifundamentals, adjoints, fundamentals, `aᵢ` copies
of `Λ²` (only at `SU(N)`, `N ≥ 4`) and `sᵢ` copies of `S²`, with at least one rank-two
tensor, is conformal only if either its shape with half-loops is one of the `DecDynkin`
shapes, or **all ranks are `≤ 192`**. (The bare graph is always finite ADE; the bound is
`12` on paths, `24` on `D`-shapes, `192` on `E`-shapes.) -/
theorem decorated_dichotomy (n : Nat) (A : Nat → Nat → Nat) (N a s : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported n A)
    (hconn : Connected n A) (hloop : ∀ i < n, A i i % 2 = 0) (hN : ∀ i < n, 2 ≤ N i)
    (ha4 : ∀ i < n, 0 < a i → 4 ≤ N i) (hbal : Decorated.DecBal n A N a s)
    (hdec : ∃ i < n, 0 < a i + s i) :
    DecDynkin n A (fun i => a i + s i) ∨ ∀ i < n, N i ≤ 192 := by
  obtain ⟨i₀, hi₀, hx₀⟩ := hdec
  have hb : ∀ i < n, fsum n (fun j => A i j * N j) + load N a s i ≤ 2 * N i := by
    intro i hi; have := hbal i hi; unfold load; omega
  rcases classification_shifted_nonneg n A N (load N a s) hn hsymm hsupp hconn hloop
      (fun i hi => by have := hN i hi; omega) hb with ⟨P, vs, hP, hiso⟩ | ⟨_, _, _, _, _, hc0, _⟩
  · obtain ⟨hf, hcov, _⟩ := Decorated.iso_data hiso
    obtain ⟨b₀, hb₀, hb₀e⟩ := hcov i₀ hi₀
    have hdecP : ∃ b < P.m, 1 ≤ xx a s vs b := ⟨b₀, hb₀, by unfold xx; rw [hb₀e]; omega⟩
    rcases hP with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · rcases pcase hbal hN ha4 hk hiso with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · right; have := transfer_le (C := 12) hiso h; intro i hi; have := this i hi; omega
      · left; left
        refine ⟨k, vs, hiso, fun i hi => ?_⟩
        obtain ⟨b, hb', rfl⟩ := hcov i hi
        have := h b hb'
        refine ⟨by unfold xx at this; exact this.1, fun hx => ?_⟩
        simp only at hx
        rcases this.2 (by unfold xx; omega) with h' | h' <;> rw [h']
        · exact Or.inl rfl
        · exact Or.inr rfl
      · left; right; right; left
        exact ⟨vs, hiso, transfer_ind hiso (show 1 < (path 3).m by decide) h⟩
      · left; right; right; right
        have hn1 : n = 1 := by
          obtain ⟨hlen, _, hlt, hall, _⟩ := hiso
          have h0 := hall 0 hn
          have h1 := hall (n - 1) (by omega)
          have hl : vs.length = 1 := hlen
          match vs, hl with
          | [v], _ => simp at h0 h1; omega
        subst hn1
        refine ⟨rfl, ?_⟩
        obtain ⟨b, hb', hbe⟩ := hcov 0 hn
        have hb0 : b = 0 := by have : b < 1 := hb'; omega
        subst hb0; unfold xx at h; rw [hbe] at h; exact h
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
      simp only [show r + 3 - 3 = r by omega] at hiso hdecP ⊢
      have hm : (tri 1 1 r).m = 3 + r := by show 1 + 1 + 1 + r = 3 + r; omega
      rw [hm] at hdecP
      rcases dcase hbal hN ha4 (show 1 ≤ r by omega) hiso hdecP with h | ⟨e, he, h⟩
      · right; have := transfer_le (C := 24) (P := tri 1 1 r) hiso (by rw [hm]; exact h)
        intro i hi; have := this i hi; omega
      · left; right; left
        refine ⟨r, vs, e, by omega, hiso, he, ?_⟩
        exact transfer_ind hiso (by rw [hm]; omega) (by rw [hm]; exact h)
    all_goals
      right
      have hm : ∀ q, (tri 1 2 q).m = 4 + q := fun q => by show 1 + 1 + 2 + q = 4 + q; omega
      rw [hm] at hdecP
      exact transfer_le (C := 192) hiso (by rw [hm]; exact ecase hbal hN ha4 (by omega) (by omega) hiso hdecP)
  · exfalso
    have h := hc0 i₀ hi₀
    unfold load at h
    rcases Nat.eq_zero_or_pos (a i₀) with ha | ha
    · have : 0 < s i₀ := by omega
      have := Nat.mul_pos this (show 0 < N i₀ + 2 by omega); omega
    · have h4 := ha4 i₀ hi₀ ha
      have := Nat.mul_pos ha (show 0 < N i₀ - 2 by omega); omega

/-- `DecBal` from the per-node conformality equation of the semisimple SU model
(`Semisimple/SULift.lean: sud_conformal_iff`, with `F` the number of fundamental
half-hypers, `a` = #Λ², `s` = #S², `N` the ranks). -/
theorem decBal_of_eq {n : Nat} {A : Nat → Nat → Nat} {N F a s : Nat → Nat}
    (h : ∀ i < n, 2 * fsum n (fun j => A i j * N j) + F i + 2 * (N i - 2) * a i +
      2 * (N i + 2) * s i = 4 * N i) : Decorated.DecBal n A N a s := by
  intro i hi
  have := h i hi
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (N i - 2), Nat.mul_comm (N i + 2)] at this
  omega

/-- `decorated_dichotomy` in the form of `sud_conformal_iff`'s per-node equation. (In the
semisimple model `Λ²` of `SU(3)` is the antifundamental: count it as a fundamental, so that
`Λ²` only occurs at `N ≥ 4`.) -/
theorem decorated_dichotomy_eq (n : Nat) (A : Nat → Nat → Nat) (N F a s : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported n A)
    (hconn : Connected n A) (hloop : ∀ i < n, A i i % 2 = 0) (hN : ∀ i < n, 2 ≤ N i)
    (ha4 : ∀ i < n, 0 < a i → 4 ≤ N i)
    (heq : ∀ i < n, 2 * fsum n (fun j => A i j * N j) + F i + 2 * (N i - 2) * a i +
      2 * (N i + 2) * s i = 4 * N i)
    (hdec : ∃ i < n, 0 < a i + s i) :
    DecDynkin n A (fun i => a i + s i) ∨ ∀ i < n, N i ≤ 192 :=
  decorated_dichotomy n A N a s hn hsymm hsupp hconn hloop hN ha4 (decBal_of_eq heq) hdec

end N2.Quiver
