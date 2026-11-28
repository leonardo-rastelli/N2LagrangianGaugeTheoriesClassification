import N2Classification.Families.SUDual
import N2Classification.Families.USpDim
import N2Classification.Families.SUCas

/-!
# `C n`: the duality on `ω₁`, `ω₂`, `2ω₁`

Orthogonal coordinates `X₀, …, Xₙ₋₁` (and `Xₙ = 0`): `λₖ = Xₖ - Xₖ₊₁`.  The reflections
`sᵢ` (`i < n-1`) swap `Xᵢ, Xᵢ₊₁`; `sₙ₋₁` flips the sign of `Xₙ₋₁`.  For `C n`, `-w₀ = 1`,
and we trace `toAntidominant` to `-λ` on the three admissible weights.
-/

namespace N2

def chainC (n i j : Nat) : Int :=
  if i = n - 2 ∧ j = n - 1 then -2 else if i = n - 1 ∧ j = n - 2 then -1 else chain i j

theorem cartanC_getD (n k i : Nat) (hk : k < n) (hi : i < n) :
    ((cartanC n).getD k []).getD i 0 = chainC n k i := by
  simp [cartanC, chainCartan, chainC, hk, hi]

theorem reflectC_iw (n : Nat) (F : Nat → Int) (i : Nat) (hi : i < n) :
    (C n).reflect (iw n F) i = iw n (fun k => F k - F i * chainC n k i) := by
  unfold SimpleData.reflect
  rw [show (iw n F).length = n by simp [iw]]
  apply iw_congr; intro k hk
  rw [iw_getD n F k hk, iw_getD n F i hi]
  simp only [C]
  rw [cartanC_getD n k i hk hi]

/-- Flip the sign of coordinate `p`. -/
def flipX (X : Nat → Int) (p : Nat) : Nat → Int := fun k => if k = p then -X k else X k

theorem reflectC_swap (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (i : Nat) (hi : i + 1 < n) :
    (C n).reflect (dyn n X) i = dyn n (swapX X i) := by
  unfold dyn
  rw [reflectC_iw n _ i (by omega)]
  apply iw_congr; intro k hk
  simp only [swapX, chainC, chain]
  grind

theorem reflectC_flip (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (hX : X n = 0) :
    (C n).reflect (dyn n X) (n - 1) = dyn n (flipX X (n - 1)) := by
  unfold dyn
  rw [reflectC_iw n _ (n - 1) (by omega)]
  apply iw_congr; intro k hk
  simp only [flipX, chainC, chain]
  grind

theorem taC_step (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (i fuel : Nat) (hi : i + 1 < n)
    (hpos : X (i + 1) < X i) (hneg : ∀ k, k < i → X k ≤ X (k + 1)) :
    (C n).toAntidominant (fuel + 1) (dyn n X) = (C n).toAntidominant fuel (dyn n (swapX X i)) := by
  have h := firstPos_some (fun k => X k - X (k + 1)) n 0 i (by omega) (by (try dsimp only); omega)
    (fun k hk => by have := hneg k hk; (try dsimp only); omega)
  simp only [Nat.zero_add] at h
  have hr := reflectC_swap n hn X i hi
  unfold dyn iw at hr
  simp only [SimpleData.toAntidominant, dyn, iw, h, hr]

theorem taC_flip (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (fuel : Nat) (hX : X n = 0)
    (hpos : 0 < X (n - 1)) (hneg : ∀ k, k < n - 1 → X k ≤ X (k + 1)) :
    (C n).toAntidominant (fuel + 1) (dyn n X) =
      (C n).toAntidominant fuel (dyn n (flipX X (n - 1))) := by
  have h := firstPos_some (fun k => X k - X (k + 1)) n 0 (n - 1) (by omega)
    (by (try dsimp only); rw [show n - 1 + 1 = n by omega, hX]; omega)
    (fun k hk => by have := hneg k hk; (try dsimp only); omega)
  simp only [Nat.zero_add] at h
  have hr := reflectC_flip n hn X hX
  unfold dyn iw at hr
  simp only [SimpleData.toAntidominant, dyn, iw, h, hr]

theorem taC_done (n : Nat) (X : Nat → Int) (hneg : ∀ k, k < n → X k ≤ X (k + 1)) :
    ∀ fuel, (C n).toAntidominant fuel (dyn n X) = dyn n X := by
  have h := firstPos_none (fun k => X k - X (k + 1)) n 0
    (fun k hk => by have := hneg k hk; (try dsimp only); omega)
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [SimpleData.toAntidominant, dyn, iw, h]

/-! ## Chains -/

section
variable (n : Nat) (hn : 3 ≤ n)
include hn

theorem chainC_left (v : Int) (hv : 0 < v) : ∀ q fuel, q < n → q ≤ fuel →
    (C n).toAntidominant fuel (dyn n (Xl q v)) = dyn n (Xl 0 v)
  | 0, fuel, _, _ => by
      apply taC_done; intro k hk; simp only [Xl]; grind
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taC_step n (by omega) _ q f (by omega) (by simp only [Xl]; grind)
        (by intro k hk; simp only [Xl]; grind)]
      rw [dyn_congr (Y := Xl q v) (by intro k _; simp only [swapX, Xl]; grind)]
      exact chainC_left v hv q f (by omega) (by omega)

theorem chainC_right (v : Int) (hv : 0 < v) : ∀ d p fuel, p + 1 + d = n → d + n ≤ fuel →
    (C n).toAntidominant fuel (dyn n (Xr p v)) = dyn n (Xl 0 v)
  | 0, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [show p = n - 1 by omega, taC_flip n (by omega) _ f (by simp only [Xr]; grind)
        (by simp only [Xr]; grind) (by intro k hk; simp only [Xr]; grind)]
      rw [dyn_congr (Y := Xl (n - 1) v) (by intro k _; simp only [flipX, Xr, Xl]; grind)]
      exact chainC_left n hn v hv (n - 1) f (by omega) (by omega)
  | d + 1, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taC_step n (by omega) _ p f (by omega) (by simp only [Xr]; grind)
        (by intro k hk; simp only [Xr]; grind)]
      rw [dyn_congr (Y := Xr (p + 1) v) (by intro k _; simp only [swapX, Xr]; grind)]
      exact chainC_right v hv d (p + 1) f (by omega) (by omega)

/-- `W q`: `-1` at `0` and at `q`. -/
theorem chainC_W : ∀ q fuel, 1 ≤ q → q < n → q ≤ fuel + 1 →
    (C n).toAntidominant fuel (dyn n (XN 0 q)) = dyn n (XN 0 1)
  | 0, _, h, _, _ => absurd h (by omega)
  | 1, fuel, _, _, _ => by
      apply taC_done; intro k hk; simp only [XN]; grind
  | q + 2, fuel, _, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taC_step n (by omega) _ (q + 1) f (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dyn_congr (Y := XN 0 (q + 1)) (by intro k _; simp only [swapX, XN]; grind)]
      exact chainC_W (q + 1) f (by omega) (by omega) (by omega)

/-- `V q`: `-1` at `q`, `+1` at `n-1`. -/
theorem chainC_V : ∀ q fuel, q + 1 < n → q + n ≤ fuel →
    (C n).toAntidominant fuel (dyn n (XA (n - 1) q)) = dyn n (XN 0 1)
  | 0, fuel, _, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taC_flip n (by omega) _ f (by simp only [XA]; grind) (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dyn_congr (Y := XN 0 (n - 1)) (by intro k _; simp only [flipX, XA, XN]; grind)]
      exact chainC_W n hn (n - 1) f (by omega) (by omega) (by omega)
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taC_step n (by omega) _ q f (by omega) (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dyn_congr (Y := XA (n - 1) q) (by intro k _; simp only [swapX, XA]; grind)]
      exact chainC_V q f (by omega) (by omega)

theorem chainC_zigzag : ∀ d a fuel, a + 2 + d = n → 2 * d + 2 + 2 * n ≤ fuel →
    (C n).toAntidominant fuel (dyn n (XS a)) = dyn n (XN 0 1)
  | 0, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [taC_flip n (by omega) _ (f + 1) (by simp only [XS]; grind) (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [taC_step n (by omega) _ (n - 2) f (by omega) (by simp only [flipX, XS]; grind)
        (by intro k hk; simp only [flipX, XS]; grind)]
      rw [dyn_congr (Y := XA (n - 1) (n - 2)) (by intro k _; simp only [swapX, flipX, XS, XA]; grind)]
      exact chainC_V n hn (n - 2) f (by omega) (by omega)
  | d + 1, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [taC_step n (by omega) _ (a + 1) (f + 1) (by omega) (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [dyn_congr (Y := XT a) (by intro k _; simp only [swapX, XS, XT]; grind)]
      rw [taC_step n (by omega) _ a f (by omega) (by simp only [XT]; grind)
        (by intro k hk; simp only [XT]; grind)]
      rw [dyn_congr (Y := XS (a + 1)) (by intro k _; simp only [swapX, XS, XT]; grind)]
      exact chainC_zigzag d (a + 1) f (by omega) (by omega)

end

theorem length_rootBlockC (L : Nat) (hL : 1 ≤ L) : (rootBlockC L).length = 2 * L - 1 := by
  simp [rootBlockC]; omega

theorem length_rootsC : ∀ n, (rootsC n).length = n * n
  | 0 => rfl
  | m + 1 => by
      simp only [rootsC, List.length_append, List.length_map, length_rootBlockC (m + 1) (by omega),
        length_rootsC m]
      grind

theorem dual_of_chainC (n : Nat) (a : List Nat) (f : Nat → Nat) (X Y : Nat → Int) (b : List Nat)
    (ha : a = wv n f) (hX : ∀ k, k < n → (f k : Int) = X k - X (k + 1))
    (hchain : (C n).toAntidominant ((C n).roots.length + 1) (dyn n X) = dyn n Y)
    (hb : b = wv n (fun k => (-(Y k - Y (k + 1))).toNat)) : (C n).dual a = b := by
  unfold SimpleData.dual
  have e1 : (wv n f).map Int.ofNat = iw n (fun k => (f k : Int)) := by
    simp [wv, iw, List.map_map]
  have e2 : (dyn n Y).map (fun x => (-x).toNat) = wv n (fun k => (-(Y k - Y (k + 1))).toNat) := by
    simp [dyn, iw, wv, List.map_map]
  rw [ha, e1, show iw n (fun k => (f k : Int)) = dyn n X from iw_congr hX, hchain, e2, hb]

theorem rootsC_len (n : Nat) : (C n).roots.length = n * n := length_rootsC n

theorem dualC_first (n : Nat) (hn : 3 ≤ n) (v : Nat) (hv : 0 < v) :
    (C n).dual (w1 n 0 v) = w1 n 0 v := by
  apply dual_of_chainC n _ _ (Xr 0 v) (Xl 0 v) _ rfl
  · intro k hk; simp only [Xr]; (repeat' split) <;> omega
  · have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    exact chainC_right n hn v (by omega) (n - 1) 0 _ (by omega) (by rw [rootsC_len]; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [Xl]; (repeat' split) <;> omega

theorem dualC_second (n : Nat) (hn : 3 ≤ n) : (C n).dual (w1 n 1 1) = w1 n 1 1 := by
  apply dual_of_chainC n _ _ (XS 0) (XN 0 1) _ rfl
  · intro k hk; simp only [XS]; (repeat' split) <;> omega
  · have : 4 * n ≤ n * n + 3 := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
      grind
    exact chainC_zigzag n hn (n - 2) 0 _ (by omega) (by rw [rootsC_len]; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [XN]; (repeat' split) <;> omega

end N2
