import N2Classification.Families.USpDual
import N2Classification.Families.SODim

/-!
# `B n`, `D n`: the duality on `ω₁`, `ω₂`

Orthogonal coordinates `X₀, …, Xₙ₋₁`.

* `B n`: `λₖ = Xₖ - Xₖ₊₁` (`k < n-1`), `λₙ₋₁ = 2Xₙ₋₁` (`dynB`).  `sᵢ` (`i < n-1`) swaps
  `Xᵢ, Xᵢ₊₁`; `sₙ₋₁` flips the sign of `Xₙ₋₁`.
* `D n`: `λₖ = Xₖ - Xₖ₊₁` (`k < n-1`), `λₙ₋₁ = Xₙ₋₂ + Xₙ₋₁` (`dynD`).  `sᵢ` (`i < n-1`) swaps;
  `sₙ₋₁` maps `(Xₙ₋₂, Xₙ₋₁) ↦ (-Xₙ₋₁, -Xₙ₋₂)`.

We trace `toAntidominant` on `ω₁` and `ω₂` (both self-dual, for every `n`).
-/

namespace N2

/-! ## Generic stepping -/

theorem ta_step_gen (g : SimpleData) (n : Nat) (F : Nat → Int) (i fuel : Nat) (hi : i < n)
    (hpos : 0 < F i) (hneg : ∀ k, k < i → F k ≤ 0) (H : Nat → Int)
    (hr : g.reflect (iw n F) i = iw n H) :
    g.toAntidominant (fuel + 1) (iw n F) = g.toAntidominant fuel (iw n H) := by
  have h := firstPos_some F n 0 i hi hpos hneg
  simp only [Nat.zero_add] at h
  unfold iw at hr
  simp only [SimpleData.toAntidominant, iw, h, hr]

theorem ta_done_gen (g : SimpleData) (n : Nat) (F : Nat → Int) (hneg : ∀ k, k < n → F k ≤ 0) :
    ∀ fuel, g.toAntidominant fuel (iw n F) = iw n F := by
  have h := firstPos_none F n 0 hneg
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [SimpleData.toAntidominant, iw, h]

theorem reflect_iw_gen (g : SimpleData) (n : Nat) (f : Nat → Nat → Int)
    (hc : g.cartan = chainCartan n f) (F : Nat → Int) (i : Nat) (hi : i < n) :
    g.reflect (iw n F) i = iw n (fun k => F k - F i * f k i) := by
  unfold SimpleData.reflect
  rw [show (iw n F).length = n by simp [iw]]
  apply iw_congr; intro k hk
  rw [iw_getD n F k hk, iw_getD n F i hi, hc]
  simp [chainCartan, hk, hi]

theorem dual_of_chain_gen (g : SimpleData) (n : Nat) (a : List Nat) (f : Nat → Nat)
    (F H : Nat → Int) (b : List Nat)
    (ha : a = wv n f) (hX : ∀ k, k < n → (f k : Int) = F k)
    (hchain : g.toAntidominant (g.roots.length + 1) (iw n F) = iw n H)
    (hb : b = wv n (fun k => (-(H k)).toNat)) : g.dual a = b := by
  unfold SimpleData.dual
  have e1 : (wv n f).map Int.ofNat = iw n (fun k => (f k : Int)) := by
    simp [wv, iw, List.map_map]
  have e2 : (iw n H).map (fun x => (-x).toNat) = wv n (fun k => (-(H k)).toNat) := by
    simp [iw, wv, List.map_map]
  rw [ha, e1, show iw n (fun k => (f k : Int)) = iw n F from iw_congr hX, hchain, e2, hb]

/-! ## `B n` -/

def labB (n : Nat) (X : Nat → Int) : Nat → Int :=
  fun k => if k = n - 1 then 2 * X k else X k - X (k + 1)

def dynB (n : Nat) (X : Nat → Int) : List Int := iw n (labB n X)

def chainB (n i j : Nat) : Int :=
  if i = n - 2 ∧ j = n - 1 then -1 else if i = n - 1 ∧ j = n - 2 then -2 else chain i j

theorem dynB_congr {n : Nat} {X Y : Nat → Int} (h : ∀ k, k < n → X k = Y k) : dynB n X = dynB n Y := by
  unfold dynB labB; apply iw_congr; intro k hk
  by_cases h1 : k = n - 1
  · simp only [h1, if_true]; rw [h (n - 1) (by omega)]
  · simp only [h1, if_false]; rw [h k hk, h (k + 1) (by omega)]

theorem reflectB_swap (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (i : Nat) (hi : i + 1 < n) :
    (B n).reflect (dynB n X) i = dynB n (swapX X i) := by
  unfold dynB
  rw [reflect_iw_gen (B n) n (chainB n) rfl _ i (by omega)]
  apply iw_congr; intro k hk
  simp only [labB, swapX, chainB, chain]
  grind

theorem reflectB_flip (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) :
    (B n).reflect (dynB n X) (n - 1) = dynB n (flipX X (n - 1)) := by
  unfold dynB
  rw [reflect_iw_gen (B n) n (chainB n) rfl _ (n - 1) (by omega)]
  apply iw_congr; intro k hk
  simp only [labB, flipX, chainB, chain]
  grind

theorem taB_step (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (i fuel : Nat) (hi : i + 1 < n)
    (hpos : X (i + 1) < X i) (hneg : ∀ k, k < i → X k ≤ X (k + 1)) :
    (B n).toAntidominant (fuel + 1) (dynB n X) = (B n).toAntidominant fuel (dynB n (swapX X i)) :=
  ta_step_gen (B n) n _ i fuel (by omega) (by simp only [labB]; grind)
    (fun k hk => by have := hneg k hk; simp only [labB]; grind) _ (reflectB_swap n hn X i hi)

theorem taB_flip (n : Nat) (hn : 2 ≤ n) (X : Nat → Int) (fuel : Nat)
    (hpos : 0 < X (n - 1)) (hneg : ∀ k, k < n - 1 → X k ≤ X (k + 1)) :
    (B n).toAntidominant (fuel + 1) (dynB n X) =
      (B n).toAntidominant fuel (dynB n (flipX X (n - 1))) :=
  ta_step_gen (B n) n _ (n - 1) fuel (by omega) (by simp only [labB]; grind)
    (fun k hk => by have := hneg k hk; simp only [labB]; grind) _ (reflectB_flip n hn X)

theorem taB_done (n : Nat) (X : Nat → Int) (hneg : ∀ k, k + 1 < n → X k ≤ X (k + 1))
    (hlast : X (n - 1) ≤ 0) : ∀ fuel, (B n).toAntidominant fuel (dynB n X) = dynB n X :=
  ta_done_gen (B n) n _ (fun k hk => by
    simp only [labB]; split
    · rename_i h; rw [h]; omega
    · have := hneg k (by omega); omega)

section
variable (n : Nat) (hn : 3 ≤ n)
include hn

theorem chainB_left (v : Int) (hv : 0 < v) : ∀ q fuel, q < n → q ≤ fuel →
    (B n).toAntidominant fuel (dynB n (Xl q v)) = dynB n (Xl 0 v)
  | 0, fuel, _, _ => by
      apply taB_done <;> (try intro k hk) <;> simp only [Xl] <;> grind
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taB_step n (by omega) _ q f (by omega) (by simp only [Xl]; grind)
        (by intro k hk; simp only [Xl]; grind)]
      rw [dynB_congr (Y := Xl q v) (by intro k _; simp only [swapX, Xl]; grind)]
      exact chainB_left v hv q f (by omega) (by omega)

theorem chainB_right (v : Int) (hv : 0 < v) : ∀ d p fuel, p + 1 + d = n → d + n ≤ fuel →
    (B n).toAntidominant fuel (dynB n (Xr p v)) = dynB n (Xl 0 v)
  | 0, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [show p = n - 1 by omega, taB_flip n (by omega) _ f
        (by simp only [Xr]; grind) (by intro k hk; simp only [Xr]; grind)]
      rw [dynB_congr (Y := Xl (n - 1) v) (by intro k _; simp only [flipX, Xr, Xl]; grind)]
      exact chainB_left n hn v hv (n - 1) f (by omega) (by omega)
  | d + 1, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taB_step n (by omega) _ p f (by omega) (by simp only [Xr]; grind)
        (by intro k hk; simp only [Xr]; grind)]
      rw [dynB_congr (Y := Xr (p + 1) v) (by intro k _; simp only [swapX, Xr]; grind)]
      exact chainB_right v hv d (p + 1) f (by omega) (by omega)

theorem chainB_W : ∀ q fuel, 1 ≤ q → q < n → q ≤ fuel + 1 →
    (B n).toAntidominant fuel (dynB n (XN 0 q)) = dynB n (XN 0 1)
  | 0, _, h, _, _ => absurd h (by omega)
  | 1, fuel, _, _, _ => by
      apply taB_done <;> (try intro k hk) <;> simp only [XN] <;> grind
  | q + 2, fuel, _, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taB_step n (by omega) _ (q + 1) f (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dynB_congr (Y := XN 0 (q + 1)) (by intro k _; simp only [swapX, XN]; grind)]
      exact chainB_W (q + 1) f (by omega) (by omega) (by omega)

theorem chainB_V : ∀ q fuel, q + 1 < n → q + n ≤ fuel →
    (B n).toAntidominant fuel (dynB n (XA (n - 1) q)) = dynB n (XN 0 1)
  | 0, fuel, _, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taB_flip n (by omega) _ f (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dynB_congr (Y := XN 0 (n - 1)) (by intro k _; simp only [flipX, XA, XN]; grind)]
      exact chainB_W n hn (n - 1) f (by omega) (by omega) (by omega)
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taB_step n (by omega) _ q f (by omega) (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dynB_congr (Y := XA (n - 1) q) (by intro k _; simp only [swapX, XA]; grind)]
      exact chainB_V q f (by omega) (by omega)

theorem chainB_zigzag : ∀ d a fuel, a + 2 + d = n → 2 * d + 2 + 2 * n ≤ fuel →
    (B n).toAntidominant fuel (dynB n (XS a)) = dynB n (XN 0 1)
  | 0, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [taB_flip n (by omega) _ (f + 1) (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [taB_step n (by omega) _ (n - 2) f (by omega) (by simp only [flipX, XS]; grind)
        (by intro k hk; simp only [flipX, XS]; grind)]
      rw [dynB_congr (Y := XA (n - 1) (n - 2))
        (by intro k _; simp only [swapX, flipX, XS, XA]; grind)]
      exact chainB_V n hn (n - 2) f (by omega) (by omega)
  | d + 1, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [taB_step n (by omega) _ (a + 1) (f + 1) (by omega) (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [dynB_congr (Y := XT a) (by intro k _; simp only [swapX, XS, XT]; grind)]
      rw [taB_step n (by omega) _ a f (by omega) (by simp only [XT]; grind)
        (by intro k hk; simp only [XT]; grind)]
      rw [dynB_congr (Y := XS (a + 1)) (by intro k _; simp only [swapX, XS, XT]; grind)]
      exact chainB_zigzag d (a + 1) f (by omega) (by omega)

end

theorem blockB_length : ∀ L, (blockB (L + 1)).length = 2 * L + 1
  | 0 => rfl
  | L + 1 => by
      simp only [blockB, List.length_cons, List.length_append, List.length_map, blockB_length L, List.length_nil]
      omega

theorem rootBlockB_length : ∀ L, (rootBlockB (L + 1)).length = 2 * L + 1
  | 0 => rfl
  | L + 1 => by
      simp only [rootBlockB, List.length_cons, List.length_append, List.length_map,
        rootBlockB_length L, List.length_nil]
      omega

theorem rootsB_length : ∀ n, (rootsB n).length = n * n
  | 0 => rfl
  | m + 1 => by
      simp only [rootsB, List.length_append, List.length_map, rootBlockB_length m, rootsB_length m]
      grind

theorem dualB_first (n : Nat) (hn : 3 ≤ n) : (B n).dual (w1 n 0 1) = w1 n 0 1 := by
  apply dual_of_chain_gen (B n) n _ _ (labB n (Xr 0 1)) (labB n (Xl 0 1)) _ rfl
  · intro k hk; simp only [labB, Xr]; (repeat' split) <;> omega
  · have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    exact chainB_right n hn 1 (by omega) (n - 1) 0 _ (by omega)
      (by show _ ≤ (rootsB n).length + 1; rw [rootsB_length]; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [labB, Xl]; (repeat' split) <;> omega

theorem dualB_second (n : Nat) (hn : 3 ≤ n) : (B n).dual (w1 n 1 1) = w1 n 1 1 := by
  apply dual_of_chain_gen (B n) n _ _ (labB n (XS 0)) (labB n (XN 0 1)) _ rfl
  · intro k hk; simp only [labB, XS]; (repeat' split) <;> omega
  · have : 4 * n ≤ n * n + 3 := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
      grind
    exact chainB_zigzag n hn (n - 2) 0 _ (by omega)
      (by show _ ≤ (rootsB n).length + 1; rw [rootsB_length]; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [labB, XN]; (repeat' split) <;> omega

/-! ## `D n` -/

def labD (n : Nat) (X : Nat → Int) : Nat → Int :=
  fun k => if k = n - 1 then X (n - 2) + X (n - 1) else X k - X (k + 1)

def dynD (n : Nat) (X : Nat → Int) : List Int := iw n (labD n X)

def chainDf (n i j : Nat) : Int :=
  if i = j then 2
  else if (i = n - 1 ∧ j = n - 3) ∨ (i = n - 3 ∧ j = n - 1) then -1
  else if (i = n - 1 ∧ j = n - 2) ∨ (i = n - 2 ∧ j = n - 1) then 0
  else chain i j

/-- `sₙ₋₁` of `D n`. -/
def flipD (n : Nat) (X : Nat → Int) : Nat → Int :=
  fun k => if k = n - 2 then -X (n - 1) else if k = n - 1 then -X (n - 2) else X k

theorem dynD_congr {n : Nat} {X Y : Nat → Int} (h : ∀ k, k < n → X k = Y k) (hn : 2 ≤ n) :
    dynD n X = dynD n Y := by
  unfold dynD labD; apply iw_congr; intro k hk
  by_cases h1 : k = n - 1
  · simp only [h1, if_true]; rw [h (n - 1) (by omega), h (n - 2) (by omega)]
  · simp only [h1, if_false]; rw [h k hk, h (k + 1) (by omega)]

theorem reflectD_swap (n : Nat) (hn : 3 ≤ n) (X : Nat → Int) (i : Nat) (hi : i + 1 < n) :
    (D n).reflect (dynD n X) i = dynD n (swapX X i) := by
  unfold dynD
  rw [reflect_iw_gen (D n) n (chainDf n) rfl _ i (by omega)]
  apply iw_congr; intro k hk
  simp only [labD, swapX, chainDf, chain]
  grind

theorem reflectD_flip (n : Nat) (hn : 3 ≤ n) (X : Nat → Int) :
    (D n).reflect (dynD n X) (n - 1) = dynD n (flipD n X) := by
  unfold dynD
  rw [reflect_iw_gen (D n) n (chainDf n) rfl _ (n - 1) (by omega)]
  apply iw_congr; intro k hk
  simp only [labD, flipD, chainDf, chain]
  grind

theorem taD_step (n : Nat) (hn : 3 ≤ n) (X : Nat → Int) (i fuel : Nat) (hi : i + 1 < n)
    (hpos : X (i + 1) < X i) (hneg : ∀ k, k < i → X k ≤ X (k + 1)) :
    (D n).toAntidominant (fuel + 1) (dynD n X) = (D n).toAntidominant fuel (dynD n (swapX X i)) :=
  ta_step_gen (D n) n _ i fuel (by omega) (by simp only [labD]; grind)
    (fun k hk => by have := hneg k hk; simp only [labD]; grind) _ (reflectD_swap n hn X i hi)

theorem taD_flip (n : Nat) (hn : 3 ≤ n) (X : Nat → Int) (fuel : Nat)
    (hpos : 0 < X (n - 2) + X (n - 1)) (hneg : ∀ k, k < n - 1 → X k ≤ X (k + 1)) :
    (D n).toAntidominant (fuel + 1) (dynD n X) = (D n).toAntidominant fuel (dynD n (flipD n X)) :=
  ta_step_gen (D n) n _ (n - 1) fuel (by omega) (by simp only [labD]; grind)
    (fun k hk => by have := hneg k hk; simp only [labD]; grind) _ (reflectD_flip n hn X)

theorem taD_done (n : Nat) (X : Nat → Int) (hneg : ∀ k, k + 1 < n → X k ≤ X (k + 1))
    (hlast : X (n - 2) + X (n - 1) ≤ 0) : ∀ fuel, (D n).toAntidominant fuel (dynD n X) = dynD n X :=
  ta_done_gen (D n) n _ (fun k hk => by
    simp only [labD]; split
    · omega
    · have := hneg k (by omega); omega)

section
variable (n : Nat) (hn : 5 ≤ n)
include hn

theorem chainD_left (v : Int) (hv : 0 < v) : ∀ q fuel, q + 1 < n → q ≤ fuel →
    (D n).toAntidominant fuel (dynD n (Xl q v)) = dynD n (Xl 0 v)
  | 0, fuel, _, _ => by
      apply taD_done <;> (try intro k hk) <;> simp only [Xl] <;> grind
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taD_step n (by omega) _ q f (by omega) (by simp only [Xl]; grind)
        (by intro k hk; simp only [Xl]; grind)]
      rw [dynD_congr (Y := Xl q v) (by intro k _; simp only [swapX, Xl]; grind) (by omega)]
      exact chainD_left v hv q f (by omega) (by omega)

theorem chainD_right (v : Int) (hv : 0 < v) : ∀ d p fuel, p + 1 + d = n → d + n ≤ fuel →
    (D n).toAntidominant fuel (dynD n (Xr p v)) = dynD n (Xl 0 v)
  | 0, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [show p = n - 1 by omega, taD_flip n (by omega) _ f
        (by simp only [Xr]; grind) (by intro k hk; simp only [Xr]; grind)]
      rw [dynD_congr (Y := Xl (n - 2) v) (by intro k _; simp only [flipD, Xr, Xl]; grind) (by omega)]
      exact chainD_left n hn v hv (n - 2) f (by omega) (by omega)
  | d + 1, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taD_step n (by omega) _ p f (by omega) (by simp only [Xr]; grind)
        (by intro k hk; simp only [Xr]; grind)]
      rw [dynD_congr (Y := Xr (p + 1) v) (by intro k _; simp only [swapX, Xr]; grind) (by omega)]
      exact chainD_right v hv d (p + 1) f (by omega) (by omega)

theorem chainD_N2 : ∀ b fuel, 1 ≤ b → b + 1 < n → b ≤ fuel + 1 →
    (D n).toAntidominant fuel (dynD n (XN 0 b)) = dynD n (XN 0 1)
  | 0, _, h, _, _ => absurd h (by omega)
  | 1, fuel, _, _, _ => by
      apply taD_done <;> (try intro k hk) <;> simp only [XN] <;> grind
  | b + 2, fuel, _, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taD_step n (by omega) _ (b + 1) f (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dynD_congr (Y := XN 0 (b + 1)) (by intro k _; simp only [swapX, XN]; grind) (by omega)]
      exact chainD_N2 (b + 1) f (by omega) (by omega) (by omega)

theorem chainD_N1 : ∀ q fuel, q + 2 ≤ n → q + n ≤ fuel →
    (D n).toAntidominant fuel (dynD n (XN q (n - 1))) = dynD n (XN 0 1)
  | 0, fuel, _, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taD_step n (by omega) _ (n - 2) f (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dynD_congr (Y := XN 0 (n - 2)) (by intro k _; simp only [swapX, XN]; grind) (by omega)]
      exact chainD_N2 n hn (n - 2) f (by omega) (by omega) (by omega)
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taD_step n (by omega) _ q f (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dynD_congr (Y := XN q (n - 1)) (by intro k _; simp only [swapX, XN]; grind) (by omega)]
      exact chainD_N1 q f (by omega) (by omega)

theorem chainD_zigzag : ∀ d a fuel, a + 2 + d = n → 2 * d + 2 + 2 * n ≤ fuel →
    (D n).toAntidominant fuel (dynD n (XS a)) = dynD n (XN 0 1)
  | 0, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [taD_flip n (by omega) _ f (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [dynD_congr (Y := XN (n - 2) (n - 1))
        (by intro k _; simp only [flipD, XS, XN]; grind) (by omega)]
      exact chainD_N1 n hn (n - 2) f (by omega) (by omega)
  | d + 1, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [taD_step n (by omega) _ (a + 1) (f + 1) (by omega) (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [dynD_congr (Y := XT a) (by intro k _; simp only [swapX, XS, XT]; grind) (by omega)]
      rw [taD_step n (by omega) _ a f (by omega) (by simp only [XT]; grind)
        (by intro k hk; simp only [XT]; grind)]
      rw [dynD_congr (Y := XS (a + 1)) (by intro k _; simp only [swapX, XS, XT]; grind) (by omega)]
      exact chainD_zigzag d (a + 1) f (by omega) (by omega)

end

theorem blockD_length : ∀ L, (blockD (L + 2)).length = 2 * (L + 1)
  | 0 => rfl
  | L + 1 => by
      simp only [blockD, List.length_cons, List.length_append, List.length_map, blockD_length L,
        List.length_nil]
      omega

theorem rootsD_length : ∀ L, (rootsD (L + 1)).length = (L + 1) * L
  | 0 => rfl
  | L + 1 => by
      show ((rootsD (L + 1)).map (0 :: ·) ++ blockD (L + 2)).length = _
      rw [List.length_append, List.length_map, blockD_length L, rootsD_length L]
      grind

theorem dualD_first (n : Nat) (hn : 5 ≤ n) : (D n).dual (w1 n 0 1) = w1 n 0 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  apply dual_of_chain_gen (D (L + 1)) (L + 1) _ _ (labD (L + 1) (Xr 0 1)) (labD (L + 1) (Xl 0 1)) _ rfl
  · intro k hk; simp only [labD, Xr]; (repeat' split) <;> omega
  · have : 3 * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    exact chainD_right (L + 1) hn 1 (by omega) L 0 _ (by omega)
      (by show _ ≤ (rootsD (L + 1)).length + 1; rw [rootsD_length]; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [labD, Xl]; (repeat' split) <;> omega

theorem dualD_second (n : Nat) (hn : 5 ≤ n) : (D n).dual (w1 n 1 1) = w1 n 1 1 := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  apply dual_of_chain_gen (D (L + 1)) (L + 1) _ _ (labD (L + 1) (XS 0)) (labD (L + 1) (XN 0 1)) _ rfl
  · intro k hk; simp only [labD, XS]; (repeat' split) <;> omega
  · have : 5 * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    exact chainD_zigzag (L + 1) hn (L - 1) 0 _ (by omega)
      (by show _ ≤ (rootsD (L + 1)).length + 1; rw [rootsD_length]; omega)
  · unfold w1; apply wv_congr; intro k hk; simp only [labD, XN]; (repeat' split) <;> omega

end N2
