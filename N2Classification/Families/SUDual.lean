import N2Classification.Families.SUDim

/-!
# `A n`: the duality `λ ↦ -w₀λ` on the admissible weights

On `A n` the Dynkin labels are differences `λₖ = Xₖ - Xₖ₊₁` of "orthogonal coordinates"
`X₀, …, Xₙ`, and the simple reflection `sᵢ` swaps `Xᵢ` and `Xᵢ₊₁` (`reflect_dyn`).
`toAntidominant` therefore performs a bubble sort, which we trace explicitly for the few
weights we need.
-/

namespace N2

/-- An integer vector given by a function. -/
def iw (n : Nat) (F : Nat → Int) : List Int := (List.range n).map F

/-- Dynkin labels from orthogonal coordinates. -/
def dyn (n : Nat) (X : Nat → Int) : List Int := iw n (fun k => X k - X (k + 1))

/-- Swap the coordinates `i` and `i+1`. -/
def swapX (X : Nat → Int) (i : Nat) : Nat → Int :=
  fun k => if k = i then X (i + 1) else if k = i + 1 then X i else X k

theorem iw_congr {n : Nat} {F H : Nat → Int} (h : ∀ k, k < n → F k = H k) : iw n F = iw n H := by
  unfold iw; apply List.map_congr_left; intro k hk; exact h k (List.mem_range.mp hk)

theorem dyn_congr {n : Nat} {X Y : Nat → Int} (h : ∀ k, k ≤ n → X k = Y k) : dyn n X = dyn n Y := by
  unfold dyn; apply iw_congr; intro k hk; rw [h k (by omega), h (k + 1) (by omega)]

theorem iw_getD (n : Nat) (F : Nat → Int) (k : Nat) (hk : k < n) : (iw n F).getD k 0 = F k := by
  simp [iw, hk]

theorem cartanA_getD (n k i : Nat) (hk : k < n) (hi : i < n) :
    ((cartanA n).getD k []).getD i 0 = chain k i := by
  simp [cartanA, chainCartan, hk, hi]

theorem reflect_iw (n : Nat) (F : Nat → Int) (i : Nat) (hi : i < n) :
    (A n).reflect (iw n F) i = iw n (fun k => F k - F i * chain k i) := by
  unfold SimpleData.reflect
  rw [show (iw n F).length = n by simp [iw]]
  apply iw_congr; intro k hk
  rw [iw_getD n F k hk, iw_getD n F i hi]
  simp only [A]
  rw [cartanA_getD n k i hk hi]

theorem reflect_dyn (n : Nat) (X : Nat → Int) (i : Nat) (hi : i < n) :
    (A n).reflect (dyn n X) i = dyn n (swapX X i) := by
  unfold dyn
  rw [reflect_iw n _ i hi]
  apply iw_congr; intro k hk
  simp only [swapX, chain]
  grind

theorem firstPos_some (F : Nat → Int) : ∀ (n k0 i : Nat), i < n → 0 < F i →
    (∀ k, k < i → F k ≤ 0) → SimpleData.firstPos ((List.range n).map F) k0 = some (k0 + i)
  | 0, _, _, h, _, _ => absurd h (by omega)
  | n + 1, k0, i, hi, hpos, hneg => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [SimpleData.firstPos]
      cases i with
      | zero => simp [hpos]
      | succ i =>
          have h0 : ¬ F 0 > 0 := by have := hneg 0 (by omega); omega
          simp only [h0, if_false]
          have := firstPos_some (F ∘ Nat.succ) n (k0 + 1) i (by omega) hpos
            (fun k hk => hneg (k + 1) (by omega))
          rw [this]; congr 1; omega

theorem firstPos_none (F : Nat → Int) : ∀ (n k0 : Nat), (∀ k, k < n → F k ≤ 0) →
    SimpleData.firstPos ((List.range n).map F) k0 = none
  | 0, _, _ => rfl
  | n + 1, k0, hneg => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [SimpleData.firstPos]
      have h0 : ¬ F 0 > 0 := by have := hneg 0 (by omega); omega
      simp only [h0, if_false]
      exact firstPos_none (F ∘ Nat.succ) n (k0 + 1) (fun k hk => hneg (k + 1) (by omega))

theorem ta_step (n : Nat) (X : Nat → Int) (i fuel : Nat) (hi : i < n)
    (hpos : X (i + 1) < X i) (hneg : ∀ k, k < i → X k ≤ X (k + 1)) :
    (A n).toAntidominant (fuel + 1) (dyn n X) = (A n).toAntidominant fuel (dyn n (swapX X i)) := by
  have h := firstPos_some (fun k => X k - X (k + 1)) n 0 i hi (by (try dsimp only); omega)
    (fun k hk => by have := hneg k hk; (try dsimp only); omega)
  simp only [Nat.zero_add] at h
  have hr := reflect_dyn n X i hi
  unfold dyn iw at hr
  simp only [SimpleData.toAntidominant, dyn, iw, h, hr]

theorem ta_done (n : Nat) (X : Nat → Int) (hneg : ∀ k, k < n → X k ≤ X (k + 1)) :
    ∀ fuel, (A n).toAntidominant fuel (dyn n X) = dyn n X := by
  have h := firstPos_none (fun k => X k - X (k + 1)) n 0
    (fun k hk => by have := hneg k hk; (try dsimp only); omega)
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [SimpleData.toAntidominant, dyn, iw, h]

/-! ## The chains -/

/-- A positive coordinate `v` at `p`. -/
def Xr (p : Nat) (v : Int) : Nat → Int := fun k => if k = p then v else 0

theorem chain_right (n : Nat) (v : Int) (hv : 0 < v) : ∀ d p fuel, p + d = n → d ≤ fuel →
    (A n).toAntidominant fuel (dyn n (Xr p v)) = dyn n (Xr n v)
  | 0, p, fuel, h, _ => by
      subst h
      apply ta_done; intro k hk; simp only [Xr]; grind
  | d + 1, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [ta_step n _ p f (by omega) (by simp only [Xr]; grind) (by intro k hk; simp only [Xr]; grind)]
      rw [dyn_congr (Y := Xr (p + 1) v) (by intro k _; simp only [swapX, Xr]; grind)]
      exact chain_right n v hv d (p + 1) f (by omega) (by omega)

/-- A negative coordinate `-v` at `q`. -/
def Xl (q : Nat) (v : Int) : Nat → Int := fun k => if k = q then -v else 0

theorem chain_left (n : Nat) (v : Int) (hv : 0 < v) : ∀ q fuel, q ≤ n → q ≤ fuel →
    (A n).toAntidominant fuel (dyn n (Xl q v)) = dyn n (Xl 0 v)
  | 0, fuel, _, _ => by
      apply ta_done; intro k hk; simp only [Xl]; grind
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [ta_step n _ q f (by omega) (by simp only [Xl]; grind) (by intro k hk; simp only [Xl]; grind)]
      rw [dyn_congr (Y := Xl q v) (by intro k _; simp only [swapX, Xl]; grind)]
      exact chain_left n v hv q f (by omega) (by omega)

/-- `Λ²`: coordinates `1` at `a, a+1` (`S`) or at `a, a+2` (`T`). -/
def XS (a : Nat) : Nat → Int := fun k => if k = a ∨ k = a + 1 then 1 else 0
def XT (a : Nat) : Nat → Int := fun k => if k = a ∨ k = a + 2 then 1 else 0

theorem chain_zigzag (n : Nat) : ∀ d a fuel, a + 1 + d = n → 2 * d ≤ fuel →
    (A n).toAntidominant fuel (dyn n (XS a)) = dyn n (XS (n - 1))
  | 0, a, fuel, h, _ => by
      rw [show n - 1 = a by omega]
      apply ta_done; intro k hk; simp only [XS]; grind
  | d + 1, a, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      rw [ta_step n _ (a + 1) (f + 1) (by omega) (by simp only [XS]; grind)
        (by intro k hk; simp only [XS]; grind)]
      rw [dyn_congr (Y := XT a) (by intro k _; simp only [swapX, XS, XT]; grind)]
      rw [ta_step n _ a f (by omega) (by simp only [XT]; grind)
        (by intro k hk; simp only [XT]; grind)]
      rw [dyn_congr (Y := XS (a + 1)) (by intro k _; simp only [swapX, XS, XT]; grind)]
      exact chain_zigzag n d (a + 1) f (by omega) (by omega)

/-- `Λ²̄`: coordinates `-1` at `a, b`. -/
def XN (a b : Nat) : Nat → Int := fun k => if k = a ∨ k = b then -1 else 0

theorem chain_N1 (n : Nat) : ∀ a fuel, a < n → a ≤ fuel →
    (A n).toAntidominant (fuel + n) (dyn n (XN a n)) =
      (A n).toAntidominant (fuel - a + n) (dyn n (XN 0 n))
  | 0, fuel, _, _ => by simp
  | a + 1, fuel, h, hf => by
      rw [show fuel + n = (fuel + n - 1) + 1 by omega]
      rw [ta_step n _ a _ (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dyn_congr (Y := XN a n) (by intro k _; simp only [swapX, XN]; grind)]
      rw [show fuel + n - 1 = (fuel - 1) + n by omega]
      rw [chain_N1 n a (fuel - 1) (by omega) (by omega)]
      congr 2; omega

theorem chain_N2 (n : Nat) : ∀ b fuel, 1 ≤ b → b ≤ n → b ≤ fuel + 1 →
    (A n).toAntidominant fuel (dyn n (XN 0 b)) = dyn n (XN 0 1)
  | 0, _, h, _, _ => absurd h (by omega)
  | 1, fuel, _, _, _ => by
      apply ta_done; intro k hk; simp only [XN]; grind
  | b + 2, fuel, _, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [ta_step n _ (b + 1) f (by omega) (by simp only [XN]; grind)
        (by intro k hk; simp only [XN]; grind)]
      rw [dyn_congr (Y := XN 0 (b + 1)) (by intro k _; simp only [swapX, XN]; grind)]
      exact chain_N2 n (b + 1) f (by omega) (by omega) (by omega)

/-- adjoint: `+1` at `p`, `-1` at `q`. -/
def XA (p q : Nat) : Nat → Int := fun k => if k = p then 1 else if k = q then -1 else 0

theorem chain_A2 (n : Nat) : ∀ q fuel, q < n → q ≤ fuel →
    (A n).toAntidominant fuel (dyn n (XA n q)) = dyn n (XA n 0)
  | 0, fuel, _, _ => by
      apply ta_done; intro k hk; simp only [XA]; grind
  | q + 1, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [ta_step n _ q f (by omega) (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dyn_congr (Y := XA n q) (by intro k _; simp only [swapX, XA]; grind)]
      exact chain_A2 n q f (by omega) (by omega)

theorem chain_A1 (n : Nat) (hn : 1 ≤ n) : ∀ d p fuel, p + 1 + d = n → d + n ≤ fuel →
    (A n).toAntidominant fuel (dyn n (XA p n)) = dyn n (XA n 0)
  | 0, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [ta_step n _ p f (by omega) (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dyn_congr (Y := XA n p) (by intro k _; simp only [swapX, XA]; grind)]
      exact chain_A2 n p f (by omega) (by omega)
  | d + 1, p, fuel, h, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [ta_step n _ p f (by omega) (by simp only [XA]; grind)
        (by intro k hk; simp only [XA]; grind)]
      rw [dyn_congr (Y := XA (p + 1) n) (by intro k _; simp only [swapX, XA]; grind)]
      exact chain_A1 n hn d (p + 1) f (by omega) (by omega)

end N2
