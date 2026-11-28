import N2Classification.Matter

/-!
# Semisimple gauge algebras: the matter model and the β-functions

A gauge algebra `𝔤 = 𝔤₀ ⊕ ⋯ ⊕ 𝔤_{k-1}` is a list of simple factors `gs : List SimpleData`.
An irreducible representation of `𝔤` is a tensor product `R₀ ⊗ ⋯ ⊗ R_{k-1}`, given by one
list of Dynkin labels per factor (`ws`); a trivial factor has the zero weight.

* A **hyper** is `⟨ws, half⟩`. It is *valid* if it has one weight of the right length per factor,
  is not trivial at every factor, and, if `half`, the representation is pseudoreal. A tensor
  product of irreducibles is pseudoreal iff every factor is self-conjugate and an odd number of
  factors is pseudoreal (the others being real).
* **β-function at the node `a`.** As a representation of `𝔤ₐ`, `R₀ ⊗ ⋯ ⊗ R_{k-1}` is
  `∏_{b≠a} dim R_b` copies of `Rₐ`. In the units of `Matter.lean`, where the β-function of a
  simple factor reads `∑ contrib = target`, the contribution at `a` is
  `(if half then 1 else 2) · indₐ(Rₐ) · ∏_{b≠a} dim_b(R_b)`.
* **Conformal**: at every node the sum of contributions equals `targetₐ = 2·indₐ(adj)`.

Everything is indexed by `List.range k` and `getD`, so that sums and products are `lsum`/`lprod`
over ranges (`fsum`, `fprod`).

Sanity checks proved here:
* `contribAt_trivial`: a hyper trivial at the node `a` contributes `0` there;
* `conformal_single`, `valid_single`: with one factor the model is `SimpleData.Conformal` and
  `SimpleData.HyperValid`.
-/

namespace N2
namespace Semisimple

/-- A hypermultiplet of a semisimple gauge theory: one weight per simple factor. -/
structure SHyper where
  ws : List (List Nat)
  half : Bool
deriving Repr, DecidableEq

/-- Default simple factor (never used for an index in range). -/
def dfltG : SimpleData := ⟨[], 1, [], [], [], []⟩

/-- The `a`-th factor. -/
def fac (gs : List SimpleData) (a : Nat) : SimpleData := gs.getD a dfltG

/-- The weight of `h` at the factor `a`. -/
def wAt (h : SHyper) (a : Nat) : List Nat := h.ws.getD a []

/-- `∏_{b<n} f b`. -/
def fprod (n : Nat) (f : Nat → Nat) : Nat := lprod ((List.range n).map f)

/-- `∑_{b<n} f b` (the same as `Quiver.fsum`). -/
def ssum (n : Nat) (f : Nat → Nat) : Nat := lsum ((List.range n).map f)

/-- The multiplicity factor: `2` for a full hyper, `1` for a half-hyper. -/
def mulH (h : SHyper) : Nat := if h.half then 1 else 2

/-- `h` is trivial at the factor `a`. -/
def TrivAt (gs : List SimpleData) (h : SHyper) (a : Nat) : Prop := wAt h a = (fac gs a).zeroW

instance (gs : List SimpleData) (h : SHyper) (a : Nat) : Decidable (TrivAt gs h a) := by
  unfold TrivAt; infer_instance

/-- `∏_{b ≠ a} dim_b(R_b)`. -/
def dimExcept (gs : List SimpleData) (h : SHyper) (a : Nat) : Nat :=
  fprod gs.length fun b => if b = a then 1 else (fac gs b).dim (wAt h b)

/-- Contribution of `h` to the β-function of the factor `a` (units of `indₐ`). -/
def contribAt (gs : List SimpleData) (a : Nat) (h : SHyper) : Nat :=
  mulH h * (fac gs a).ind (wAt h a) * dimExcept gs h a

/-- `2 · indₐ(adj)`. -/
def targetAt (gs : List SimpleData) (a : Nat) : Nat := (fac gs a).target

/-- **Conformality**: the one-loop β-function of every simple factor vanishes. -/
def Conformal (gs : List SimpleData) (c : List SHyper) : Prop :=
  ∀ a < gs.length, lsum (c.map (contribAt gs a)) = targetAt gs a

/-- Number of pseudoreal factors. -/
def numPseudo (gs : List SimpleData) (h : SHyper) : Nat :=
  ssum gs.length fun a => if (fac gs a).pseudoreal (wAt h a) then 1 else 0

/-- The tensor product is pseudoreal: all factors self-conjugate, an odd number pseudoreal. -/
def Pseudoreal (gs : List SimpleData) (h : SHyper) : Prop :=
  (∀ a < gs.length, (fac gs a).selfDual (wAt h a) = true) ∧ numPseudo gs h % 2 = 1

/-- A legitimate hypermultiplet. -/
def Valid (gs : List SimpleData) (h : SHyper) : Prop :=
  h.ws.length = gs.length ∧ (∀ a < gs.length, (wAt h a).length = (fac gs a).rank) ∧
    (∃ a < gs.length, ¬ TrivAt gs h a) ∧ (h.half = true → Pseudoreal gs h)

/-- The factors under which `h` is charged. -/
def charged (gs : List SimpleData) (h : SHyper) : List Nat :=
  (List.range gs.length).filter fun a => !decide (TrivAt gs h a)

/-! ## Basic lemmas -/

theorem fprod_succ (n : Nat) (f : Nat → Nat) : fprod (n + 1) f = fprod n f * f n := by
  unfold fprod
  induction n generalizing f with
  | zero => simp [lprod]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.range_succ, List.map_append]
    have h : ∀ l m : List Nat, lprod (l ++ m) = lprod l * lprod m := by
      intro l m; induction l with
      | nil => simp [lprod]
      | cons x xs ih => simp [lprod, ih, Nat.mul_assoc]
    rw [h, h]; simp [lprod]

theorem fprod_zero (f : Nat → Nat) : fprod 0 f = 1 := rfl

theorem fprod_congr {n : Nat} {f g : Nat → Nat} (h : ∀ b < n, f b = g b) :
    fprod n f = fprod n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fprod_succ, fprod_succ, ih (fun b hb => h b (by omega)), h n (by omega)]

theorem fprod_one {n : Nat} {f : Nat → Nat} (h : ∀ b < n, f b = 1) : fprod n f = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fprod_succ, ih (fun b hb => h b (by omega)), h n (by omega)]

theorem fprod_single {n j : Nat} {f : Nat → Nat} (hj : j < n)
    (h : ∀ b < n, b ≠ j → f b = 1) : fprod n f = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ]
    by_cases hjn : j = n
    · subst hjn
      rw [fprod_one (fun b hb => h b (by omega) (by omega))]; simp
    · rw [ih (by omega) (fun b hb hbj => h b (by omega) hbj), h n (by omega) (Ne.symm hjn)]
      simp

theorem fprod_pos {n : Nat} {f : Nat → Nat} (h : ∀ b < n, 1 ≤ f b) : 1 ≤ fprod n f := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [fprod_succ]
    exact Nat.mul_le_mul (ih (fun b hb => h b (by omega))) (h n (by omega))

theorem fprod_ge {n j : Nat} {f : Nat → Nat} (hj : j < n) (h : ∀ b < n, 1 ≤ f b) :
    f j ≤ fprod n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ]
    by_cases hjn : j = n
    · subst hjn
      have := fprod_pos (fun b (hb : b < j) => h b (by omega))
      calc f j = 1 * f j := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ this
    · have h1 := ih (by omega) (fun b hb => h b (by omega))
      have h2 := h n (by omega)
      calc f j = f j * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul h1 h2

theorem fprod_ge2 {n i j : Nat} {f : Nat → Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (h : ∀ b < n, 1 ≤ f b) : f i * f j ≤ fprod n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ]
    by_cases hin : i = n
    · subst hin
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (fprod_ge (by omega) (fun b hb => h b (by omega)))
    · by_cases hjn : j = n
      · subst hjn
        exact Nat.mul_le_mul_right _ (fprod_ge (by omega) (fun b hb => h b (by omega)))
      · have h1 := ih (by omega) (by omega) (fun b hb => h b (by omega))
        have h2 := h n (by omega)
        calc f i * f j = f i * f j * 1 := (Nat.mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul h1 h2

theorem ssum_succ (n : Nat) (f : Nat → Nat) : ssum (n + 1) f = ssum n f + f n := by
  unfold ssum
  rw [List.range_succ, List.map_append]
  have h : ∀ l m : List Nat, lsum (l ++ m) = lsum l + lsum m := by
    intro l m; induction l with
    | nil => simp [lsum]
    | cons x xs ih => simp [lsum, ih, Nat.add_assoc]
  rw [h]; simp [lsum]

theorem ssum_single {n j : Nat} {f : Nat → Nat} (hj : j < n)
    (h : ∀ b < n, b ≠ j → f b = 0) : ssum n f = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ssum_succ]
    by_cases hjn : j = n
    · subst hjn
      have : ssum j f = 0 := by
        clear ih
        have : ∀ m, m ≤ j → ssum m f = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm => rw [ssum_succ, ihm (by omega), h m (by omega) (by omega)]
        exact this j (Nat.le_refl _)
      rw [this]; simp
    · rw [ih (by omega) (fun b hb hbj => h b (by omega) hbj), h n (by omega) (Ne.symm hjn)]
      simp

theorem lsum_le_of_mem' : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ lsum l
  | _ :: xs, _, .head _ => Nat.le_add_right _ _
  | y :: xs, _, .tail _ h => Nat.le_trans (lsum_le_of_mem' h) (Nat.le_add_left _ y)

theorem dot_replicate_zero_left : ∀ (n : Nat) (c : List Nat), dot (List.replicate n 0) c = 0
  | 0, _ => by simp [dot]
  | _ + 1, [] => rfl
  | n + 1, _ :: cs => by
      simp only [List.replicate_succ, dot, Nat.zero_mul, Nat.zero_add]
      exact dot_replicate_zero_left n cs

/-- `casD 0 = 0`, hence `ind 0 = 0`. -/
theorem SimpleData.ind_zeroW (g : SimpleData) : g.ind g.zeroW = 0 := by
  simp [SimpleData.ind, SimpleData.casD, SimpleData.zeroW, dot_replicate_zero_left]

/-- **Sanity check 1.** A hyper trivial at the node `a` does not contribute there. -/
theorem contribAt_trivial (gs : List SimpleData) (a : Nat) (h : SHyper) (ht : TrivAt gs h a) :
    contribAt gs a h = 0 := by
  unfold contribAt; rw [ht, SimpleData.ind_zeroW]; simp

/-! ## One factor: the model reduces to `Matter.lean` -/

/-- The semisimple hyper with one factor. -/
def ofHyper (h : Hyper) : SHyper := ⟨[h.w], h.half⟩

theorem contrib_single (g : SimpleData) (h : Hyper) :
    contribAt [g] 0 (ofHyper h) = g.contrib h := by
  simp only [contribAt, dimExcept, fprod, List.length_singleton, List.range_one,
    List.map_cons, List.map_nil, if_pos, lprod, ofHyper, mulH, fac, wAt,
    List.getD_cons_zero, SimpleData.contrib]
  split <;> simp_all

/-- **Sanity check 2a.** With one simple factor, conformality is `SimpleData.Conformal`. -/
theorem conformal_single (g : SimpleData) (c : List Hyper) :
    Conformal [g] (c.map ofHyper) ↔ g.Conformal c := by
  unfold Conformal SimpleData.Conformal targetAt
  have hc : (c.map ofHyper).map (contribAt [g] 0) = c.map g.contrib := by
    rw [List.map_map]; apply List.map_congr_left; intro h _; exact contrib_single g h
  constructor
  · intro H; have := H 0 (by simp); rw [hc] at this; simpa [fac] using this
  · intro H a ha
    have : a = 0 := by simpa using ha
    subst this; rw [hc]; simpa [fac] using H

/-- **Sanity check 2b.** With one simple factor, validity is `SimpleData.HyperValid`. -/
theorem valid_single (g : SimpleData) (h : Hyper) :
    Valid [g] (ofHyper h) ↔ g.HyperValid h := by
  have e1 : ∀ P : Nat → Prop, (∀ a < [g].length, P a) ↔ P 0 := by
    intro P; simp only [List.length_singleton]
    exact ⟨fun H => H 0 (by omega), fun H a ha => by
      have : a = 0 := by omega
      subst this; exact H⟩
  have e2 : ∀ P : Nat → Prop, (∃ a < [g].length, P a) ↔ P 0 := by
    intro P; simp only [List.length_singleton]
    exact ⟨fun ⟨a, ha, H⟩ => by
      have : a = 0 := by omega
      subst this; exact H, fun H => ⟨0, by omega, H⟩⟩
  have hnp : numPseudo [g] (ofHyper h) = if g.pseudoreal h.w then 1 else 0 := by
    simp [numPseudo, ssum, fac, wAt, ofHyper, lsum]
  unfold Valid Pseudoreal SimpleData.HyperValid
  rw [e1, e2, e1, hnp]
  simp only [fac, wAt, ofHyper, TrivAt, List.getD_cons_zero, List.length_singleton,
    SimpleData.pseudoreal, Bool.and_eq_true]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨h1, h2, fun hh => ?_⟩
    obtain ⟨hs, hp⟩ := h3 hh
    refine ⟨hs, ?_⟩
    by_cases hx : g.height2rho h.w % 2 = 1
    · simp [hx]
    · simp [hx, hs] at hp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨trivial, h1, h2, fun hh => ?_⟩
    obtain ⟨hs, hp⟩ := h3 hh
    refine ⟨hs, ?_⟩
    simp [hs, hp]

end Semisimple
end N2
