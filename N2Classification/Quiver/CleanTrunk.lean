import N2Classification.Quiver.CleanMain
import N2Classification.Quiver.SOUSpTrunk

/-!
# Clean quivers with a plateau (census piece P5, untyped part)

Model: the clean quivers of `Quiver/Clean.lean` (labels `Y ≥ 1`, label `1` only at leaves,
`(A Y)ᵢ ≤ 2 Yᵢ + clᵢ + dfᵢ`), bundled as `CQ`. A *plateau* is a vertex `x₁` with two distinct
neighbours `x₀, x₂` of its own label `c`.

* `CQ.trunk_vertex`: a vertex with two distinct neighbours of its own label has exactly these
  two neighbours, simple edges, degree `2`, label `≥ 2`, no allowance (`cl = df = 0`) and
  **exact** clean balance `(A Y)ₓ = 2 Yₓ`.
* `CQ.desc_next`: below a strictly larger neighbour labels drop strictly (the defect `df` only
  occurs next to a label-`1` leaf).
* `CQ.plateau_classification`: on the component of a plateau of label `c`, every label is
  `≤ c` and every vertex is a trunk vertex (`TrunkV`), a descending vertex (`DescV`: one
  strictly larger neighbour, all others strictly smaller) or an end vertex (`EndV`: label `c`,
  exactly one neighbour of label `c`, all others `< c`).
* Label sums at branchings: `CQ.desc_two`, `CQ.end_two`, `CQ.end_three`; leaf and two-neighbour
  balances `CQ.leafB`, `CQ.twoB`.
* `CQ.desc_forky`: **descending vertices are `Forky`** (below a strictly larger neighbour: at
  most one further neighbour, or two leaves).
* `CQ.end_nonforky`: a non-`Forky` end vertex has one of the shapes `EndE2` (`c = 6`, three
  leaves of label `2`), `EndE1` (a leaf and a tail `x₂ – g` (`– h`), `4 ≤ c ≤ 10`) or `EndDD`
  (double defect, `c = 4`).
* `CQ.iso_of_forks`: in a connected clean quiver all of whose vertices are `Forky` (at most
  three neighbours, two leaves among any three), no `D̃`/`Ẽ` embeds non-isomorphically.
* **`clean_plateau_nondynkin`**: a connected clean quiver with a plateau of label `c` into which
  some `D̃`/`Ẽ` embeds non-isomorphically has all labels `≤ c`, every vertex of the three types
  above, and a non-`Forky` vertex.
* **`clean_plateau_ends`**: moreover `4 ≤ c ≤ 10`, and some end vertex has shape (E2), (E1) or
  the double defect.

The clean labels do not know the kinds of the nodes: they allow (E1)-shapes up to `c = 10`
(e.g. `10[4, 6[2]]`) and the double defect at `c = 4`. That only `c = 6` and the census ends
occur needs the typed per-edge costs (`docs/CENSUS.md`, C7).
-/

namespace N2.Quiver
namespace CleanTrunk

open Shifted SOUSp SOUSpBound Clean SOUSpTrunk

variable {n : Nat} {A : Nat → Nat → Nat} {Y : Nat → Nat}

/-- The clean quiver hypotheses (`Quiver/Clean.lean`). -/
structure CQ (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) : Prop where
  symm : ∀ i j, A i j = A j i
  supp : Supported n A
  lo : ∀ i < n, 1 ≤ Y i
  lo1 : ∀ i < n, Y i = 1 → deg n A i ≤ 1
  bal : ∀ i < n, fsum n (fun j => A i j * Y j) ≤ 2 * Y i + cl n A Y i + df n A Y i

/-! ## Sums over a pair -/

theorem fsum_pair (g : Nat → Nat) {u₁ u₂ : Nat} (h₁ : u₁ < n) (h₂ : u₂ < n) (hne : u₁ ≠ u₂)
    (hz : ∀ j < n, j ≠ u₁ → j ≠ u₂ → g j = 0) : fsum n g = g u₁ + g u₂ := by
  have hnd : [u₁, u₂].Nodup := by simp [hne]
  have hlt : ∀ v ∈ [u₁, u₂], v < n := by
    intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
  have hs := lsum_add_fsum_compl n [u₁, u₂] hnd hlt g
  have h0 : fsum n (fun j => if j ∈ [u₁, u₂] then 0 else g j) = 0 := by
    apply fsum_zero_of_lt; intro j hj
    by_cases hm : j ∈ [u₁, u₂]
    · rw [if_pos hm]
    · rw [if_neg hm]; simp at hm; exact hz j hj hm.1 hm.2
  rw [h0] at hs
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum] at hs
  omega

theorem le_mul_pos {a b : Nat} (h : 0 < a) : b ≤ a * b := Nat.le_mul_of_pos_left _ h

/-- With two distinct neighbours, `df = 1` forces degree `2` with a neighbour of label `1`
among them. -/
theorem df_two {x u₁ u₂ : Nat} (hu₁ : u₁ < n) (hu₂ : u₂ < n) (hne : u₁ ≠ u₂)
    (h1 : 0 < A x u₁) (h2 : 0 < A x u₂) (hdf : df n A Y x = 1) :
    deg n A x = 2 ∧ Y x = 2 ∧ A x u₁ = 1 ∧ A x u₂ = 1 ∧ (Y u₁ = 1 ∨ Y u₂ = 1) := by
  unfold df at hdf
  split at hdf
  · rename_i h
    obtain ⟨hd2, hy2, j, hj, hA, hYj⟩ := h
    have hd := fsum_two n (fun j => A x j) hu₁ hu₂ hne
    unfold deg at hd2; try simp only at hd
    refine ⟨hd2, hy2, by omega, by omega, ?_⟩
    by_cases e1 : j = u₁
    · subst e1; exact Or.inl hYj
    by_cases e2 : j = u₂
    · subst e2; exact Or.inr hYj
    have h3 := fsum_three n (fun j => A x j) hu₁ hu₂ hj hne (Ne.symm e1) (Ne.symm e2)
    (try simp only at h3); omega
  · omega

/-! ## Trunk vertices -/

/-- **Trunk vertices.** A vertex `x` with two distinct neighbours `u₁, u₂` of its own label
has no other neighbour, simple edges to them, degree `2`, label `≥ 2`, `cl = df = 0`, and
exact clean balance. -/
theorem CQ.trunk_vertex (hq : CQ n A Y) {x u₁ u₂ : Nat} (hx : x < n) (hu₁ : u₁ < n)
    (hu₂ : u₂ < n) (hne : u₁ ≠ u₂) (h1 : 0 < A x u₁) (h2 : 0 < A x u₂)
    (e1 : Y u₁ = Y x) (e2 : Y u₂ = Y x) :
    NbIn n A x [u₁, u₂] ∧ A x u₁ = 1 ∧ A x u₂ = 1 ∧ deg n A x = 2 ∧ 2 ≤ Y x ∧
      cl n A Y x = 0 ∧ df n A Y x = 0 ∧ fsum n (fun j => A x j * Y j) = 2 * Y x := by
  have hd := fsum_two n (fun j => A x j) hu₁ hu₂ hne
  have hl := fsum_two n (fun j => A x j * Y j) hu₁ hu₂ hne
  try simp only at hd hl
  have hdeg : 2 ≤ deg n A x := by unfold deg; omega
  have hcl := cl_two (Y := Y) hdeg
  have hy1 := hq.lo x hx
  have hY2 : 2 ≤ Y x := by
    by_cases e : Y x = 1
    · have := hq.lo1 x hx e; omega
    · omega
  have hdf : df n A Y x = 0 := by
    have := df_le n A Y x
    by_cases e : df n A Y x = 1
    · obtain ⟨-, -, -, -, h⟩ := df_two hu₁ hu₂ hne h1 h2 e; omega
    · omega
  have hb := hq.bal x hx
  rw [hcl, hdf] at hb
  have f1 := le_mul_pos (b := Y u₁) h1
  have f2 := le_mul_pos (b := Y u₂) h2
  have a1 : A x u₁ = 1 := by
    apply Classical.byContradiction; intro h
    have : 2 * Y u₁ ≤ A x u₁ * Y u₁ := Nat.mul_le_mul_right _ (by omega)
    omega
  have a2 : A x u₂ = 1 := by
    apply Classical.byContradiction; intro h
    have : 2 * Y u₂ ≤ A x u₂ * Y u₂ := Nat.mul_le_mul_right _ (by omega)
    omega
  have hN : NbIn n A x [u₁, u₂] := by
    intro j hj hA
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    have h3 := fsum_three n (fun j => A x j * Y j) hu₁ hu₂ hj hne (Ne.symm hm.1)
      (Ne.symm hm.2)
    have := le_mul_pos (b := Y j) hA
    have := hq.lo j hj
    (try simp only at h3); omega
  have hz : ∀ j < n, j ≠ u₁ → j ≠ u₂ → A x j = 0 := by
    intro j hj n1 n2
    apply Classical.byContradiction; intro h
    have := hN j hj (by omega)
    simp at this; omega
  have hdeg2 : deg n A x = 2 := by
    unfold deg; rw [fsum_pair (fun j => A x j) hu₁ hu₂ hne hz]; omega
  have hex : fsum n (fun j => A x j * Y j) = 2 * Y x := by
    rw [fsum_pair (fun j => A x j * Y j) hu₁ hu₂ hne (fun j hj n1 n2 => by
      (try simp only); rw [hz j hj n1 n2, Nat.zero_mul])]
    rw [a1, a2]; omega
  exact ⟨hN, a1, a2, hdeg2, hY2, hcl, hdf, hex⟩

/-! ## Descending vertices -/

/-- Below a strictly larger neighbour the labels drop strictly. -/
theorem CQ.desc_next (hq : CQ n A Y) {z p x : Nat} (hz : z < n) (hp : p < n) (hx : x < n)
    (hAp : 0 < A z p) (hlt : Y z < Y p) (hxp : x ≠ p) (hA : 0 < A z x) : Y x < Y z := by
  have hd := fsum_two n (fun j => A z j) hp hx (Ne.symm hxp)
  have hl := fsum_two n (fun j => A z j * Y j) hp hx (Ne.symm hxp)
  try simp only at hd hl
  have hdeg : 2 ≤ deg n A z := by unfold deg; omega
  have hb := hq.bal z hz
  rw [cl_two hdeg] at hb
  have f1 := le_mul_pos (b := Y p) hAp
  have f2 := le_mul_pos (b := Y x) hA
  by_cases e : df n A Y z = 1
  · obtain ⟨-, hy2, -, -, h⟩ := df_two hp hx (Ne.symm hxp) hAp hA e
    have := hq.lo z hz
    rcases h with h | h <;> omega
  · have := df_le n A Y z; omega

/-- Two further neighbours of a descending vertex: `Y x₁ + Y x₂ + Y p ≤ 2 Y w`. -/
theorem CQ.desc_two (hq : CQ n A Y) {w p x₁ x₂ : Nat} (hw : w < n) (hp : p < n)
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (h12 : x₁ ≠ x₂) (h1p : x₁ ≠ p) (h2p : x₂ ≠ p)
    (hAp : 0 < A w p) (hA1 : 0 < A w x₁) (hA2 : 0 < A w x₂) :
    Y p + Y x₁ + Y x₂ ≤ 2 * Y w := by
  have hd := fsum_three n (fun j => A w j) hp hx₁ hx₂ (Ne.symm h1p) (Ne.symm h2p) h12
  have hl := fsum_three n (fun j => A w j * Y j) hp hx₁ hx₂ (Ne.symm h1p) (Ne.symm h2p) h12
  try simp only at hd hl
  have hdeg : 2 ≤ deg n A w := by unfold deg; omega
  have hb := hq.bal w hw
  rw [cl_two hdeg] at hb
  have hdf : df n A Y w = 0 := by
    have := df_le n A Y w
    by_cases e : df n A Y w = 1
    · obtain ⟨hd2, -⟩ := df_two hp hx₁ (Ne.symm h1p) hAp hA1 e
      unfold deg at hd2; omega
    · omega
  rw [hdf] at hb
  have := le_mul_pos (b := Y p) hAp
  have := le_mul_pos (b := Y x₁) hA1
  have := le_mul_pos (b := Y x₂) hA2
  omega

/-- Three distinct neighbours `a, b, e` of `w`: `Y a + Y b + Y e ≤ 2 Y w`. -/
theorem CQ.three (hq : CQ n A Y) {w a b e : Nat} (hw : w < n) (ha : a < n) (hb : b < n)
    (he : e < n) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (h1 : 0 < A w a) (h2 : 0 < A w b)
    (h3 : 0 < A w e) : Y a + Y b + Y e ≤ 2 * Y w :=
  hq.desc_two hw ha hb he hbe (Ne.symm hab) (Ne.symm hae) h1 h2 h3

/-- Four distinct neighbours of `w`: their labels sum to at most `2 Y w`. -/
theorem CQ.four (hq : CQ n A Y) {w a b e f : Nat} (hw : w < n) (ha : a < n) (hb : b < n)
    (he : e < n) (hf : f < n) (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e)
    (hbf : b ≠ f) (hef : e ≠ f) (h1 : 0 < A w a) (h2 : 0 < A w b) (h3 : 0 < A w e)
    (h4 : 0 < A w f) : Y a + Y b + Y e + Y f ≤ 2 * Y w := by
  have hnd : [a, b, e, f].Nodup := by simp [hab, hae, haf, hbe, hbf, hef]
  have hlt : ∀ v ∈ [a, b, e, f], v < n := by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hl := lsum_le_fsum [a, b, e, f] hnd hlt (fun j => A w j * Y j)
  have hd := fsum_three n (fun j => A w j) ha hb he hab hae hbe
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum] at hl hd
  have hdeg : 3 ≤ deg n A w := by unfold deg; omega
  have hbl := hq.bal w hw
  rw [cl_two (by omega)] at hbl
  have hdf : df n A Y w = 0 := by
    unfold df; rw [if_neg (by omega)]
  rw [hdf] at hbl
  have := le_mul_pos (b := Y a) h1
  have := le_mul_pos (b := Y b) h2
  have := le_mul_pos (b := Y e) h3
  have := le_mul_pos (b := Y f) h4
  omega

/-! ## The three vertex types -/

/-- Trunk vertex of label `c`. -/
def TrunkV (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (c x : Nat) : Prop :=
  Y x = c ∧ ∃ u₁ u₂, u₁ < n ∧ u₂ < n ∧ u₁ ≠ u₂ ∧ 0 < A x u₁ ∧ 0 < A x u₂ ∧
    Y u₁ = c ∧ Y u₂ = c ∧ NbIn n A x [u₁, u₂] ∧ A x u₁ = 1 ∧ A x u₂ = 1 ∧
    deg n A x = 2 ∧ fsum n (fun j => A x j * Y j) = 2 * Y x

/-- Descending vertex: one strictly larger neighbour `p`, all others strictly smaller. -/
def DescV (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (x : Nat) : Prop :=
  ∃ p, p < n ∧ 0 < A x p ∧ Y x < Y p ∧ ∀ j < n, 0 < A x j → j ≠ p → Y j < Y x

/-- End vertex of label `c`: exactly one neighbour `u` of label `c`, all others `< c`. -/
def EndV (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (c x : Nat) : Prop :=
  Y x = c ∧ ∃ u, u < n ∧ 0 < A x u ∧ Y u = c ∧ ∀ j < n, 0 < A x j → j ≠ u → Y j < c

def VTypeC (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (c x : Nat) : Prop :=
  TrunkV n A Y c x ∨ DescV n A Y x ∨ EndV n A Y c x

/-- An end vertex with two further neighbours: their labels sum to at most `c`. -/
theorem CQ.end_two (hq : CQ n A Y) {c v u x₁ x₂ : Nat} (hv : v < n) (hu : u < n)
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (h12 : x₁ ≠ x₂) (h1u : x₁ ≠ u) (h2u : x₂ ≠ u)
    (hAu : 0 < A v u) (hA1 : 0 < A v x₁) (hA2 : 0 < A v x₂) (hvc : Y v = c) (huc : Y u = c) :
    Y x₁ + Y x₂ ≤ c := by
  have := hq.desc_two hv hu hx₁ hx₂ h12 h1u h2u hAu hA1 hA2; omega

/-- An end vertex with three further neighbours: their labels sum to at most `c`. -/
theorem CQ.end_three (hq : CQ n A Y) {c v u x₁ x₂ x₃ : Nat} (hv : v < n) (hu : u < n)
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (hx₃ : x₃ < n) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h23 : x₂ ≠ x₃) (h1u : x₁ ≠ u) (h2u : x₂ ≠ u) (h3u : x₃ ≠ u)
    (hAu : 0 < A v u) (hA1 : 0 < A v x₁) (hA2 : 0 < A v x₂) (hA3 : 0 < A v x₃)
    (hvc : Y v = c) (huc : Y u = c) : Y x₁ + Y x₂ + Y x₃ ≤ c := by
  have := hq.four hv hu hx₁ hx₂ hx₃ (Ne.symm h1u) (Ne.symm h2u) (Ne.symm h3u) h12 h13 h23
    hAu hA1 hA2 hA3
  omega

/-! ## Leaves, two neighbours, five neighbours -/

/-- A vertex with two distinct neighbours has label `≥ 2`. -/
theorem CQ.two_le (hq : CQ n A Y) {x w g : Nat} (hx : x < n) (hw : w < n) (hg : g < n)
    (hwg : w ≠ g) (h1 : 0 < A x w) (h2 : 0 < A x g) : 2 ≤ Y x := by
  have hd := fsum_two n (fun j => A x j) hw hg hwg
  have := hq.lo x hx
  by_cases e : Y x = 1
  · have := hq.lo1 x hx e; unfold deg at this; (try simp only at hd); omega
  · omega

/-- The balance at a leaf `x` hanging at `w`. -/
theorem CQ.leafB (hq : CQ n A Y) {x w : Nat} (hx : x < n) (hw : w < n) (hL : Leaf n A x w)
    (hA : 0 < A x w) : Y w ≤ 2 * Y x + 2 ∧ (Y x = 1 → Y w ≤ 2) := by
  have hs := single_le_fsum n (fun j => A x j * Y j) hw
  have f := le_mul_pos (b := Y w) hA
  have hb := hq.bal x hx
  try simp only at hs
  have hcl := cl_le n A Y x
  have hdf := df_le n A Y x
  have hdf1 : df n A Y x = 1 → Y w = 1 ∧ cl n A Y x = 0 := by
    intro e
    unfold df at e
    split at e
    · rename_i h
      obtain ⟨hd2, -, j, hj, hAj, hYj⟩ := h
      have := hL j hj hAj; subst this
      refine ⟨hYj, ?_⟩
      unfold cl; rw [if_neg (by omega)]
    · omega
  refine ⟨?_, fun e => ?_⟩
  · by_cases e : df n A Y x = 1
    · have := hdf1 e; omega
    · omega
  · have c0 : cl n A Y x = 0 := by unfold cl; rw [if_neg (by omega)]
    have d0 : df n A Y x = 0 := by unfold df; rw [if_neg (by omega)]
    omega

/-- The balance at a vertex `x` with two distinct neighbours `w, g`. -/
theorem CQ.twoB (hq : CQ n A Y) {x w g : Nat} (hx : x < n) (hw : w < n) (hg : g < n)
    (hwg : w ≠ g) (h1 : 0 < A x w) (h2 : 0 < A x g) :
    Y w + Y g ≤ 2 * Y x + 1 ∧ (Y w + Y g ≤ 2 * Y x ∨ (Y x = 2 ∧ (Y w = 1 ∨ Y g = 1))) := by
  have hd := fsum_two n (fun j => A x j) hw hg hwg
  have hl := fsum_two n (fun j => A x j * Y j) hw hg hwg
  try simp only at hd hl
  have hb := hq.bal x hx
  rw [cl_two (by unfold deg; omega)] at hb
  have := le_mul_pos (b := Y w) h1
  have := le_mul_pos (b := Y g) h2
  have hdf := df_le n A Y x
  by_cases e : df n A Y x = 1
  · obtain ⟨-, hy2, -, -, h⟩ := df_two hw hg hwg h1 h2 e
    exact ⟨by omega, Or.inr ⟨hy2, h⟩⟩
  · exact ⟨by omega, Or.inl (by omega)⟩

/-- Five distinct neighbours of `w`: their labels sum to at most `2 Y w`. -/
theorem CQ.five (hq : CQ n A Y) {w a b e f k : Nat} (hw : w < n) (ha : a < n) (hb : b < n)
    (he : e < n) (hf : f < n) (hk : k < n) (hnd : [a, b, e, f, k].Nodup)
    (h1 : 0 < A w a) (h2 : 0 < A w b) (h3 : 0 < A w e) (h4 : 0 < A w f) (h5 : 0 < A w k) :
    Y a + Y b + Y e + Y f + Y k ≤ 2 * Y w := by
  have hlt : ∀ v ∈ [a, b, e, f, k], v < n := by
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hl := lsum_le_fsum [a, b, e, f, k] hnd hlt (fun j => A w j * Y j)
  have hd := lsum_le_fsum [a, b, e, f, k] hnd hlt (fun j => A w j)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum] at hl hd
  have hdeg : 3 ≤ deg n A w := by unfold deg; omega
  have hbl := hq.bal w hw
  rw [cl_two (by omega)] at hbl
  have hdf : df n A Y w = 0 := by
    unfold df; rw [if_neg (by omega)]
  rw [hdf] at hbl
  have := le_mul_pos (b := Y a) h1
  have := le_mul_pos (b := Y b) h2
  have := le_mul_pos (b := Y e) h3
  have := le_mul_pos (b := Y f) h4
  have := le_mul_pos (b := Y k) h5
  omega

/-! ## Descending vertices are `Forky` -/

/-- Below a strictly larger neighbour `p`, a neighbour `x` of `w` with a sibling `x'` (both
`≠ p`) is a leaf. -/
theorem CQ.child_leaf (hq : CQ n A Y) {w p x x' : Nat} (hw : w < n) (hp : p < n)
    (hx : x < n) (hx' : x' < n) (hAp : 0 < A w p) (hlt : Y w < Y p) (hxx : x ≠ x')
    (hxp : x ≠ p) (hx'p : x' ≠ p) (hA : 0 < A w x) (hA' : 0 < A w x') : Leaf n A x w := by
  intro g hg hAg
  apply Classical.byContradiction; intro hgw
  have b3 := hq.desc_two hw hp hx hx' hxx hxp hx'p hAp hA hA'
  have hAx : 0 < A x w := by rw [hq.symm]; exact hA
  obtain ⟨t1, t2⟩ := hq.twoB hx hw hg (Ne.symm hgw) hAx hAg
  have yg := hq.lo g hg
  have yx := hq.desc_next hw hp hx hAp hlt hxp hA
  have yx' := hq.desc_next hw hp hx' hAp hlt hx'p hA'
  have hAx' : 0 < A x' w := by rw [hq.symm]; exact hA'
  by_cases hL : Leaf n A x' w
  · obtain ⟨l1, l2⟩ := hq.leafB hx' hw hL hAx'
    have := hq.lo x' hx'
    by_cases e : Y x' = 1
    · have := l2 e; omega
    · omega
  · obtain ⟨g', hg', hAg', hg'w⟩ := exists_of_not_leaf hL
    obtain ⟨s1, s2⟩ := hq.twoB hx' hw hg' (Ne.symm hg'w) hAx' hAg'
    have := hq.lo g' hg'
    omega

/-- No three neighbours below a strictly larger neighbour. -/
theorem CQ.no_three_children (hq : CQ n A Y) {w p a b e : Nat} (hw : w < n) (hp : p < n)
    (ha : a < n) (hb : b < n) (he : e < n) (hAp : 0 < A w p) (hlt : Y w < Y p)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (hap : a ≠ p) (hbp : b ≠ p) (hep : e ≠ p)
    (h1 : 0 < A w a) (h2 : 0 < A w b) (h3 : 0 < A w e) : False := by
  have b4 := hq.four hw hp ha hb he (Ne.symm hap) (Ne.symm hbp) (Ne.symm hep) hab hae hbe
    hAp h1 h2 h3
  have la := hq.leafB ha hw (hq.child_leaf hw hp ha hb hAp hlt hab hap hbp h1 h2)
    (by rw [hq.symm]; exact h1)
  have lb := hq.leafB hb hw (hq.child_leaf hw hp hb ha hAp hlt (Ne.symm hab) hbp hap h2 h1)
    (by rw [hq.symm]; exact h2)
  have le := hq.leafB he hw (hq.child_leaf hw hp he ha hAp hlt (Ne.symm hae) hep hap h3 h1)
    (by rw [hq.symm]; exact h3)
  have := hq.lo a ha; have := hq.lo b hb; have := hq.lo e he
  obtain ⟨la1, la2⟩ := la; obtain ⟨lb1, lb2⟩ := lb; obtain ⟨le1, le2⟩ := le
  by_cases ea : Y a = 1
  · have := la2 ea; omega
  by_cases eb : Y b = 1
  · have := lb2 eb; omega
  by_cases ee : Y e = 1
  · have := le2 ee; omega
  omega

/-- **Descending vertices are `Forky`**: below a strictly larger neighbour there is at most
one further neighbour, or exactly two, both leaves. -/
theorem CQ.desc_forky (hq : CQ n A Y) {w p : Nat} (hw : w < n) (hp : p < n)
    (hAp : 0 < A w p) (hlt : Y w < Y p) : Forky n A w := by
  have cl' := fun {x x'} (hx : x < n) (hx' : x' < n) (hxx : x ≠ x') (hxp : x ≠ p)
      (hx'p : x' ≠ p) (hA : 0 < A w x) (hA' : 0 < A w x') =>
    hq.child_leaf hw hp hx hx' hAp hlt hxx hxp hx'p hA hA'
  refine ⟨fun a b c e ha hb hc he hab hac hae hbc hbe hce h1 h2 h3 h4 => ?_,
    fun a b c ha hb hc hab hac hbc h1 h2 h3 => ?_⟩
  · by_cases ap : a = p
    · subst ap
      exact hq.no_three_children hw hp hb hc he hAp hlt hbc hbe hce (Ne.symm hab) (Ne.symm hac)
        (Ne.symm hae) h2 h3 h4
    by_cases bp : b = p
    · subst bp
      exact hq.no_three_children hw hp ha hc he hAp hlt hac hae hce ap (Ne.symm hbc)
        (Ne.symm hbe) h1 h3 h4
    by_cases cp : c = p
    · subst cp
      exact hq.no_three_children hw hp ha hb he hAp hlt hab hae hbe ap bp (Ne.symm hce) h1 h2 h4
    exact hq.no_three_children hw hp ha hb hc hAp hlt hab hac hbc ap bp cp h1 h2 h3
  · by_cases ap : a = p
    · subst ap
      exact Or.inr (Or.inr ⟨cl' hb hc hbc (Ne.symm hab) (Ne.symm hac) h2 h3,
        cl' hc hb (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab) h3 h2⟩)
    by_cases bp : b = p
    · subst bp
      exact Or.inr (Or.inl ⟨cl' ha hc hac ap (Ne.symm hbc) h1 h3,
        cl' hc ha (Ne.symm hac) (Ne.symm hbc) ap h3 h1⟩)
    · exact Or.inl ⟨cl' ha hb hab ap bp h1 h2, cl' hb ha (Ne.symm hab) bp ap h2 h1⟩

/-! ## Non-`Forky` end vertices -/

/-- End shape (E2) in the clean model: `c = 6` and exactly three further neighbours, leaves of
label `2`. -/
def EndE2 (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (v u : Nat) : Prop :=
  Y v = 6 ∧ ∃ x₁ x₂ x₃, x₁ < n ∧ x₂ < n ∧ x₃ < n ∧ [u, x₁, x₂, x₃].Nodup ∧
    0 < A v x₁ ∧ 0 < A v x₂ ∧ 0 < A v x₃ ∧ NbIn n A v [u, x₁, x₂, x₃] ∧
    Leaf n A x₁ v ∧ Leaf n A x₂ v ∧ Leaf n A x₃ v ∧ Y x₁ = 2 ∧ Y x₂ = 2 ∧ Y x₃ = 2

/-- Double-defect end in the clean model: `c = 4`, two further neighbours of label `2`, each
with exactly one further neighbour, a leaf of label `1`. -/
def EndDD (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (v u : Nat) : Prop :=
  Y v = 4 ∧ ∃ x₁ x₂ g₁ g₂, x₁ < n ∧ x₂ < n ∧ g₁ < n ∧ g₂ < n ∧ x₁ ≠ x₂ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧
    g₁ ≠ v ∧ g₂ ≠ v ∧ 0 < A v x₁ ∧ 0 < A v x₂ ∧ 0 < A x₁ g₁ ∧ 0 < A x₂ g₂ ∧
    NbIn n A v [u, x₁, x₂] ∧ NbIn n A x₁ [v, g₁] ∧ NbIn n A x₂ [v, g₂] ∧
    Leaf n A g₁ x₁ ∧ Leaf n A g₂ x₂ ∧ Y x₁ = 2 ∧ Y x₂ = 2 ∧ Y g₁ = 1 ∧ Y g₂ = 1

/-- End shape (E1) in the clean model: a leaf `x₁` and a neighbour `x₂` with exactly one
further neighbour `g`, which is a leaf, or (`c = 6`, labels `2, 4, 2`) has exactly one further
neighbour `h`, a leaf of label `1`; `4 ≤ c ≤ 10` and the label inequalities. -/
def EndE1 (n : Nat) (A : Nat → Nat → Nat) (Y : Nat → Nat) (v u : Nat) : Prop :=
  4 ≤ Y v ∧ Y v ≤ 10 ∧ ∃ x₁ x₂ g, x₁ < n ∧ x₂ < n ∧ g < n ∧ x₁ ≠ x₂ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧
    g ≠ v ∧ 0 < A v x₁ ∧ 0 < A v x₂ ∧ 0 < A x₂ g ∧
    NbIn n A v [u, x₁, x₂] ∧ Leaf n A x₁ v ∧ NbIn n A x₂ [v, g] ∧
    Y x₁ + Y x₂ ≤ Y v ∧ Y v ≤ 2 * Y x₁ + 2 ∧ Y v + Y g ≤ 2 * Y x₂ + 1 ∧
    (Leaf n A g x₂ ∨
      (Y v = 6 ∧ Y x₁ = 2 ∧ Y x₂ = 4 ∧ Y g = 2 ∧ ∃ h, h < n ∧ h ≠ x₂ ∧ 0 < A g h ∧
        NbIn n A g [x₂, h] ∧ Leaf n A h g ∧ Y h = 1))

theorem leaf_of_one (hq : CQ n A Y) {g x : Nat} (hg : g < n) (hx : x < n) (hA : 0 < A g x)
    (hy : Y g = 1) : Leaf n A g x := by
  intro j hj hAj
  apply Classical.byContradiction; intro hne
  have := hq.two_le hg hx hj (Ne.symm hne) hA hAj; omega

/-- Three further neighbours of an end vertex: (E2). -/
theorem CQ.end_three_e2 (hq : CQ n A Y) {c v u x₁ x₂ x₃ : Nat} (hv : v < n) (hu : u < n)
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (hx₃ : x₃ < n) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h23 : x₂ ≠ x₃) (h1u : x₁ ≠ u) (h2u : x₂ ≠ u) (h3u : x₃ ≠ u)
    (hAu : 0 < A v u) (hA1 : 0 < A v x₁) (hA2 : 0 < A v x₂) (hA3 : 0 < A v x₃)
    (hvc : Y v = c) (huc : Y u = c) :
    c = 6 ∧ Leaf n A x₁ v ∧ Leaf n A x₂ v ∧ Leaf n A x₃ v ∧ Y x₁ = 2 ∧ Y x₂ = 2 ∧
      Y x₃ = 2 := by
  have hs := hq.end_three hv hu hx₁ hx₂ hx₃ h12 h13 h23 h1u h2u h3u hAu hA1 hA2 hA3 hvc huc
  -- a lower bound for each of the three
  have lb : ∀ x, x < n → 0 < A v x → (Leaf n A x v ∧ c ≤ 2 * Y x + 2 ∧ (Y x = 1 → c ≤ 2)) ∨
      (2 ≤ Y x ∧ c + 1 ≤ 2 * Y x + 1) := by
    intro x hx hA
    have hA' : 0 < A x v := by rw [hq.symm]; exact hA
    by_cases hL : Leaf n A x v
    · obtain ⟨l1, l2⟩ := hq.leafB hx hv hL hA'
      exact Or.inl ⟨hL, by omega, fun e => by have := l2 e; omega⟩
    · obtain ⟨g, hg, hAg, hgv⟩ := exists_of_not_leaf hL
      obtain ⟨t1, -⟩ := hq.twoB hx hv hg (Ne.symm hgv) hA' hAg
      have := hq.two_le hx hv hg (Ne.symm hgv) hA' hAg
      have := hq.lo g hg
      exact Or.inr ⟨by omega, by omega⟩
  have y1 := hq.lo x₁ hx₁; have y2 := hq.lo x₂ hx₂; have y3 := hq.lo x₃ hx₃
  rcases lb x₁ hx₁ hA1 with ⟨L1, a1, b1⟩ | ⟨a1, b1⟩ <;>
  rcases lb x₂ hx₂ hA2 with ⟨L2, a2, b2⟩ | ⟨a2, b2⟩ <;>
  rcases lb x₃ hx₃ hA3 with ⟨L3, a3, b3⟩ | ⟨a3, b3⟩
  · have : c = 6 ∧ Y x₁ = 2 ∧ Y x₂ = 2 ∧ Y x₃ = 2 := by
      by_cases e1 : Y x₁ = 1
      · have := b1 e1; omega
      by_cases e2 : Y x₂ = 1
      · have := b2 e2; omega
      by_cases e3 : Y x₃ = 1
      · have := b3 e3; omega
      omega
    exact ⟨this.1, L1, L2, L3, this.2.1, this.2.2.1, this.2.2.2⟩
  all_goals exfalso
  all_goals first
    | (by_cases e1 : Y x₁ = 1 <;> by_cases e2 : Y x₂ = 1 <;> by_cases e3 : Y x₃ = 1 <;>
        simp_all <;> omega)
    | omega

/-- **Non-`Forky` end vertices (clean model).** An end vertex of label `c` (one neighbour `u`
of label `c`, the others smaller) that is not `Forky` is of shape (E2) (`c = 6`), (E1)
(`4 ≤ c ≤ 10`) or the double defect (`c = 4`). -/
theorem CQ.end_nonforky (hq : CQ n A Y) {c v : Nat} (hv : v < n) (hE : EndV n A Y c v)
    (hnf : ¬ Forky n A v) :
    ∃ u, u < n ∧ 0 < A v u ∧ Y u = c ∧
      (EndE2 n A Y v u ∨ EndE1 n A Y v u ∨ EndDD n A Y v u) := by
  obtain ⟨hvc, u, hu, hAu, huc, hbelow⟩ := hE
  refine ⟨u, hu, hAu, huc, ?_⟩
  by_cases e3 : ∃ x₁ x₂ x₃, x₁ < n ∧ x₂ < n ∧ x₃ < n ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      x₁ ≠ u ∧ x₂ ≠ u ∧ x₃ ≠ u ∧ 0 < A v x₁ ∧ 0 < A v x₂ ∧ 0 < A v x₃
  · obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h12, h13, h23, h1u, h2u, h3u, hA1, hA2, hA3⟩ := e3
    obtain ⟨hc, L1, L2, L3, y1, y2, y3⟩ :=
      hq.end_three_e2 hv hu hx₁ hx₂ hx₃ h12 h13 h23 h1u h2u h3u hAu hA1 hA2 hA3 hvc huc
    have hN : NbIn n A v [u, x₁, x₂, x₃] := by
      intro j hj hA
      apply Classical.byContradiction; intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨-, -, -, -, -, y4⟩ := hq.end_three_e2 hv hu hx₁ hx₂ hj h12 (Ne.symm hm.2.1)
        (Ne.symm hm.2.2.1) h1u h2u hm.1 hAu hA1 hA2 hA hvc huc
      have hnd : [u, x₁, x₂, x₃, j].Nodup := by
        simp [Ne.symm h1u, Ne.symm h2u, Ne.symm h3u, h12, h13, h23, Ne.symm hm.1,
          Ne.symm hm.2.1, Ne.symm hm.2.2.1, Ne.symm hm.2.2.2]
      have := hq.five hv hu hx₁ hx₂ hx₃ hj hnd hAu hA1 hA2 hA3 hA
      omega
    refine Or.inl ⟨by omega, x₁, x₂, x₃, hx₁, hx₂, hx₃, ?_, hA1, hA2, hA3, hN, L1, L2, L3,
      y1, y2, y3⟩
    simp [Ne.symm h1u, Ne.symm h2u, Ne.symm h3u, h12, h13, h23]
  -- at most two further neighbours: the three-neighbour condition of `Forky` fails
  have hF1 : ∀ a b c' e, a < n → b < n → c' < n → e < n → a ≠ b → a ≠ c' → a ≠ e → b ≠ c' →
      b ≠ e → c' ≠ e → 0 < A v a → 0 < A v b → 0 < A v c' → 0 < A v e → False := by
    intro a b c' e ha hb hc he hab hac hae hbc hbe hce h1 h2 h3 h4
    apply e3
    by_cases au : a = u
    · subst au; exact ⟨b, c', e, hb, hc, he, hbc, hbe, hce, Ne.symm hab, Ne.symm hac,
        Ne.symm hae, h2, h3, h4⟩
    by_cases bu : b = u
    · subst bu; exact ⟨a, c', e, ha, hc, he, hac, hae, hce, au, Ne.symm hbc, Ne.symm hbe,
        h1, h3, h4⟩
    by_cases cu : c' = u
    · subst cu; exact ⟨a, b, e, ha, hb, he, hab, hae, hbe, au, bu, Ne.symm hce, h1, h2, h4⟩
    exact ⟨a, b, c', ha, hb, hc, hab, hac, hbc, au, bu, cu, h1, h2, h3⟩
  -- so there are three neighbours without two leaves among them; they are `u, x₁, x₂`
  have hex : ∃ x₁ x₂, x₁ < n ∧ x₂ < n ∧ x₁ ≠ x₂ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧ 0 < A v x₁ ∧
      0 < A v x₂ ∧ ¬ (Leaf n A x₁ v ∧ Leaf n A x₂ v) := by
    apply Classical.byContradiction; intro hno
    apply hnf
    refine ⟨hF1, fun a b c' ha hb hc hab hac hbc h1 h2 h3 => ?_⟩
    have two : ∀ x y, x < n → y < n → x ≠ y → x ≠ u → y ≠ u → 0 < A v x → 0 < A v y →
        Leaf n A x v ∧ Leaf n A y v := by
      intro x y hx hy hxy hxu hyu hAx hAy
      apply Classical.byContradiction; intro hnl
      exact hno ⟨x, y, hx, hy, hxy, hxu, hyu, hAx, hAy, hnl⟩
    by_cases au : a = u
    · subst au; exact Or.inr (Or.inr (two b c' hb hc hbc (Ne.symm hab) (Ne.symm hac) h2 h3))
    by_cases bu : b = u
    · subst bu; exact Or.inr (Or.inl (two a c' ha hc hac au (Ne.symm hbc) h1 h3))
    exact Or.inl (two a b ha hb hab au bu h1 h2)
  obtain ⟨x₁, x₂, hx₁, hx₂, h12, h1u, h2u, hA1, hA2, hnl⟩ := hex
  have hN : NbIn n A v [u, x₁, x₂] := by
    intro j hj hA
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    exact e3 ⟨x₁, x₂, j, hx₁, hx₂, hj, h12, Ne.symm hm.2.1, Ne.symm hm.2.2, h1u, h2u, hm.1,
      hA1, hA2, hA⟩
  have hs := hq.end_two hv hu hx₁ hx₂ h12 h1u h2u hAu hA1 hA2 hvc huc
  have l1 := hbelow x₁ hx₁ hA1 h1u
  have l2 := hbelow x₂ hx₂ hA2 h2u
  have hA1' : 0 < A x₁ v := by rw [hq.symm]; exact hA1
  have hA2' : 0 < A x₂ v := by rw [hq.symm]; exact hA2
  have y1 := hq.lo x₁ hx₁; have y2 := hq.lo x₂ hx₂
  -- a non-leaf `x` with further neighbour `g`: exactly the neighbours `v, g` when the other
  -- further neighbour `x'` of `v` satisfies `c ≤ 2 Y x' + 2`
  have only2 : ∀ x x' g, x < n → x' < n → g < n → g ≠ v → 0 < A v x → 0 < A x g →
      Y x + Y x' ≤ c → c ≤ 2 * Y x' + 2 → (Y x' = 1 → c ≤ 2) → Y x < c →
      NbIn n A x [v, g] := by
    intro x x' g hx hx' hg hgv hA hAg hsum hx'b hx'1 hxc j hj hAj
    apply Classical.byContradiction; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    have hA' : 0 < A x v := by rw [hq.symm]; exact hA
    have t3 := hq.three hx hv hg hj (Ne.symm hgv) (fun e => hm.1 e.symm) (fun e => hm.2 e.symm)
      hA' hAg hAj
    have yg := hq.lo g hg; have yj := hq.lo j hj
    have y1x' := hq.lo x' hx'
    have hl1 : Y g = 1 → Leaf n A g x := fun e => leaf_of_one hq hg hx (by rw [hq.symm]; exact hAg) e
    by_cases e : Y g = 1
    · have := (hq.leafB hg hx (hl1 e) (by rw [hq.symm]; exact hAg)).2 e
      by_cases e' : Y x' = 1
      · have := hx'1 e'; omega
      · omega
    · by_cases e' : Y x' = 1
      · have := hx'1 e'; omega
      · omega
  by_cases L1 : Leaf n A x₁ v
  · -- `x₁` a leaf, `x₂` not
    have L2 : ¬ Leaf n A x₂ v := fun h => hnl ⟨L1, h⟩
    obtain ⟨g, hg, hAg, hgv⟩ := exists_of_not_leaf L2
    obtain ⟨a1, a2⟩ := hq.leafB hx₁ hv L1 hA1'
    obtain ⟨t1, t2⟩ := hq.twoB hx₂ hv hg (Ne.symm hgv) hA2' hAg
    have y2' := hq.two_le hx₂ hv hg (Ne.symm hgv) hA2' hAg
    have yg := hq.lo g hg
    have hN2 := only2 x₂ x₁ g hx₂ hx₁ hg hgv hA2 hAg (by omega) (by rw [← hvc]; exact a1)
      (fun e => by rw [← hvc]; exact a2 e) (by omega)
    have hb1 : Y x₁ = 1 → Y v ≤ 2 := a2
    have hc4 : 4 ≤ Y v := by
      by_cases e : Y x₁ = 1
      · have := hb1 e; omega
      · omega
    have hAg' : 0 < A g x₂ := by rw [hq.symm]; exact hAg
    by_cases Lg : Leaf n A g x₂
    · obtain ⟨g1, g2⟩ := hq.leafB hg hx₂ Lg hAg'
      have hc10 : Y v ≤ 10 := by
        by_cases e : Y g = 1
        · have := g2 e; omega
        · omega
      exact Or.inr (Or.inl ⟨hc4, hc10, x₁, x₂, g, hx₁, hx₂, hg, h12, h1u, h2u, hgv, hA1, hA2,
        hAg, hN, L1, hN2, by omega, a1, by omega, Or.inl Lg⟩)
    · obtain ⟨h, hh, hAh, hhx⟩ := exists_of_not_leaf Lg
      have yh := hq.lo h hh
      obtain ⟨s1, s2⟩ := hq.twoB hg hx₂ hh (Ne.symm hhx) hAg' hAh
      have yg2 := hq.two_le hg hx₂ hh (Ne.symm hhx) hAg' hAh
      -- `g` has exactly the neighbours `x₂, h`
      have hNg : NbIn n A g [x₂, h] := by
        intro j hj hAj
        apply Classical.byContradiction; intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
        have t3 := hq.three hg hx₂ hh hj (Ne.symm hhx) (fun e => hm.1 e.symm)
          (fun e => hm.2 e.symm) hAg' hAh hAj
        have := hq.lo j hj
        by_cases e : Y x₁ = 1
        · have := hb1 e; omega
        · omega
      have key : Y v = 6 ∧ Y x₁ = 2 ∧ Y x₂ = 4 ∧ Y g = 2 ∧ Y h = 1 := by
        by_cases e : Y x₁ = 1
        · have := hb1 e; omega
        · omega
      have Lh : Leaf n A h g := leaf_of_one hq hh hg (by rw [hq.symm]; exact hAh) key.2.2.2.2
      exact Or.inr (Or.inl ⟨hc4, by omega, x₁, x₂, g, hx₁, hx₂, hg, h12, h1u, h2u, hgv, hA1,
        hA2, hAg, hN, L1, hN2, by omega, a1, by omega,
        Or.inr ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, h, hh, hhx, hAh, hNg, Lh,
          key.2.2.2.2⟩⟩)
  · obtain ⟨g₁, hg₁, hAg₁, hg₁v⟩ := exists_of_not_leaf L1
    obtain ⟨t1, t2⟩ := hq.twoB hx₁ hv hg₁ (Ne.symm hg₁v) hA1' hAg₁
    have yg1 := hq.lo g₁ hg₁
    by_cases L2 : Leaf n A x₂ v
    · -- symmetric to the previous case
      obtain ⟨a1, a2⟩ := hq.leafB hx₂ hv L2 hA2'
      have y1' := hq.two_le hx₁ hv hg₁ (Ne.symm hg₁v) hA1' hAg₁
      have hN1 := only2 x₁ x₂ g₁ hx₁ hx₂ hg₁ hg₁v hA1 hAg₁ (by omega) (by rw [← hvc]; exact a1)
        (fun e => by rw [← hvc]; exact a2 e) (by omega)
      have hNs : NbIn n A v [u, x₂, x₁] := by
        intro j hj hA
        have := hN j hj hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        omega
      have hc4 : 4 ≤ Y v := by
        by_cases e : Y x₂ = 1
        · have := a2 e; omega
        · omega
      have hAg₁' : 0 < A g₁ x₁ := by rw [hq.symm]; exact hAg₁
      by_cases Lg : Leaf n A g₁ x₁
      · obtain ⟨g1, g2⟩ := hq.leafB hg₁ hx₁ Lg hAg₁'
        have hc10 : Y v ≤ 10 := by
          by_cases e : Y g₁ = 1
          · have := g2 e; omega
          · omega
        exact Or.inr (Or.inl ⟨hc4, hc10, x₂, x₁, g₁, hx₂, hx₁, hg₁, Ne.symm h12, h2u, h1u,
          hg₁v, hA2, hA1, hAg₁, hNs, L2, hN1, by omega, a1, by omega, Or.inl Lg⟩)
      · obtain ⟨h, hh, hAh, hhx⟩ := exists_of_not_leaf Lg
        have yh := hq.lo h hh
        obtain ⟨s1, s2⟩ := hq.twoB hg₁ hx₁ hh (Ne.symm hhx) hAg₁' hAh
        have yg2 := hq.two_le hg₁ hx₁ hh (Ne.symm hhx) hAg₁' hAh
        have hNg : NbIn n A g₁ [x₁, h] := by
          intro j hj hAj
          apply Classical.byContradiction; intro hm
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
          have t3 := hq.three hg₁ hx₁ hh hj (Ne.symm hhx) (fun e => hm.1 e.symm)
            (fun e => hm.2 e.symm) hAg₁' hAh hAj
          have := hq.lo j hj
          by_cases e : Y x₂ = 1
          · have := a2 e; omega
          · omega
        have key : Y v = 6 ∧ Y x₂ = 2 ∧ Y x₁ = 4 ∧ Y g₁ = 2 ∧ Y h = 1 := by
          by_cases e : Y x₂ = 1
          · have := a2 e; omega
          · omega
        have Lh : Leaf n A h g₁ := leaf_of_one hq hh hg₁ (by rw [hq.symm]; exact hAh)
          key.2.2.2.2
        exact Or.inr (Or.inl ⟨hc4, by omega, x₂, x₁, g₁, hx₂, hx₁, hg₁, Ne.symm h12, h2u, h1u,
          hg₁v, hA2, hA1, hAg₁, hNs, L2, hN1, by omega, a1, by omega,
          Or.inr ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, h, hh, hhx, hAh, hNg, Lh,
            key.2.2.2.2⟩⟩)
    · -- both non-leaves: the double defect
      obtain ⟨g₂, hg₂, hAg₂, hg₂v⟩ := exists_of_not_leaf L2
      obtain ⟨s1, s2⟩ := hq.twoB hx₂ hv hg₂ (Ne.symm hg₂v) hA2' hAg₂
      have yg2 := hq.lo g₂ hg₂
      have key : Y v = 4 ∧ Y x₁ = 2 ∧ Y x₂ = 2 ∧ Y g₁ = 1 ∧ Y g₂ = 1 := by omega
      have nb : ∀ x g, x < n → g < n → g ≠ v → 0 < A v x → 0 < A x g → Y x = 2 →
          NbIn n A x [v, g] := by
        intro x g hx hg hgv hA hAg hyx j hj hAj
        apply Classical.byContradiction; intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
        have hA' : 0 < A x v := by rw [hq.symm]; exact hA
        have t3 := hq.three hx hv hg hj (Ne.symm hgv) (fun e => hm.1 e.symm)
          (fun e => hm.2 e.symm) hA' hAg hAj
        have := hq.lo g hg; have := hq.lo j hj
        omega
      exact Or.inr (Or.inr ⟨key.1, x₁, x₂, g₁, g₂, hx₁, hx₂, hg₁, hg₂, h12, h1u, h2u, hg₁v,
        hg₂v, hA1, hA2, hAg₁, hAg₂, hN, nb x₁ g₁ hx₁ hg₁ hg₁v hA1 hAg₁ key.2.1,
        nb x₂ g₂ hx₂ hg₂ hg₂v hA2 hAg₂ key.2.2.1,
        leaf_of_one hq hg₁ hx₁ (by rw [hq.symm]; exact hAg₁) key.2.2.2.1,
        leaf_of_one hq hg₂ hx₂ (by rw [hq.symm]; exact hAg₂) key.2.2.2.2,
        key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2⟩)

/-! ## The layer argument -/

theorem reach_lt (hsupp : Supported n A) {a x : Nat} (ha : a < n) (hr : Reach A a x) : x < n := by
  cases hr with
  | refl => exact ha
  | step _ hA => exact (hsupp _ _ hA).2

/-- Layers around a plateau: increments are `≤ 0`, and a zero increment only occurs at
label `c`. -/
theorem CQ.lay_mono (hq : CQ n A Y) {S : Nat → Prop} (c : Nat) (hS : ∀ z, S z → Y z = c)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z) :
    ∀ j x z, x < n → z < n → ¬ Lay n A S j x → Lay n A S j z → 0 < A z x →
      Y x ≤ Y z ∧ (Y x = Y z → Y z = c) := by
  intro j
  induction j with
  | zero =>
      intro x z hx hz hnx hz' hA
      exact ⟨hexit z x hz hx hz' hnx hA, fun _ => hS z hz'⟩
  | succ j ih =>
      intro x z hx hz hnx hz' hA
      have hnz : ¬ Lay n A S j z := fun h => hnx (Or.inr ⟨z, hz, h, hA⟩)
      rcases hz' with h0 | ⟨z', hz'n, hz'L, hA'⟩
      · exact absurd h0 hnz
      · obtain ⟨e1, e2⟩ := ih z z' hz hz'n hnz hz'L hA'
        have hne : x ≠ z' := fun he => hnx (Or.inl (he ▸ hz'L))
        have hA'' : 0 < A z z' := by rw [hq.symm]; exact hA'
        rcases Nat.lt_or_ge (Y z) (Y z') with hlt | hge
        · have := hq.desc_next hz hz'n hx hA'' hlt hne hA
          exact ⟨by omega, fun h => by omega⟩
        · have hzz : Y z = Y z' := by omega
          have := wconc' hq.bal hz hx hz'n hne hA hA'' (by omega)
          exact ⟨this, fun _ => by rw [hzz]; exact e2 (by omega)⟩

theorem CQ.lay_wit (hq : CQ n A Y) {S : Nat → Prop} (c : Nat) (hS : ∀ z, S z → Y z = c)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z) :
    ∀ j x, x < n → Lay n A S j x →
      S x ∨ ∃ z, z < n ∧ 0 < A z x ∧ Y x ≤ Y z ∧ (Y x = Y z → Y z = c) := by
  intro j
  induction j with
  | zero => intro x _ h; exact Or.inl h
  | succ j ih =>
      intro x hx h
      by_cases hj : Lay n A S j x
      · exact ih x hx hj
      · rcases h with h | ⟨z, hz, hzL, hA⟩
        · exact absurd h hj
        · exact Or.inr ⟨z, hz, hA, hq.lay_mono c hS hexit j x z hx hz hj hzL hA⟩

theorem CQ.lay_bound (hq : CQ n A Y) {S : Nat → Prop} (c : Nat) (hS : ∀ z, S z → Y z = c)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z) :
    ∀ j x, x < n → Lay n A S j x → Y x ≤ c := by
  intro j
  induction j with
  | zero => intro x _ h; exact Nat.le_of_eq (hS x h)
  | succ j ih =>
      intro x hx h
      by_cases hj : Lay n A S j x
      · exact ih x hx hj
      · rcases h with h | ⟨z, hz, hzL, hA⟩
        · exact absurd h hj
        · have := (hq.lay_mono c hS hexit j x z hx hz hj hzL hA).1
          have := ih z hz hzL; omega

/-- A vertex of label `c = max` (on its neighbourhood) with a neighbour of label `c` is a
trunk or an end vertex. -/
theorem CQ.level_c (hq : CQ n A Y) {c x u : Nat} (hall : ∀ j < n, 0 < A x j → Y j ≤ c)
    (hx : x < n) (hu : u < n) (hA : 0 < A x u) (hxc : Y x = c) (huc : Y u = c) :
    TrunkV n A Y c x ∨ EndV n A Y c x := by
  by_cases e : ∃ u', u' < n ∧ 0 < A x u' ∧ u' ≠ u ∧ Y u' = c
  · obtain ⟨u', hu', hA', hne, hc'⟩ := e
    obtain ⟨hN, a1, a2, hd, -, -, -, hex⟩ :=
      hq.trunk_vertex hx hu hu' (Ne.symm hne) hA hA' (by omega) (by omega)
    exact Or.inl ⟨hxc, u, u', hu, hu', Ne.symm hne, hA, hA', huc, hc', hN, a1, a2, hd, hex⟩
  · refine Or.inr ⟨hxc, u, hu, hA, huc, fun j hj hAj hne => ?_⟩
    have := hall j hj hAj
    rcases Nat.lt_or_ge (Y j) c with h1 | h1
    · exact h1
    · exact absurd ⟨j, hj, hAj, hne, by omega⟩ e

/-- **Plateau classification (clean quivers).** On the component of a plateau
`x₀ – x₁ – x₂` of label `c`, every label is `≤ c` and every vertex is a trunk, descending or
end vertex. -/
theorem CQ.plateau_classification (hq : CQ n A Y) {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < n)
    (hx₁ : x₁ < n) (hx₂ : x₂ < n) (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀) (hA2 : 0 < A x₁ x₂)
    (e0 : Y x₀ = Y x₁) (e2 : Y x₂ = Y x₁) :
    (∀ x, Reach A x₁ x → Y x ≤ Y x₁) ∧ ∀ x, Reach A x₁ x → VTypeC n A Y (Y x₁) x := by
  let S : Nat → Prop := fun v => v = x₀ ∨ v = x₁ ∨ v = x₂
  have hS : ∀ z, S z → Y z = Y x₁ := by
    intro z hz; rcases hz with rfl | rfl | rfl <;> omega
  have hN1 := (hq.trunk_vertex hx₁ hx₀ hx₂ h02 hA0 hA2 e0 e2).1
  have hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z := by
    intro z x hz hx hSz hSx hA
    have hx1 : x ≠ x₁ := fun he => hSx (Or.inr (Or.inl he))
    rcases hSz with rfl | rfl | rfl
    · exact wconc' hq.bal hz hx hx₁ hx1 hA (by rw [hq.symm]; exact hA0) (by omega)
    · exfalso; have := hN1 x hx hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact hSx (Or.inl rfl)
      · exact hSx (Or.inr (Or.inr rfl))
    · exact wconc' hq.bal hz hx hx₁ hx1 hA (by rw [hq.symm]; exact hA2) (by omega)
  have hall : ∀ x, Reach A x₁ x → Y x ≤ Y x₁ := by
    intro x hr
    obtain ⟨j, hj⟩ := lay_reach (S := S) hq.supp hr (Or.inr (Or.inl rfl))
    exact hq.lay_bound _ hS hexit j x (reach_lt hq.supp hx₁ hr) hj
  have hnb : ∀ x, Reach A x₁ x → ∀ j < n, 0 < A x j → Y j ≤ Y x₁ :=
    fun x hr j _ hA => hall j (Reach.step hr hA)
  refine ⟨hall, fun x hr => ?_⟩
  have hx := reach_lt hq.supp hx₁ hr
  have lc : ∀ u, u < n → 0 < A x u → Y x = Y x₁ → Y u = Y x₁ →
      VTypeC n A Y (Y x₁) x := by
    intro u hu hA hxc huc
    rcases hq.level_c (hnb x hr) hx hu hA hxc huc with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  by_cases hSx : S x
  · rcases hSx with rfl | rfl | rfl
    · exact lc x₁ hx₁ (by rw [hq.symm]; exact hA0) e0 rfl
    · exact lc x₀ hx₀ hA0 rfl e0
    · exact lc x₁ hx₁ (by rw [hq.symm]; exact hA2) e2 rfl
  · obtain ⟨j, hj⟩ := lay_reach (S := S) hq.supp hr (Or.inr (Or.inl rfl))
    rcases hq.lay_wit _ hS hexit j x hx hj with h0 | ⟨z, hz, hA, hle, heq⟩
    · exact absurd h0 hSx
    · have hA' : 0 < A x z := by rw [hq.symm]; exact hA
      rcases Nat.lt_or_ge (Y x) (Y z) with hlt | hge
      · exact Or.inr (Or.inl ⟨z, hz, hA', hlt, fun j hj hAj hne =>
          hq.desc_next hx hz hj hA' hlt hne hAj⟩)
      · have hzc := heq (by omega)
        exact lc z hz hA' (by omega) hzc

/-! ## Quivers of paths and two-leaf forks contain no non-isomorphic `D̃`, `Ẽ` -/

/-- A cycle embedded in a connected clean quiver is the whole quiver. -/
theorem CQ.cycle_iso (hq : CQ n A Y) (hconn : Connected n A) {m : Nat} (hm : 0 < m)
    {vs : List Nat} (hemb : Embeds n A (cycle m) vs) : IsoTo n A (cycle m) vs := by
  have hbal' : ∀ i < n, fsum n (fun j => A i j * Y j) + (fun _ => 0) i ≤
      2 * Y i + (cl n A Y i + df n A Y i) :=
    fun i hi => by have := hq.bal i hi; simp only; omega
  have hPa := cycle_isAffine m hm
  have hS := setup_of_embeds hPa hemb hbal'
  have hpd : ∀ b < (cycle m).m, 2 ≤ fsum (cycle m).m (fun c => (cycle m).adj b c) := by
    intro b hb
    have h := (cycle m).null_of_isAffine hPa b hb
    have h1 : fsum (cycle m).m (fun c => (cycle m).adj b c * (cycle m).δ c) =
        fsum (cycle m).m (fun c => (cycle m).adj b c) := by
      apply fsum_congr; intro c _; show _ * 1 = _; rw [Nat.mul_one]
    have h2 : (cycle m).δ b = 1 := rfl
    omega
  have hz : fsum (cycle m).m (fun a => (cycle m).δ a * (cl n A Y (vs.getD a 0) +
      df n A Y (vs.getD a 0))) = 0 := by
    apply fsum_zero_of_lt; intro a ha
    have hdg := deg_ge hS.finj hS.le ha
    have := hpd a ha
    rw [cl_two (by omega), emb_df_zero hq.lo1 hemb hpd ha]; rfl
  have hcl : fsum (cycle m).m (fun a => (cycle m).δ a * (cl n A Y (vs.getD a 0) +
      df n A Y (vs.getD a 0))) ≤ fsum (cycle m).m (fun a => (cycle m).δ a * 0) := by
    rw [hz]; exact Nat.zero_le _
  exact (embedded_shifted_eq hPa hm hemb hq.supp hconn (fun i hi => hq.lo i hi) hbal'
    hcl).1

/-- In the non-Dynkin case there are no multiple edges (a double edge is a rigid `Ã₁`). -/
theorem CQ.simple_of_core (hq : CQ n A Y) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i = 0) {P : Pattern} {vs : List Nat}
    (hP3 : 3 ≤ P.m) (hemb : Embeds n A P vs) : ∀ i j, A i j ≤ 1 := by
  intro i j
  apply Classical.byContradiction; intro hc
  have hA : 0 < A i j := by omega
  have hi := (hq.supp i j hA).1; have hj := (hq.supp i j hA).2
  have hij : i ≠ j := fun he => by subst he; have := hloop i hi; omega
  have hcyc : Embeds n A (cycle 2) [i, j] := by
    refine ⟨rfl, by simp [hij], by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption,
      fun a b ha hb => ?_⟩
    have ha' : a = 0 ∨ a = 1 := by show a = 0 ∨ a = 1; have : a < 2 := ha; omega
    have hb' : b = 0 ∨ b = 1 := by show b = 0 ∨ b = 1; have : b < 2 := hb; omega
    have e01 : (cycle 2).adj 0 1 = 2 := by decide
    have e10 : (cycle 2).adj 1 0 = 2 := by decide
    have e00 : (cycle 2).adj 0 0 = 0 := by decide
    have e11 : (cycle 2).adj 1 1 = 0 := by decide
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · rw [e00]; exact Nat.zero_le _
    · rw [e01]; show 2 ≤ A i j; omega
    · rw [e10]; show 2 ≤ A j i; rw [hq.symm]; omega
    · rw [e11]; exact Nat.zero_le _
  have hiso := hq.cycle_iso hconn (by decide) hcyc
  have hall := hiso.2.2.2.1
  have m0 := hall _ (emb_lt hemb (show 0 < P.m by omega))
  have m1 := hall _ (emb_lt hemb (show 1 < P.m by omega))
  have m2 := hall _ (emb_lt hemb (show 2 < P.m by omega))
  have d01 := emb_ne hemb (show 0 < P.m by omega) (show 1 < P.m by omega) (by decide)
  have d02 := emb_ne hemb (show 0 < P.m by omega) (show 2 < P.m by omega) (by decide)
  have d12 := emb_ne hemb (show 1 < P.m by omega) (show 2 < P.m by omega) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m0 m1 m2
  omega

/-- The `D̃_{L+4}` case (`L ≥ 1`) of `CQ.iso_of_forks`. -/
theorem CQ.dtilde_contra (hq : CQ n A Y) (hconn : Connected n A) (hs1 : ∀ i j, A i j ≤ 1)
    (hfk : ∀ x < n, Forky n A x) {L : Nat} (hL1 : 1 ≤ L) {vs : List Nat}
    (hemb : Embeds n A (dtilde L) vs) (hni : ¬ IsoTo n A (dtilde L) vs) : False := by
  have hm : (dtilde L).m = L + 5 := rfl
  let φ : Nat → Nat := fun a => vs.getD a 0
  have hl : ∀ a, a < L + 5 → φ a < n := fun a ha => emb_lt hemb (by rw [hm]; exact ha)
  have hne : ∀ a b, a < L + 5 → b < L + 5 → a ≠ b → φ a ≠ φ b :=
    fun a b ha hb hab => emb_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
  have hA : ∀ a b, a < L + 5 → b < L + 5 → Graph.DAdj L a b → 0 < A (φ a) (φ b) := by
    intro a b ha hb hD
    apply emb_adj hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb)
    rw [Graph.dtilde_adj, if_pos hD]
  have nl : ∀ a b e, a < L + 5 → b < L + 5 → e < L + 5 → Graph.DAdj L a e → e ≠ b →
      ¬ Leaf n A (φ a) (φ b) := fun a b e ha hb he hD heb =>
    not_leaf (hl e he) (hA a e ha he hD) (hne e b he hb heb)
  have br : ∀ o i c₁ c₂, o < L + 5 → i < L + 5 → c₁ < L + 5 → c₂ < L + 5 → o ≠ i →
      o ≠ c₁ → o ≠ c₂ → i ≠ c₁ → i ≠ c₂ → c₁ ≠ c₂ → Graph.DAdj L o i → Graph.DAdj L o c₁ →
      Graph.DAdj L o c₂ → ¬ Leaf n A (φ i) (φ o) →
      Leaf n A (φ c₁) (φ o) ∧ Leaf n A (φ c₂) (φ o) := by
    intro o i c₁ c₂ ho hi h1 h2 _ _ _ hi1 hi2 h12 hDi hD1 hD2 hnl
    rcases (hfk _ (hl o ho)).2 _ _ _ (hl i hi) (hl c₁ h1) (hl c₂ h2) (hne i c₁ hi h1 hi1)
      (hne i c₂ hi h2 hi2) (hne c₁ c₂ h1 h2 h12) (hA o i ho hi hDi) (hA o c₁ ho h1 hD1)
      (hA o c₂ ho h2 hD2) with ⟨h', _⟩ | ⟨h', _⟩ | hh
    · exact absurd h' hnl
    · exact absurd h' hnl
    · exact hh
  -- the vertex `1` (`L ≥ 2`: a path vertex; `L = 1`: the second branch point) is not a leaf
  have n10 : ¬ Leaf n A (φ 1) (φ 0) := by
    by_cases h1 : L = 1
    · exact nl 1 0 (L + 3) (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega)
        (by omega)
    · exact nl 1 0 2 (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega) (by omega)
  have nL : ¬ Leaf n A (φ (L - 1)) (φ L) := by
    by_cases h1 : L = 1
    · exact nl (L - 1) L (L + 1) (by omega) (by omega) (by omega)
        (by unfold Graph.DAdj; omega) (by omega)
    · exact nl (L - 1) L (L - 2) (by omega) (by omega) (by omega)
        (by unfold Graph.DAdj; omega) (by omega)
  have B0 := br 0 1 (L + 1) (L + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega)
    (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega) n10
  have BL := br L (L - 1) (L + 3) (L + 4) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega)
    nL
  obtain ⟨a, ha, -, hZ, -⟩ := core_data' hq.bal hq.lo hq.symm hq.supp hconn (nbD_ok' hL1)
    (by rw [hm]; omega) hemb hni
  rw [hm] at ha
  unfold LZ at hZ
  obtain ⟨w, hw, hAw, hwl⟩ := extra_nbr hs1 (x := φ a) ((nbD L a).map φ)
    (nb_nodup hemb (nbD_ok' hL1) (by rw [hm]; exact ha))
    (nb_lt hemb (nbD_ok' hL1) (by rw [hm]; exact ha))
    (by rw [List.length_map]; show (nbD L a).length + 1 ≤ deg n A (vs.getD a 0); omega)
  have hwne : ∀ c, c ∈ nbD L a → w ≠ φ c := fun c hc he =>
    hwl (he ▸ List.mem_map_of_mem hc)
  have four : ∀ o c₁ c₂ c₃, o < L + 5 → c₁ < L + 5 → c₂ < L + 5 → c₃ < L + 5 →
      c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ → Graph.DAdj L o c₁ → Graph.DAdj L o c₂ →
      Graph.DAdj L o c₃ → 0 < A (φ o) w → w ≠ φ c₁ → w ≠ φ c₂ → w ≠ φ c₃ → False := by
    intro o c₁ c₂ c₃ ho h1 h2 h3 h12 h13 h23 hD1 hD2 hD3 hAw w1 w2 w3
    exact (hfk _ (hl o ho)).1 _ _ _ _ (hl c₁ h1) (hl c₂ h2) (hl c₃ h3) hw
      (hne c₁ c₂ h1 h2 h12) (hne c₁ c₃ h1 h3 h13) (Ne.symm w1) (hne c₂ c₃ h2 h3 h23)
      (Ne.symm w2) (Ne.symm w3) (hA o c₁ ho h1 hD1) (hA o c₂ ho h2 hD2) (hA o c₃ ho h3 hD3) hAw
  by_cases a0 : a = 0
  · subst a0
    have hnb : nbD L 0 = [1, L + 1, L + 2] := by unfold nbD; simp
    exact four 0 1 (L + 1) (L + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega)
      (by unfold Graph.DAdj; omega) hAw (hwne 1 (by rw [hnb]; simp))
      (hwne (L + 1) (by rw [hnb]; simp)) (hwne (L + 2) (by rw [hnb]; simp))
  by_cases aL : a = L
  · subst aL
    have hnb : nbD a a = [a - 1, a + 3, a + 4] := by
      unfold nbD; rw [if_neg a0, if_neg (by omega), if_pos rfl]
    exact four a (a - 1) (a + 3) (a + 4) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by unfold Graph.DAdj; omega)
      (by unfold Graph.DAdj; omega) (by unfold Graph.DAdj; omega) hAw
      (hwne (a - 1) (by rw [hnb]; simp)) (hwne (a + 3) (by rw [hnb]; simp))
      (hwne (a + 4) (by rw [hnb]; simp))
  by_cases aP : a < L
  · have hnb : nbD L a = [a - 1, a + 1] := by
      unfold nbD; rw [if_neg a0, if_pos aP]
    have w1 := hwne (a - 1) (by rw [hnb]; simp)
    have w2 := hwne (a + 1) (by rw [hnb]; simp)
    have hD1 : Graph.DAdj L a (a - 1) := by unfold Graph.DAdj; omega
    have hD2 : Graph.DAdj L a (a + 1) := by unfold Graph.DAdj; omega
    have n1 : ¬ Leaf n A (φ (a - 1)) (φ a) := by
      by_cases a1 : a = 1
      · exact nl (a - 1) a (L + 1) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
      · exact nl (a - 1) a (a - 2) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
    have n2 : ¬ Leaf n A (φ (a + 1)) (φ a) := by
      by_cases a1 : a + 1 = L
      · exact nl (a + 1) a (L + 3) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
      · exact nl (a + 1) a (a + 2) (by omega) (by omega) (by omega)
          (by unfold Graph.DAdj; omega) (by omega)
    rcases (hfk _ (hl a (by omega))).2 _ _ _ (hl (a - 1) (by omega)) (hl (a + 1) (by omega)) hw
      (hne _ _ (by omega) (by omega) (by omega)) (Ne.symm w1) (Ne.symm w2)
      (hA a (a - 1) (by omega) (by omega) hD1) (hA a (a + 1) (by omega) (by omega) hD2) hAw
      with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · exact n1 h'
    · exact n1 h'
    · exact n2 h'
  · by_cases aB : a ≤ L + 2
    · have hnb : nbD L a = [0] := by
        unfold nbD; rw [if_neg a0, if_neg aP, if_neg aL, if_pos aB]
      have hw0 := hwne 0 (by rw [hnb]; simp)
      rcases (show a = L + 1 ∨ a = L + 2 by omega) with rfl | rfl
      · exact hw0 (B0.1 w hw hAw)
      · exact hw0 (B0.2 w hw hAw)
    · have hnb : nbD L a = [L] := by
        unfold nbD; rw [if_neg a0, if_neg aP, if_neg aL, if_neg aB]
      have hwL := hwne L (by rw [hnb]; simp)
      rcases (show a = L + 3 ∨ a = L + 4 by omega) with rfl | rfl
      · exact hwL (BL.1 w hw hAw)
      · exact hwL (BL.2 w hw hAw)

/-- **No non-isomorphic `D̃`/`Ẽ` in a clean quiver of paths and two-leaf forks.** -/
theorem CQ.iso_of_forks (hq : CQ n A Y) (hconn : Connected n A) (hs1 : ∀ i j, A i j ≤ 1)
    (hfk : ∀ x < n, Forky n A x) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs) :
    IsoTo n A P vs := by
  apply Classical.byContradiction; intro hni
  rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
  · rcases (show L = 0 ∨ 1 ≤ L by omega) with rfl | hL1
    · have hm : (dtilde 0).m = 5 := rfl
      have hA : ∀ b, b < 5 → b ≠ 0 → 0 < A (vs.getD 0 0) (vs.getD b 0) := by
        intro b hb hb0
        apply emb_adj hemb (by rw [hm]; decide) (by rw [hm]; exact hb)
        rw [Graph.dtilde_adj, if_pos (by unfold Graph.DAdj; omega)]
      have hl : ∀ b, b < 5 → vs.getD b 0 < n := fun b hb => emb_lt hemb (by rw [hm]; exact hb)
      have hne : ∀ a b, a < 5 → b < 5 → a ≠ b → vs.getD a 0 ≠ vs.getD b 0 :=
        fun a b ha hb hab => emb_ne hemb (by rw [hm]; exact ha) (by rw [hm]; exact hb) hab
      exact (hfk _ (hl 0 (by decide))).1 _ _ _ _ (hl 1 (by decide)) (hl 2 (by decide))
        (hl 3 (by decide)) (hl 4 (by decide)) (hne 1 2 (by decide) (by decide) (by decide))
        (hne 1 3 (by decide) (by decide) (by decide)) (hne 1 4 (by decide) (by decide) (by decide))
        (hne 2 3 (by decide) (by decide) (by decide)) (hne 2 4 (by decide) (by decide) (by decide))
        (hne 3 4 (by decide) (by decide) (by decide)) (hA 1 (by decide) (by decide))
        (hA 2 (by decide) (by decide)) (hA 3 (by decide) (by decide))
        (hA 4 (by decide) (by decide))
    · exact hq.dtilde_contra hconn hs1 hfk hL1 hemb hni
  · exact centre_contra hemb hfk (o := 0) (c₁ := 1) (c₂ := 3) (c₃ := 5) (e₂ := 4) (e₃ := 6)
      (by decide) (by decide) (by decide)
  · exact centre_contra hemb hfk (o := 0) (c₁ := 1) (c₂ := 2) (c₃ := 5) (e₂ := 3) (e₃ := 6)
      (by decide) (by decide) (by decide)
  · exact centre_contra hemb hfk (o := 0) (c₁ := 1) (c₂ := 2) (c₃ := 4) (e₂ := 3) (e₃ := 5)
      (by decide) (by decide) (by decide)

/-- A trunk vertex is `Forky`. -/
theorem forky_of_trunk {c x : Nat} (h : TrunkV n A Y c x) : Forky n A x := by
  obtain ⟨-, u₁, u₂, -, -, -, -, -, -, -, hN, -⟩ := h
  exact forky_two hN

/-- **Non-Dynkin clean quivers with a plateau.** If some `D̃`/`Ẽ` embeds non-isomorphically
in a connected loop-free clean quiver with a plateau `x₀ – x₁ – x₂` of label `c`, then all
labels are `≤ c`, every vertex is a trunk, descending or end vertex, all edges are simple, and
some vertex `x` is not `Forky`; such an `x` is a descending vertex or an end vertex, and has at
least two neighbours besides its larger (resp. label-`c`) neighbour. -/
theorem clean_plateau_nondynkin (hq : CQ n A Y) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i = 0) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < n) (hx₁ : x₁ < n) (hx₂ : x₂ < n)
    (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀) (hA2 : 0 < A x₁ x₂) (e0 : Y x₀ = Y x₁)
    (e2 : Y x₂ = Y x₁) :
    (∀ x < n, Y x ≤ Y x₁) ∧ (∀ x < n, VTypeC n A Y (Y x₁) x) ∧ (∀ i j, A i j ≤ 1) ∧
      ∃ x, x < n ∧ ¬ Forky n A x ∧ (DescV n A Y x ∨ EndV n A Y (Y x₁) x) ∧
        ∃ p a b, p < n ∧ a < n ∧ b < n ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ 0 < A x p ∧ 0 < A x a ∧
          0 < A x b ∧ Y a < Y x ∧ Y b < Y x ∧ Y x ≤ Y p ∧ Y a + Y b + Y p ≤ 2 * Y x := by
  obtain ⟨hall, hvt⟩ := hq.plateau_classification hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hall' : ∀ x < n, Y x ≤ Y x₁ := fun x hx => hall x (hconn x₁ x hx₁ hx)
  have hvt' : ∀ x < n, VTypeC n A Y (Y x₁) x := fun x hx => hvt x (hconn x₁ x hx₁ hx)
  have hs1 := hq.simple_of_core hconn hloop (core_m hP) hemb
  refine ⟨hall', hvt', hs1, ?_⟩
  by_cases hf : ∀ x < n, Forky n A x
  · exact absurd (hq.iso_of_forks hconn hs1 hf hP hemb) hni
  obtain ⟨x, hx, hnf⟩ : ∃ x, x < n ∧ ¬ Forky n A x := by
    apply Classical.byContradiction; intro hc; apply hf
    intro x hx
    exact Classical.byContradiction (fun hn => hc ⟨x, hx, hn⟩)
  -- the "parent" `p` and the strict-below condition
  have key : ∀ p, p < n → 0 < A x p → Y x ≤ Y p → (∀ j < n, 0 < A x j → j ≠ p → Y j < Y x) →
      ∃ p a b, p < n ∧ a < n ∧ b < n ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ 0 < A x p ∧ 0 < A x a ∧
        0 < A x b ∧ Y a < Y x ∧ Y b < Y x ∧ Y x ≤ Y p ∧ Y a + Y b + Y p ≤ 2 * Y x := by
    intro p hp hAp hle hlt
    by_cases e1 : ∃ a, a < n ∧ 0 < A x a ∧ a ≠ p
    · obtain ⟨a, ha, hAa, hap⟩ := e1
      by_cases e2 : ∃ b, b < n ∧ 0 < A x b ∧ b ≠ p ∧ b ≠ a
      · obtain ⟨b, hb, hAb, hbp, hba⟩ := e2
        exact ⟨p, a, b, hp, ha, hb, Ne.symm hap, Ne.symm hbp, Ne.symm hba, hAp, hAa, hAb,
          hlt a ha hAa hap, hlt b hb hAb hbp, hle,
          by have := hq.desc_two hx hp ha hb (Ne.symm hba) hap hbp hAp hAa hAb; omega⟩
      · exfalso; apply hnf
        apply forky_two (p := p) (q := a)
        intro j hj hA
        apply Classical.byContradiction; intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
        exact e2 ⟨j, hj, hA, hm.1, hm.2⟩
    · exfalso; apply hnf
      apply forky_one (p := p)
      intro j hj hA
      apply Classical.byContradiction; intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact e1 ⟨j, hj, hA, hm⟩
  rcases hvt' x hx with hT | hD | hE
  · exact absurd (forky_of_trunk hT) hnf
  · obtain ⟨p, hp, hAp, hlt, hbelow⟩ := hD
    exact ⟨x, hx, hnf, Or.inl ⟨p, hp, hAp, hlt, hbelow⟩, key p hp hAp (by omega) hbelow⟩
  · obtain ⟨hxc, u, hu, hAu, huc, hbelow⟩ := hE
    exact ⟨x, hx, hnf, Or.inr ⟨hxc, u, hu, hAu, huc, hbelow⟩,
      key u hu hAu (by omega) (fun j hj hA hne => by rw [hxc]; exact hbelow j hj hA hne)⟩

/-- **Non-Dynkin clean quivers with a plateau: the local shapes.** If some `D̃`/`Ẽ` embeds
non-isomorphically in a connected loop-free clean quiver with a plateau of label `c`, then all
labels are `≤ c`, all edges simple, every vertex is a trunk, descending or end vertex, all
descending vertices are `Forky`, `4 ≤ c ≤ 10`, and some end vertex `v` (label-`c` neighbour
`u`) has one of the shapes (E2) (`c = 6`, three leaves of label `2`), (E1) (a leaf and a
two-step tail, `4 ≤ c ≤ 10`) or the double defect (`c = 4`). -/
theorem clean_plateau_ends (hq : CQ n A Y) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i = 0) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < n) (hx₁ : x₁ < n) (hx₂ : x₂ < n)
    (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀) (hA2 : 0 < A x₁ x₂) (e0 : Y x₀ = Y x₁)
    (e2 : Y x₂ = Y x₁) :
    (∀ x < n, Y x ≤ Y x₁) ∧ (∀ x < n, VTypeC n A Y (Y x₁) x) ∧ (∀ i j, A i j ≤ 1) ∧
      (∀ x < n, DescV n A Y x → Forky n A x) ∧ 4 ≤ Y x₁ ∧ Y x₁ ≤ 10 ∧
      ∃ v u, v < n ∧ u < n ∧ EndV n A Y (Y x₁) v ∧ 0 < A v u ∧ Y u = Y x₁ ∧
        (EndE2 n A Y v u ∨ EndE1 n A Y v u ∨ EndDD n A Y v u) := by
  obtain ⟨hall, hvt, hs1, x, hx, hnf, hDE, -⟩ :=
    clean_plateau_nondynkin hq hconn hloop hP hemb hni hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hdf : ∀ x < n, DescV n A Y x → Forky n A x := by
    intro x hx hD
    obtain ⟨p, hp, hAp, hlt, -⟩ := hD
    exact hq.desc_forky hx hp hAp hlt
  rcases hDE with hD | hE
  · exact absurd (hdf x hx hD) hnf
  obtain ⟨u, hu, hAu, huc, hS⟩ := hq.end_nonforky hx hE hnf
  have hxc := hE.1
  have hc : 4 ≤ Y x₁ ∧ Y x₁ ≤ 10 := by
    rcases hS with h | h | h
    · have := h.1; omega
    · have := h.1; have := h.2.1; omega
    · have := h.1; omega
  exact ⟨hall, hvt, hs1, hdf, hc.1, hc.2, x, u, hx, hu, hE, hAu, huc, hS⟩

end CleanTrunk
end N2.Quiver
