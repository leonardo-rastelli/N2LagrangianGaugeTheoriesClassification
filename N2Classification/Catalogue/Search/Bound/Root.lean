import N2Classification.Catalogue.Search.Bound.Node

/-!
# The root: arithmetic

`bnd_root`: if the root has label `M ≥ 43`, every child summary satisfies the invariant with
respect to the root, and the children labels sum to at most `2M` (when there are at least two
children), then the root summary passes the ADE test. The non-ADE configurations of arms
(`A(n)` = path rooted at its end, `D` = `D`-type) all force `M ≤ 42`; the extreme case is
`E₁₀ = T(1,2,6)` with `M ≤ 21·ε(1) + 20·ε(2) ≤ 42`.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- The class of an arm at the root, `a = M − y`. -/
def bnd_cls (M : Nat) (E1 E2 : Int) (s : Sm) : Prop :=
  (s.D = 2 ∧ s.P = 1 ∧ 2 * ((M : Int) - s.y) ≤ M + E1) ∨
  (s.D = 3 ∧ s.P = 2 ∧ 3 * ((M : Int) - s.y) ≤ M + E2) ∨
  (s.D = 4 ∧ s.P = 3 ∧ 4 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 5 ∧ s.P = 4 ∧ 5 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 6 ∧ s.P = 5 ∧ 6 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 7 ∧ s.P = 6 ∧ 7 * ((M : Int) - s.y) ≤ M + E2) ∨
  (s.D = 8 ∧ s.P = 7 ∧ 8 * ((M : Int) - s.y) ≤ M + E1) ∨
  (∃ n : Int, 8 ≤ n ∧ s.D = n + 1 ∧ s.P = n ∧ 9 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 4 ∧ s.P = 4 ∧ (M : Int) - s.y ≤ 2)

theorem bnd_eps_67 (k : Kind) : bnd_eps k 6 = bnd_eps k 2 ∧ bnd_eps k 7 = bnd_eps k 1 ∧
    bnd_eps k 1 + bnd_eps k 2 ≤ 2 := by
  unfold bnd_eps; split <;> (try split) <;> simp_all

theorem bnd_to_cls {k : Kind} {M : Nat} {s : Sm} (h : bnd_invP k M s) (hy : s.y ≤ M) :
    s.ok = true ∧ bnd_cls M (bnd_eps k 1) (bnd_eps k 2) s := by
  obtain ⟨hok, ⟨n, hn, hD, hP, hE⟩ | ⟨hD, hP, hE⟩⟩ := h
  · refine ⟨hok, ?_⟩
    obtain ⟨e6, e7, -⟩ := bnd_eps_67 k
    have hle := bnd_eps_le k n
    have key : ((n : Int) + 1) * ((M : Int) - s.y) = (n : Int) * M - (n + 1) * s.y + M := by
      simp only [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n := by omega
    unfold bnd_cls
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; right; right; left
      refine ⟨n, by omega, hD, hP, ?_⟩
      have : (9 : Int) * ((M : Int) - s.y) ≤ ((n : Int) + 1) * ((M : Int) - s.y) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  · exact ⟨hok, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hD, hP, by omega⟩)))))))⟩

theorem bnd_cls_two {M : Nat} {E1 E2 : Int} {s : Sm} (h : bnd_cls M E1 E2 s) (h1 : E1 ≤ 2)
    (h2 : E2 ≤ 2) (hM : 4 ≤ M) :
    2 * ((M : Int) - s.y) ≤ M + 2 ∧ ((s.D = 2 ∧ s.P = 1) ∨ 3 * ((M : Int) - s.y) ≤ M + 2) ∧
      s.P ≤ s.D ∧ 0 < s.D := by
  unfold bnd_cls at h
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨n, hn, a, b, c⟩ | ⟨a, b, c⟩ <;> omega

theorem ddOf_three (a b c d e f : Int) : ddOf [(a, b), (c, d), (e, f)] =
    (2 * (a * c * e) - ((b * c + d * a) * e + f * (a * c)), a * c * e) := by
  simp [ddOf, ddStep]

theorem ddOf_four (a b c d e f g h : Int) : ddOf [(a, b), (c, d), (e, f), (g, h)] =
    (2 * (a * c * e * g) - (((b * c + d * a) * e + f * (a * c)) * g + h * (a * c * e)),
      a * c * e * g) := by
  simp [ddOf, ddStep]

theorem bnd_smAt_ok {y : Nat} {cs : List Sm} (hok : ∀ s ∈ cs, s.ok = true)
    (hd : 0 ≤ (ddOf (cs.map fun s => (s.D, s.P))).1) : (smAt true y cs).ok = true := by
  unfold smAt
  rw [if_pos (List.all_eq_true.mpr hok)]
  simp only [if_true, decide_eq_true_eq]
  rw [if_pos hd]

theorem bnd_dd2 {D1 P1 D2 P2 : Int} (h1 : P1 ≤ D1) (h2 : P2 ≤ D2) (p1 : 0 ≤ D1) (p2 : 0 ≤ D2) :
    0 ≤ 2 * (D1 * D2) - (P1 * D2 + P2 * D1) := by
  have e : 2 * (D1 * D2) - (P1 * D2 + P2 * D1) = (D1 - P1) * D2 + (D2 - P2) * D1 := by
    simp only [Int.sub_mul, Int.mul_comm D2 D1]; omega
  rw [e]
  exact Int.add_nonneg (Int.mul_nonneg (by omega) p2) (Int.mul_nonneg (by omega) p1)

set_option maxHeartbeats 4000000 in
theorem bnd_root3 {M : Nat} {E1 E2 : Int} {s₁ s₂ s₃ : Sm} (hM : 43 ≤ M) (e0 : 0 ≤ E1)
    (e0' : 0 ≤ E2) (e12 : E1 + E2 ≤ 2)
    (c1 : bnd_cls M E1 E2 s₁) (c2 : bnd_cls M E1 E2 s₂) (c3 : bnd_cls M E1 E2 s₃)
    (hy1 : s₁.y ≤ M) (hy2 : s₂.y ≤ M) (hy3 : s₃.y ≤ M) (hs : s₁.y + s₂.y + s₃.y ≤ 2 * M) :
    0 ≤ (ddOf [(s₁.D, s₁.P), (s₂.D, s₂.P), (s₃.D, s₃.P)]).1 := by
  rw [ddOf_three]
  unfold bnd_cls at c1 c2 c3
  rcases c1 with ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ |
    ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨n1, hn1, a1, b1, h1⟩ | ⟨a1, b1, h1⟩ <;>
  rcases c2 with ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ |
    ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨n2, hn2, a2, b2, h2⟩ | ⟨a2, b2, h2⟩ <;>
  rcases c3 with ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ |
    ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨n3, hn3, a3, b3, h3⟩ | ⟨a3, b3, h3⟩ <;>
  first
  | omega
  | (rw [a1, b1, a2, b2, a3, b3]; simp only [Int.add_mul, Int.mul_add]; omega)

/-- **The root.** -/
theorem bnd_root {k : Kind} {M : Nat} {cs : List Sm} (hM : 43 ≤ M)
    (hinv : ∀ s ∈ cs, bnd_invP k M s ∧ s.y ≤ M)
    (hbal : 2 ≤ cs.length → lsum (cs.map (·.y)) ≤ 2 * M) :
    (smAt true M cs).ok = true := by
  obtain ⟨e6, e7, e12⟩ := bnd_eps_67 k
  have e1 := bnd_eps_nonneg k 1
  have e2 := bnd_eps_nonneg k 2
  have E1 := bnd_eps_le k 1
  have E2 := bnd_eps_le k 2
  have hc : ∀ s ∈ cs, s.ok = true ∧ bnd_cls M (bnd_eps k 1) (bnd_eps k 2) s ∧ s.y ≤ M :=
    fun s hs => ⟨(bnd_to_cls (hinv s hs).1 (hinv s hs).2).1,
      (bnd_to_cls (hinv s hs).1 (hinv s hs).2).2, (hinv s hs).2⟩
  apply bnd_smAt_ok (fun s hs => (hc s hs).1)
  match cs, hc, hbal with
  | [], _, _ => decide
  | [s], hc, _ =>
    obtain ⟨-, c, -⟩ := hc s (by simp)
    have := bnd_cls_two c E1 E2 (by omega)
    simp [ddOf_one]; omega
  | [s₁, s₂], hc, _ =>
    obtain ⟨-, c1, -⟩ := hc s₁ (by simp)
    obtain ⟨-, c2, -⟩ := hc s₂ (by simp)
    have t1 := bnd_cls_two c1 E1 E2 (by omega)
    have t2 := bnd_cls_two c2 E1 E2 (by omega)
    simp only [List.map_cons, List.map_nil, ddOf_two]
    exact bnd_dd2 t1.2.2.1 t2.2.2.1 (by omega) (by omega)
  | [s₁, s₂, s₃], hc, hbal =>
    obtain ⟨-, c1, y1⟩ := hc s₁ (by simp)
    obtain ⟨-, c2, y2⟩ := hc s₂ (by simp)
    obtain ⟨-, c3, y3⟩ := hc s₃ (by simp)
    have := hbal (by simp)
    simp only [lsum, List.map_cons, List.map_nil] at this
    exact bnd_root3 hM e1 e2 e12 c1 c2 c3 y1 y2 y3 (by omega)
  | [s₁, s₂, s₃, s₄], hc, hbal =>
    obtain ⟨-, c1, y1⟩ := hc s₁ (by simp)
    obtain ⟨-, c2, y2⟩ := hc s₂ (by simp)
    obtain ⟨-, c3, y3⟩ := hc s₃ (by simp)
    obtain ⟨-, c4, y4⟩ := hc s₄ (by simp)
    have := hbal (by simp)
    simp only [lsum, List.map_cons, List.map_nil] at this
    have t1 := bnd_cls_two c1 E1 E2 (by omega)
    have t2 := bnd_cls_two c2 E1 E2 (by omega)
    have t3 := bnd_cls_two c3 E1 E2 (by omega)
    have t4 := bnd_cls_two c4 E1 E2 (by omega)
    simp only [List.map_cons, List.map_nil, ddOf_four]
    rcases t1 with ⟨g1, ⟨a1, b1⟩ | h1, -⟩ <;> rcases t2 with ⟨g2, ⟨a2, b2⟩ | h2, -⟩ <;>
      rcases t3 with ⟨g3, ⟨a3, b3⟩ | h3, -⟩ <;> rcases t4 with ⟨g4, ⟨a4, b4⟩ | h4, -⟩ <;>
      first
      | omega
      | (rw [a1, b1, a2, b2, a3, b3, a4, b4]; decide)
  | s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: rest, hc, hbal =>
    exfalso
    have := hbal (by simp)
    have t : ∀ s ∈ s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: rest, 2 * ((M : Int) - s.y) ≤ M + 2 :=
      fun s hs => (bnd_cls_two (hc s hs).2.1 E1 E2 (by omega)).1
    have t1 := t s₁ (by simp)
    have t2 := t s₂ (by simp)
    have t3 := t s₃ (by simp)
    have t4 := t s₄ (by simp)
    have t5 := t s₅ (by simp)
    simp only [lsum, List.map_cons] at this
    omega

end Search
end Catalogue
end N2
