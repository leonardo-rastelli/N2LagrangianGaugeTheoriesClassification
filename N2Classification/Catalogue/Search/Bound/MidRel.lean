import N2Classification.Catalogue.Search.Bound.MidMat

/-!
# Root labels `15 … 42`: the children of a non-ADE root are relevant

`bnd_mid_rel`: at a root of label `15 ≤ M ≤ 42` whose summary fails the ADE test, every child
summary is relevant (`relS`: `A(n)` with `n ≤ 9`, or `D`). An arm `A(n)` with `n ≥ 10` has
`11·(M − y) ≤ M + 2`; with it the configuration is either a `D`-type diagram or violates the
root balance.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- The class of an arm at the root (`a = M − y`), with `A(≥ 10)` separate. -/
def bnd_clsM (M : Nat) (E1 E2 : Int) (s : Sm) : Prop :=
  (s.D = 2 ∧ s.P = 1 ∧ 2 * ((M : Int) - s.y) ≤ M + E1) ∨
  (s.D = 3 ∧ s.P = 2 ∧ 3 * ((M : Int) - s.y) ≤ M + E2) ∨
  (s.D = 4 ∧ s.P = 3 ∧ 4 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 5 ∧ s.P = 4 ∧ 5 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 6 ∧ s.P = 5 ∧ 6 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 7 ∧ s.P = 6 ∧ 7 * ((M : Int) - s.y) ≤ M + E2) ∨
  (s.D = 8 ∧ s.P = 7 ∧ 8 * ((M : Int) - s.y) ≤ M + E1) ∨
  (s.D = 9 ∧ s.P = 8 ∧ 9 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 10 ∧ s.P = 9 ∧ 10 * ((M : Int) - s.y) ≤ M + 2) ∨
  (∃ n : Int, 10 ≤ n ∧ s.D = n + 1 ∧ s.P = n ∧ 11 * ((M : Int) - s.y) ≤ M + 2) ∨
  (s.D = 4 ∧ s.P = 4 ∧ (M : Int) - s.y ≤ 2)

theorem bnd_to_clsM {k : Kind} {M : Nat} {s : Sm} (h : bnd_invP k M s) (hy : s.y ≤ M) :
    s.ok = true ∧ bnd_clsM M (bnd_eps k 1) (bnd_eps k 2) s := by
  obtain ⟨hok, ⟨n, ⟨hn, -⟩, hD, hP, hE⟩ | ⟨hD, hP, hE⟩⟩ := h
  · refine ⟨hok, ?_⟩
    obtain ⟨e6, e7, -⟩ := bnd_eps_67 k
    have hle := bnd_eps_le k n
    have key : ((n : Int) + 1) * ((M : Int) - s.y) = (n : Int) * M - (n + 1) * s.y + M := by
      simp only [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ 10 ≤ n := by
      omega
    unfold bnd_clsM
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h10
    · left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; right; right; left; refine ⟨hD, hP, ?_⟩; simp at hE; omega
    · right; right; right; right; right; right; right; right; left; refine ⟨hD, hP, ?_⟩
      simp at hE; omega
    · right; right; right; right; right; right; right; right; right; left
      refine ⟨n, by omega, hD, hP, ?_⟩
      have : (11 : Int) * ((M : Int) - s.y) ≤ ((n : Int) + 1) * ((M : Int) - s.y) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  · exact ⟨hok, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨hD, hP, by omega⟩)))))))))⟩

theorem bnd_clsM_two {M : Nat} {E1 E2 : Int} {s : Sm} (h : bnd_clsM M E1 E2 s) (h1 : E1 ≤ 2)
    (h2 : E2 ≤ 2) (hM : 4 ≤ M) :
    2 * ((M : Int) - s.y) ≤ M + 2 ∧ (relS s = false → 11 * ((M : Int) - s.y) ≤ M + 2) ∧
      s.P ≤ s.D ∧ 0 < s.D := by
  unfold bnd_clsM at h
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨n, hn, a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp only [relS, a, b] <;> refine ⟨by omega, ?_, by omega, by omega⟩ <;> simp <;> omega

set_option maxHeartbeats 8000000 in
theorem bnd_mid3 {M : Nat} {E1 E2 : Int} {s₁ s₂ s₃ : Sm} (hM : 15 ≤ M) (hM' : M ≤ 42)
    (e0 : 0 ≤ E1) (e0' : 0 ≤ E2) (e12 : E1 + E2 ≤ 2)
    (c1 : bnd_clsM M E1 E2 s₁) (c2 : bnd_clsM M E1 E2 s₂) (c3 : bnd_clsM M E1 E2 s₃)
    (hy1 : s₁.y ≤ M) (hy2 : s₂.y ≤ M) (hy3 : s₃.y ≤ M) (hs : s₁.y + s₂.y + s₃.y ≤ 2 * M)
    (hbad : relS s₁ = false ∨ relS s₂ = false ∨ relS s₃ = false) :
    0 ≤ (ddOf [(s₁.D, s₁.P), (s₂.D, s₂.P), (s₃.D, s₃.P)]).1 := by
  rw [ddOf_three]
  unfold bnd_clsM at c1 c2 c3
  rcases c1 with ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ |
    ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ | ⟨n1, hn1, a1, b1, h1⟩ |
    ⟨a1, b1, h1⟩ <;>
  rcases c2 with ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ |
    ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩ | ⟨n2, hn2, a2, b2, h2⟩ |
    ⟨a2, b2, h2⟩ <;>
  rcases c3 with ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ |
    ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨a3, b3, h3⟩ | ⟨n3, hn3, a3, b3, h3⟩ |
    ⟨a3, b3, h3⟩ <;>
  simp only [relS, a1, b1, a2, b2, a3, b3] at hbad <;>
  first
  | (exfalso; revert hbad; decide)
  | omega
  | (rw [a1, b1, a2, b2, a3, b3]; simp only [Int.add_mul, Int.mul_add]; omega)
  | (exfalso; simp at hbad; omega)
  | (exfalso; rcases (show M = 15 ∨ M = 16 ∨ 17 ≤ M by omega) with rfl | rfl | _ <;> omega)

/-- **Relevance of the children of a non-ADE root.** -/
theorem bnd_mid_rel {k : Kind} {M : Nat} {cs : List Sm} (hM : 15 ≤ M) (hM' : M ≤ 42)
    (hinv : ∀ s ∈ cs, bnd_invP k M s ∧ s.y ≤ M)
    (hbal : 2 ≤ cs.length → lsum (cs.map (·.y)) ≤ 2 * M)
    (hno : (smAt true M cs).ok = false) : ∀ s ∈ cs, relS s = true := by
  obtain ⟨e6, e7, e12⟩ := bnd_eps_67 k
  have e1 := bnd_eps_nonneg k 1
  have e2 := bnd_eps_nonneg k 2
  have E1 := bnd_eps_le k 1
  have E2 := bnd_eps_le k 2
  have hc : ∀ s ∈ cs, s.ok = true ∧ bnd_clsM M (bnd_eps k 1) (bnd_eps k 2) s ∧ s.y ≤ M :=
    fun s hs => ⟨(bnd_to_clsM (hinv s hs).1 (hinv s hs).2).1,
      (bnd_to_clsM (hinv s hs).1 (hinv s hs).2).2, (hinv s hs).2⟩
  intro s0 hs0
  rcases Bool.eq_false_or_eq_true (relS s0) with hr0 | hr
  · exact hr0
  have hok : (smAt true M cs).ok = true := by
    apply bnd_smAt_ok (fun s hs => (hc s hs).1)
    match cs, hc, hbal, hs0 with
    | [], _, _, hs0 => simp at hs0
    | [s], hc, _, _ =>
      obtain ⟨-, c, -⟩ := hc s (by simp)
      have := bnd_clsM_two c E1 E2 (by omega)
      simp [ddOf_one]; omega
    | [s₁, s₂], hc, _, _ =>
      obtain ⟨-, c1, -⟩ := hc s₁ (by simp)
      obtain ⟨-, c2, -⟩ := hc s₂ (by simp)
      have t1 := bnd_clsM_two c1 E1 E2 (by omega)
      have t2 := bnd_clsM_two c2 E1 E2 (by omega)
      simp only [List.map_cons, List.map_nil, ddOf_two]
      exact bnd_dd2 t1.2.2.1 t2.2.2.1 (by omega) (by omega)
    | [s₁, s₂, s₃], hc, hbal, hs0 =>
      obtain ⟨-, c1, y1⟩ := hc s₁ (by simp)
      obtain ⟨-, c2, y2⟩ := hc s₂ (by simp)
      obtain ⟨-, c3, y3⟩ := hc s₃ (by simp)
      have := hbal (by simp)
      simp only [lsum, List.map_cons, List.map_nil] at this
      have hbad : relS s₁ = false ∨ relS s₂ = false ∨ relS s₃ = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
        rcases hs0 with rfl | rfl | rfl
        · exact .inl hr
        · exact .inr (.inl hr)
        · exact .inr (.inr hr)
      exact bnd_mid3 hM hM' e1 e2 e12 c1 c2 c3 y1 y2 y3 (by omega) hbad
    | [s₁, s₂, s₃, s₄], hc, hbal, hs0 =>
      exfalso
      have := hbal (by simp)
      simp only [lsum, List.map_cons, List.map_nil] at this
      have t1 := bnd_clsM_two (hc s₁ (by simp)).2.1 E1 E2 (by omega)
      have t2 := bnd_clsM_two (hc s₂ (by simp)).2.1 E1 E2 (by omega)
      have t3 := bnd_clsM_two (hc s₃ (by simp)).2.1 E1 E2 (by omega)
      have t4 := bnd_clsM_two (hc s₄ (by simp)).2.1 E1 E2 (by omega)
      have t0 := (bnd_clsM_two (hc s0 hs0).2.1 E1 E2 (by omega)).2.1 hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl | rfl | rfl <;> omega
    | s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: rest, hc, hbal, _ =>
      exfalso
      have := hbal (by simp)
      have t : ∀ s ∈ s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: rest, 2 * ((M : Int) - s.y) ≤ M + 2 :=
        fun s hs => (bnd_clsM_two (hc s hs).2.1 E1 E2 (by omega)).1
      have t1 := t s₁ (by simp)
      have t2 := t s₂ (by simp)
      have t3 := t s₃ (by simp)
      have t4 := t s₄ (by simp)
      have t5 := t s₅ (by simp)
      simp only [lsum, List.map_cons] at this
      omega
  rw [hok] at hno; exact absurd hno (by decide)

end Search
end Catalogue
end N2
