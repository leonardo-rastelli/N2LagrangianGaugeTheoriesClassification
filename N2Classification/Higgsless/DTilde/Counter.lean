import N2Classification.Higgsless.Cover.NhCount
import N2Classification.Higgsless.Cover.ADEDtilde
import N2Classification.Catalogue.Iso

/-!
# A mixed-`SO(7)` `D̃` skeleton outside the `hl-etirr` list (`dtl_`)

`dtl_cex` is the flavor-free `D̃₁₈` skeleton (plateau `c = 8`, `SO(10) – USp(8)`)

  `[SU(2)_S, SU(2)_S] SO(7) – USp(6) – SO(9) – USp(8)+½□ – (SO(10) – USp(8))⁴ ⋯`
  `⋯ – USp(8)+½□ – SO(9) – USp(6) – SO(7) [SU(2)_S, SU(2)_S]`

(precisely: path `0 … 14`, leaves `15, 16` at `0` and `17, 18` at `14`; the two `USp(8)` at the
bends carry `½𝟖`).  Both `SO(7)` act through `7` on the path and `8_s` on their `SU(2)` leaves,
so `ade_NoMixB3` fails.  It passes `budgetOK` and `ffB`, its effective graph is `dtilde 14`, and
its skeleton count is `n_h = n_v = 528` (`mecGT = false`, so `NoMoreHypers` does not exclude it).

It has an `SO(10)` node, and no skeleton of `dtB3Sk0 ++ dtOpenSk` and no trunk
`trunk (tkX A) B L` (`A ∈ usp6Ends`, `B ∈ dtMixEnds`) has one; since `SkMap` preserves kinds,
**`dtl_cex` is a counterexample to `adeH_dtIso`** as soon as it has a realisation
(`dtl_dtIso_false`, `Targets/HiggslessDtilde.lean`).  The same holds for the whole two-parameter
family (plateau `SO(c+2) – USp(c)`, `c = 8, 10, 12, …`, any length; `scripts/higgsless_dtilde/`).
Numerically (Kempf–Ness on the full Lagrangian, `scripts/higgsless_dtilde/hk_c8.py`) `dtl_cex`
**has** a Higgs branch.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The counterexample skeleton. -/
def dtl_cex : Skeleton :=
  ⟨[⟨.fac (.B 3), 5, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 4), 7, 0⟩, ⟨.fac (.C 4), 8, 1⟩,
    ⟨.fac (.D 5), 8, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 5), 8, 0⟩, ⟨.fac (.C 4), 8, 0⟩,
    ⟨.fac (.D 5), 8, 0⟩, ⟨.fac (.C 4), 8, 0⟩, ⟨.fac (.D 5), 8, 0⟩, ⟨.fac (.C 4), 8, 1⟩,
    ⟨.fac (.B 4), 7, 0⟩, ⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 5, 0⟩,
    ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨2, 1, .V, .F, true⟩, ⟨2, 3, .V, .F, true⟩, ⟨4, 3, .V, .F, true⟩,
    ⟨4, 5, .V, .F, true⟩, ⟨6, 5, .V, .F, true⟩, ⟨6, 7, .V, .F, true⟩, ⟨8, 7, .V, .F, true⟩,
    ⟨8, 9, .V, .F, true⟩, ⟨10, 9, .V, .F, true⟩, ⟨10, 11, .V, .F, true⟩, ⟨12, 11, .V, .F, true⟩,
    ⟨12, 13, .V, .F, true⟩, ⟨14, 13, .V, .F, true⟩,
    ⟨0, 15, .S, .F, true⟩, ⟨0, 16, .S, .F, true⟩, ⟨14, 17, .S, .F, true⟩, ⟨14, 18, .S, .F, true⟩]⟩

theorem dtl_cex_ok : budgetOK dtl_cex = true ∧ ffB dtl_cex = true := by decide +kernel

/-- `n_h = n_v = 528` at the skeleton level. -/
theorem dtl_cex_count : mecNH2 dtl_cex = 1056 ∧ mecNV dtl_cex = 528 := by decide +kernel

theorem dtl_cex_le : mecGT dtl_cex = false := by
  unfold mecGT; rw [dtl_cex_count.1, dtl_cex_count.2]; decide

/-- The effective graph is `D̃₁₈ = dtilde 14` on the identity numbering. -/
theorem dtl_cex_shape : EffShape dtl_cex (dtilde (13 + 1)) := by
  refine ⟨List.range 19, ?_⟩
  unfold IsoTo
  refine ⟨rfl, List.nodup_range, fun v hv => List.mem_range.mp hv,
    fun j hj => List.mem_range.mpr hj, ?_⟩
  have key : ∀ a < 19, ∀ b < 19, effAdj dtl_cex ((List.range 19).getD a 0)
      ((List.range 19).getD b 0) = (dtilde 14).adj a b := by decide +kernel
  intro a b ha hb
  exact key a ha b hb

/-- The `SO(7)` node `0` is mixed (`7` towards `USp(6)`, `8_s` towards an `SU(2)`). -/
theorem dtl_cex_mix : ¬ ade_NoMixB3 dtl_cex := by
  intro h
  have := h 0 0 14 (by decide) (by decide) (Or.inl rfl) (Or.inl rfl) rfl
  exact absurd this (by decide)

/-! ## No listed skeleton has an `SO(10)` -/

/-- No node of kind `SO(10)`. -/
def dtl_noD5 (t : Skeleton) : Prop := ∀ n ∈ t.nodes, n.k ≠ .fac (.D 5)

theorem dtl_kindAt_ne {t : Skeleton} (h : dtl_noD5 t) (j : Nat) : kindAt t j ≠ .fac (.D 5) := by
  unfold kindAt
  by_cases hj : j < t.nodes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

/-- A skeleton without `SO(10)` is not the image of `dtl_cex`. -/
theorem dtl_cex_noMap {t : Skeleton} (h : dtl_noD5 t) {σ τ : Nat → Nat} {fl : Edge → Bool} :
    ¬ N2.Catalogue.SkMap dtl_cex t σ τ fl := by
  intro m
  have := m.kind 4 (by decide)
  exact dtl_kindAt_ne h _ (this.trans rfl)

theorem dtl_noD5_lists : ∀ t ∈ dtB3Sk0 ++ dtOpenSk, dtl_noD5 t := by
  intro t ht
  unfold dtl_noD5
  simp only [dtB3Sk0, dtOpenSk, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

theorem dtl_noD5_ends : ∀ A ∈ usp6Ends, dtl_noD5 A := by
  unfold dtl_noD5; decide +kernel

theorem dtl_noD5_mix : ∀ B ∈ dtMixEnds, dtl_noD5 B := by
  unfold dtl_noD5 dtMixEnds tkU6 tkU7 tkU28 tkU29; decide +kernel

theorem dtl_noD5_trunk {A B : Skeleton} (hA : dtl_noD5 A) (hB : dtl_noD5 B) (L : Nat) :
    dtl_noD5 (trunk (tkX A) B L) := by
  intro n hn
  simp only [trunk, tkX, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hn
  rcases hn with ((rfl | hn) | ⟨j, -, rfl⟩) | hn
  · decide
  · exact hA n hn
  · split <;> decide
  · exact hB n hn

end N2.HU
