import N2Classification.Higgsless.Cover.So4Pat

/-!
# Helpers for the remaining open `Ẽ` members (`eo_`)

`eo_sn7m`: `SnOK4` for a mixed `SO(7)` node (vector and spinor copies) of an `LPat4`
(the `LPat4` analogue of `tk_sn7m`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem eo_sn7m {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ) {std : Nat → Bool} {a b : Nat}
    (ha : L.ρ' a = .soV 7) (hb : L.ρ' b = .so7S) (hda : Γ.dim a = 7) (hdb : Γ.dim b = 8)
    (h : ([a, b] : List Nat) ≠ [] ∧ [a, b].Nodup ∧ (∀ v ∈ [a, b], v < L.nV) ∧
      (∀ v < L.nV, v ∈ [a, b] ↔ (L.real v = true ∧ std v = false ∧ L.τ' v = L.τ' a)) ∧
      (∀ f ∈ kindFacs (kindAt s (L.τ' a)), ng f ≤ 49)) :
    L.SnOK4 std ⟨[a, b], 49, ex_spin7mGen⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl
  · show match roleM (L.ρ' a) with | some M => _ | none => False
    rw [ha]; show ∀ A < 49, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
    rw [hda]; exact tk_spin7m_vec
  · show match roleM (L.ρ' b) with | some M => _ | none => False
    rw [hb]; show ∀ A < 49, ∀ r < Γ.dim b, ∀ t < Γ.dim b, _ = _
    rw [hdb]; exact tk_spin7m_spin

end N2.HU
