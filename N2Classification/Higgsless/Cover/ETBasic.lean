import N2Classification.Higgsless.Cover.TrunkEnds

/-!
# Helpers for the irregular `Ẽ` / mixed-`SO(7)` `D̃` witnesses (`et_`)

* `LPat.uni_of_D4Uniform`: under `D4Uniform`, an `LPat` is locally uniform (any number of pattern
  edges at an `SO(8)` node).
* `et_member`: an `LPat` on a skeleton `t` plus an `ExWitness` whose special nodes are placed
  correctly gives a Higgs witness for every flavor-free `D4Uniform` realisation of `t`.
* `et_sn7s`, `et_sng2`: `SnOK` for a pure-spinor `SO(7)` node and for a `G₂` node.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

namespace LPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : LPat s Γ)
  (D : RealData s fs c)

/-- **`D4Uniform` gives local uniformity** (leaf version of `TrkPat.uni_of_D4Uniform`). -/
theorem uni_of_D4Uniform (hfs : ∀ f ∈ fs, f.Adm) (hU : D4Uniform fs c) : P.Uni D := by
  intro e he e' he' hr hr' v hv hv' h4
  have hlt : D.φ (P.τ v) < fs.length := D.φ_lt (P.nlt v (P.end_lt he hv) (P.end_real he hr hv))
  exact hU _ hlt h4 _ (D.mem_c_of_flat (D.hyp_mem_flat (P.elt e he hr) (P.eh e he hr)))
    _ (D.mem_c_of_flat (D.hyp_mem_flat (P.elt e' he' hr') (P.eh e' he' hr')))
    (P.at_end D hfs he hr hv).1 (P.at_end D hfs he' hr' hv').1

end LPat

/-- **Member witness**: an `ExWitness` placed by an `LPat` on `t`. -/
theorem et_member {t : Skeleton} {Γ : OSQ} (P : LPat t Γ) {std : Nat → Bool} {sns : List SNode}
    (W : ExWitness Γ std sns) (hsn : ∀ sn ∈ sns, P.SnOK std sn)
    (hcov : ∀ v < P.nV, P.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact P.exWitness D hfs hff hD (P.uni_of_D4Uniform D hfs hU) W hsn hcov

theorem et_spin7s_spin : ∀ A < 49, ∀ r < 8, ∀ t < 8, ex_spin7sGen 0 A r t = spin7M.gen A r t := by
  decide +kernel

theorem et_sn7s {s : Skeleton} {Γ : OSQ} (P : LPat s Γ) {std : Nat → Bool} {a : Nat}
    (ha : P.ρ a = .so7S) (hda : Γ.dim a = 8)
    (h : ([a] : List Nat) ≠ [] ∧ [a].Nodup ∧ (∀ v ∈ [a], v < P.nV) ∧
      (∀ v < P.nV, v ∈ [a] ↔ (P.virt v = false ∧ std v = false ∧ P.τ v = P.τ a)) ∧
      (∀ f ∈ kindFacs (kindAt s (P.τ a)), ng f ≤ 49)) :
    P.SnOK std ⟨[a], 49, ex_spin7sGen⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst this
  show match roleM (P.ρ a) with | some M => _ | none => False
  rw [ha]; show ∀ A < 49, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
  rw [hda]; exact et_spin7s_spin

theorem et_sng2 {s : Skeleton} {Γ : OSQ} (P : LPat s Γ) {std : Nat → Bool} {a : Nat}
    (ha : P.ρ a = .g2F) (hda : Γ.dim a = 7)
    (h : ([a] : List Nat) ≠ [] ∧ [a].Nodup ∧ (∀ v ∈ [a], v < P.nV) ∧
      (∀ v < P.nV, v ∈ [a] ↔ (P.virt v = false ∧ std v = false ∧ P.τ v = P.τ a)) ∧
      (∀ f ∈ kindFacs (kindAt s (P.τ a)), ng f ≤ 49)) :
    P.SnOK std ⟨[a], 49, ex_g2Gen⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  intro i hi
  have : i = 0 := by simp at hi; omega
  subst this
  show match roleM (P.ρ a) with | some M => _ | none => False
  rw [ha]; show ∀ A < 49, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
  rw [hda]; exact tk_g2gen

end N2.HU
