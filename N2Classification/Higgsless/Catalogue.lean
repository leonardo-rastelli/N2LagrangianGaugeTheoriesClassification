import N2Classification.Higgsless.Cycles
import N2Classification.Higgsless.TreeADE
import N2Classification.Higgsless.Single
import N2Classification.Catalogue.Sound

/-!
# The flavor-free catalogue

`InFFCatalogue fs c`: `c` is flavor-free and `(fs, c)` is in one of the flavor-free families
* `FFSingle`  — `USp(4)` (or `SO(5)`) with `½ 16` (`Single.lean`);
* `FFRare`    — R1, `SU(3) × SU(2)` with `½(8,2)`;
* `InSU2World` — the `SU(2)` world (no restriction beyond `FlavorFree`; see `docs/HIGGSLESS.md`:
  these are the `A₁` class S theories of closed genus `g ≥ 3` surfaces);
* `FFCycle`   — `SO(2n+2) – USp(2n)` loops of length `≥ 4`, the `SO(8) × USp(6)` double edge with
  two different `8`s, alternating `SO(6) – USp(4)` mixed loops;
* `FFADE`     — `InADE` skeleta with half edges only and flavor-free residuals;
* `FFTrunk`   — trunks with flavor-free ends (3 exotic `SO(8)` ends; 3 `SO(8)`, 19 `USp(6)` ends);
* `FFSporadic` — 128 of the 265 sporadic skeleta.

`ff_families`: catalogue + flavor-free ⇒ flavor-free families; `ffFamilies_inCatalogue`: the
converse inclusion. With `catalogue_iff` (`Targets/Catalog.lean`) this gives `flavorFree_iff`
(`Targets/Higgsless.lean`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- The flavor-free families. -/
def InFFFamilies (fs : List Factor) (c : List SHyper) : Prop :=
  FFSingle fs c ∨ FFRare fs c ∨ InSU2World fs c ∨ FFCycle fs c ∨ FFADE fs c ∨ FFTrunk fs c ∨
    FFSporadic fs c

/-- **The flavor-free catalogue.** -/
def InFFCatalogue (fs : List Factor) (c : List SHyper) : Prop :=
  FlavorFree fs c ∧ InFFFamilies fs c

/-- **The Higgsless candidates at the counting level**: flavor-free and `n_h ≤ n_v`. -/
def InHLCandidates (fs : List Factor) (c : List SHyper) : Prop :=
  InFFCatalogue fs c ∧ NoMoreHypers fs c

theorem ffFamilies_inCatalogue {fs : List Factor} {c : List SHyper} (h : InFFFamilies fs c) :
    InCatalogue fs c := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h.inSingle
  · exact Or.inr (Or.inl h.rare)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.inCycle)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.inADE))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.inTrunk)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.inSporadic)))))

/-- **A flavor-free member of the catalogue is in a flavor-free family.** -/
theorem ff_families {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (h : InCatalogue fs c) (hff : FlavorFree fs c) : InFFFamilies fs c := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl (ff_single hfs h hff)
  · exact Or.inr (Or.inl (ff_rare h hff))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (ff_cycle hfs h hff))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ff_ade hfs h hff)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ff_trunk hfs h hff))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ff_sporadic hfs h hff))))))

/-- Catalogue + flavor-free ⇔ flavor-free catalogue. -/
theorem catalogue_ff_iff {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) :
    (InCatalogue fs c ∧ FlavorFree fs c) ↔ InFFCatalogue fs c :=
  ⟨fun ⟨h, hff⟩ => ⟨hff, ff_families hfs h hff⟩, fun ⟨hff, h⟩ => ⟨ffFamilies_inCatalogue h, hff⟩⟩

/-! ## `n_h ≤ n_v` on the explicit finite families -/

theorem ffSingle_hl {fs : List Factor} {c : List SHyper} (h : FFSingle fs c) :
    NoMoreHypers fs c := by
  obtain ⟨hf | hf, rfl⟩ := h <;> subst hf <;> decide +kernel

theorem nH2_perm (fs : List Factor) {c c' : List SHyper} (h : c.Perm c') : nH2 fs c = nH2 fs c' :=
  lsum_perm (h.map _)

theorem rare_hl_check : ∀ p ∈ rareList.take 2, NoMoreHypers p.1 p.2 := by decide +kernel

theorem ffRare_hl {fs : List Factor} {c : List SHyper} (h : FFRare fs c) :
    NoMoreHypers fs c := by
  obtain ⟨p, hp, rfl, hc⟩ := h
  unfold NoMoreHypers; rw [nH2_perm _ hc]; exact rare_hl_check p hp

end Higgsless
end N2
