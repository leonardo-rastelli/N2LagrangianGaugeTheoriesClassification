import Targets.HiggslessMech
import N2Classification.Higgsless.Affine.Etilde

/-!
# Branch `ub-affine` (`aff_`)

* **`aff_adeH_etIrr`: `adeH_etOpen → adeH_etIrr`**, and with `adeH_etOpen_of_LE`,
  **`aff_adeH_etIrr_LE : adeH_etOpenLE → adeH_etIrr`**. The combinatorial hypothesis
  `adeH_etIso` (a Python enumeration with `M ≤ 44`) is no longer used: the route is restated as a
  proved label bound plus a verified kernel search (`Higgsless/Affine/`):
  - `aff_irreg`: an irregular vertex `a₀` has clean label `≤ max (2δ − 1) 5`;
  - `aff_vertex_lab`: `∑_{b ∼ a} (Y_b + 1) ≤ 2Y_a + 4` at every vertex (node equations, role
    table); with `Y ≥ 2` this bounds every label (`affBnd_*`, `omega`; at most `65`, at the
    `Ẽ₈` centre for `a₀` the far leaf), for every rank;
  - `aff_run_complete`: the growth search `affRun` finds the configuration of the skeleton;
  - `affChk_*` (24 `decide +kernel` checks, ≈ 5 min): every irregular flavor-free configuration
    found has `n_h > n_v` (`mecGT`), or is isomorphic (`aff_skB`, after `B₂ → C₂`,
    `aff_realizes_b2c2`) to a member of `etIrrSk` (witness), of `etOpenSk`, or to `skDual1 3`;
  - `aff_skmap`: the skeleton is isomorphic to the canonical skeleton of its configuration.
  The search finds exactly the 36 irregular members of `members.json` and the dual frame (and
  three `B₂`-kind copies), so the Python list was complete.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU Quiver

/-- **`adeH_etIrr` from the open members** (no enumeration hypothesis). -/
theorem aff_adeH_etIrr (hO : adeH_etOpen) : adeH_etIrr := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, hd, s, P, vs, hP, hb, hf, hiso, hR, hreg⟩
  obtain ⟨D⟩ := realData_of hR
  have hT : IsTreeADE P := by
    rcases hP with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hrng : ∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m := by
    rcases hP with rfl | rfl | rfl <;> exact tri_rng _ _ _ _
  obtain ⟨C, hC⟩ := treeCtx_of hiso hf (tree_simple hT).1 (tree_simple hT).2 hrng
  subst hC
  rcases C.aff_etilde_out D hfs hff hb hf hR hP hreg with ⟨T, hT', hgt⟩ | ⟨t, ht, hRt⟩ |
    ⟨t, ht, hRt⟩ | hdual
  · exact absurd hn (mec_not_nmh_of hgt hfs hff hT')
  · exact Or.inr (etIrr_wit t ht hfs hff hU hRt)
  · exact hO fs c hfs hconn hpos hv hc hff hn ⟨hU, t, ht, hRt⟩
  · exact absurd (Or.inl ⟨3, by omega, Nat.le_refl _, hdual⟩) hd

/-- **`adeH_etIrr` from its 6 open members with `n_h ≤ n_v`** (`adeH_etOpenLE`). -/
theorem aff_adeH_etIrr_LE (hO : adeH_etOpenLE) : adeH_etIrr :=
  aff_adeH_etIrr (adeH_etOpen_of_LE hO)

/-- **Uniform `Ẽ₆, Ẽ₇, Ẽ₈`** from the 6 open members (dual frames on the list). -/
theorem aff_adeH_etilde (hO : adeH_etOpenLE) : adeH_etilde := ade_etilde (aff_adeH_etIrr_LE hO)

end Higgsless
end N2
