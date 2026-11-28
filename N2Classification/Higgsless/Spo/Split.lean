import N2Classification.Higgsless.Spo.Count

/-!
# The flavor-free sporadic skeleta split by the count test (`spo_`)

`spoGT`: the 59 skeleta of `ffSporadic` whose every flavor-free realisation has `n_h > n_v`
(`spo_gtB`, `Spo/Count.lean`); `spoLE`: the other 69, each with a unique flavor-free fill and
`n_h ≤ n_v` (`scripts/higgsless_sporadic/census.py`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- The flavor-free sporadic skeleta not excluded by the count. -/
def spoLE : List Skeleton := ffSporadic.filter fun s => !spo_gtB s

theorem spoLE_length : spoLE.length = 69 := by decide +kernel

/-- **Every flavor-free sporadic member with `n_h ≤ n_v` realises a skeleton of `spoLE`.** -/
theorem spo_le_of {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hn : NoMoreHypers fs c) (h : FFSporadic fs c) :
    ∃ s ∈ spoLE, Realizes s fs c := by
  obtain ⟨s, hs, hR⟩ := h
  refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, hR⟩
  cases hg : spo_gtB s
  · rfl
  · exact absurd hn (spo_not_hl hfs hR hff hg)

end Higgsless
end N2
