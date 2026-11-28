import Targets.HiggslessChains
import N2Classification.Higgsless.Cover.ChSp3

/-!
# Branch `ub-chains` (`ch_`): literals of `fb_hSpRest`

`fb_hSpRest` (`Targets/HiggslessFinB.lean`, 79 literals) is reduced to `ch_hSpRest`
(51 literals) by `ch_sp_wit` (`Cover/ChSp*.lean`), which places
`F000`, `F001`, `F002`, `F003`, `F004`, `F005`, `F006`, `F007`, `F008`, `F009`, `F010`, `F011`, `F012`, `F013`, `F015`, `F018`, `F019`, `F020`, `F021`, `F023`, `F024`, `F027`, `F028`, `F030`, `F031`, `F032`, `F036`, `F037`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- The literals placed here. -/
def chSpCov : List Skeleton := [fbSp 0, fbSp 1, fbSp 2, fbSp 3, fbSp 4, fbSp 5, fbSp 6, fbSp 7, fbSp 8, fbSp 9, fbSp 10, fbSp 11, fbSp 12, fbSp 13, fbSp 15, fbSp 18, fbSp 19, fbSp 20, fbSp 21, fbSp 23, fbSp 24, fbSp 27, fbSp 28, fbSp 30, fbSp 31, fbSp 32, fbSp 36, fbSp 37]

theorem ch_sp_wit {s : Skeleton} (hs : s ∈ chSpCov) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes s fs c) :
    HasHiggsWitness fs c := by
  simp only [chSpCov, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chS000_wit hfs hff hU hR
  · exact chS001_wit hfs hff hU hR
  · exact chS002_wit hfs hff hU hR
  · exact chS003_wit hfs hff hU hR
  · exact chS004_wit hfs hff hU hR
  · exact chS005_wit hfs hff hU hR
  · exact chS006_wit hfs hff hU hR
  · exact chS007_wit hfs hff hU hR
  · exact chS008_wit hfs hff hU hR
  · exact chS009_wit hfs hff hU hR
  · exact chS010_wit hfs hff hU hR
  · exact chS011_wit hfs hff hU hR
  · exact chS012_wit hfs hff hU hR
  · exact chS013_wit hfs hff hU hR
  · exact chS015_wit hfs hff hU hR
  · exact chS018_wit hfs hff hU hR
  · exact chS019_wit hfs hff hU hR
  · exact chS020_wit hfs hff hU hR
  · exact chS021_wit hfs hff hU hR
  · exact chS023_wit hfs hff hU hR
  · exact chS024_wit hfs hff hU hR
  · exact chS027_wit hfs hff hU hR
  · exact chS028_wit hfs hff hU hR
  · exact chS030_wit hfs hff hU hR
  · exact chS031_wit hfs hff hU hR
  · exact chS032_wit hfs hff hU hR
  · exact chS036_wit hfs hff hU hR
  · exact chS037_wit hfs hff hU hR

/-- The literals of `fbSpRest` not placed here. -/
def chSpRest : List Skeleton := fbSpRest.filter fun s => !(chSpCov.contains s)

theorem ch_spRest_length : chSpRest.length = 51 := by decide +kernel

/-- **Remaining literals.** -/
def ch_hSpRest : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ s ∈ chSpRest, Realizes s fs c)

/-- **`fb_hSpRest` from the remaining literals.** -/
theorem ch_hSpRest_of (h : ch_hSpRest) : fb_hSpRest := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, s, hs, hR⟩
  by_cases hc : chSpCov.contains s = true
  · exact Or.inr (ch_sp_wit (by simpa using hc) hfs hff hU hR)
  · exact h fs c hfs hconn hpos hv hcf hff hn
      ⟨hU, s, List.mem_filter.mpr ⟨hs, by simpa using hc⟩, hR⟩

/-- **`fa_hSp` from `ch_hSpRest`.** -/
theorem ch_hSp (h : ch_hSpRest) : fa_hSp := fb_hSp_of (ch_hSpRest_of h)

end Higgsless
end N2
