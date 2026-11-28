import N2Classification.Higgsless.Classify.ETgt
import N2Classification.Higgsless.Cover.FinIrrStar

/-!
# The `D̃` placements on `clDt0, clDt1, clDt2` (`cl_`)

* `clDt0 = USp(10)+½□[SO(7), SO(8)[SU(2)], SO(8)[SU(2)]]`: a `D̃₄` star at the centre
  (`FaStar`, the `½□` is the fourth leg);
* `clDt1 = USp(26)[SO(15), SO(19)[USp(8)+½□], SO(22)[USp(14)+½□[SO(9)]]]` and
  `clDt2 = USp(22)[SO(13), SO(16)[USp(6)], SO(19)[USp(12)+½□[SO(8)]]]`: a `D̃₆` chain
  `USp – SO – USp` with the residual `½□` as the fourth leaf (`FirDt _ false 2`).

All fields are checked by `decide` on the literals.  `cl_dt_wit`: a realisation of one of them
under `D4Uniform` has a Higgs witness (`fir_dt_witness'`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

instance cl_edgeOK_dec (s : Skeleton) (E : Edge) (fwd : Bool) (i j : Nat) (ρi ρj : Role) :
    Decidable (EdgeOK s E fwd i j ρi ρj) := by
  unfold EdgeOK; infer_instance

def clDt0S : FaStar clDt0 where
  i := 0
  n := 5
  k j := [0, 1, 3].getD j 0
  hi := by decide
  hkC := rfl
  hn := by decide
  hk := by decide
  hh := by decide
  hinc := by decide
  hdist := by decide
  hleaf := by decide

def clDt1F : FirDt clDt1 false 2 where
  nd v := [0, 4, 5, 1, 2, 6, 0].getD v 0
  virt v := v == 6
  sk e := [0, 1, 5, 0, 3, 4].getD e 0
  fw e := [false, false, false, false, true, true].getD e false
  ρ v := [Role.uspF 13, .soV 22, .uspF 7, .soV 15, .soV 19, .soV 9, .uspF 7].getD v (.uspF 1)
  vleaf := by decide
  node := by decide
  ndinj := by decide
  sd := by decide
  edge := by decide
  leaf := by decide
  vone := by decide

def clDt2F : FirDt clDt2 false 2 where
  nd v := [0, 4, 5, 1, 2, 6, 0].getD v 0
  virt v := v == 6
  sk e := [0, 1, 5, 0, 3, 4].getD e 0
  fw e := [false, false, false, false, true, true].getD e false
  ρ v := [Role.uspF 11, .soV 19, .uspF 6, .soV 13, .soV 16, .soV 8, .uspF 6].getD v (.uspF 1)
  vleaf := by decide
  node := by decide
  ndinj := by decide
  sd := by decide
  edge := by decide
  leaf := by decide
  vone := by decide

/-- **The three small `D̃` skeleta have a Higgs witness** in every realisation: no path vertex is
an `SO(8)` (the `SO(8)`s of `clDt0`, `clDt2` are leaves). -/
theorem cl_dt_wit0 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) {t : Skeleton}
    (ht : t = clDt0 ∨ t = clDt1 ∨ t = clDt2) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  rcases ht with rfl | rfl | rfl
  · let F := (FaStar.toDt (T := clDt0S) D hfs hff).toPl
    refine fir_dt_witness' F hfs hff D hD (F.uni_dtNoD4 D ?_)
    intro v hv
    have hv0 : v = 0 := by omega
    subst hv0
    show kindAt clDt0 (clDt0S.nd 0) ≠ .fac (.D 4)
    decide
  · exact fir_dt_witness' clDt1F.toPl hfs hff D hD (clDt1F.toPl.uni_dtNoD4 D (by decide))
  · exact fir_dt_witness' clDt2F.toPl hfs hff D hD (clDt2F.toPl.uni_dtNoD4 D (by decide))

/-- **The three small `D̃` skeleta have a Higgs witness.** -/
theorem cl_dt_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) {t : Skeleton}
    (ht : t = clDt0 ∨ t = clDt1 ∨ t = clDt2) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  rcases ht with rfl | rfl | rfl
  · let F := (FaStar.toDt (T := clDt0S) D hfs hff).toPl
    exact fir_dt_witness' F hfs hff D hD (F.uni_of D hU)
  · exact fir_dt_witness' clDt1F.toPl hfs hff D hD (clDt1F.toPl.uni_of D hU)
  · exact fir_dt_witness' clDt2F.toPl hfs hff D hD (clDt2F.toPl.uni_of D hU)

end N2.HU
