import N2Classification.ExceptionalData
import N2Classification.Matter

/-!
# Conformal N=2 gauge theories with exceptional gauge group

For each exceptional `𝔤` we give a `Certificate` and check it in the kernel.
`Certificate.classify` then yields the classification theorem.
-/

namespace N2

/-- Certificate for $G2$. Canonical admissible irreps (Dynkin labels):
  * `(0, 1): dim 14, r, l=8`
  * `(1, 0): dim 7, r, l=2`
-/
def certG2 : Certificate where
  K := [2, 2]
  irreps := [[0, 1], [1, 0]]
  adm := [[0, 1], [1, 0]]
  sols := [[0, 4], [1, 0]]
  T := 80640
  Wl := [80640, 20160]

theorem validG2 : G2.Valid = true := by decide +kernel
theorem rootsValidG2 : G2.RootsValid = true := by decide +kernel

theorem certG2_check : certG2.check G2 = true := by decide +kernel

theorem classification_G2 (c : List Hyper) (hv : ∀ h ∈ c, G2.HyperValid h) :
    G2.Conformal c ↔
      (∀ h ∈ c, h.w ∈ [[0, 1], [1, 0]]) ∧
      [[0, 1], [1, 0]].map (G2.mult c) ∈ [[0, 4], [1, 0]] :=
  Certificate.classify certG2_check c hv

/-- Certificate for $F4$. Canonical admissible irreps (Dynkin labels):
  * `(0, 0, 0, 1): dim 26, r, l=6`
  * `(1, 0, 0, 0): dim 52, r, l=18`
-/
def certF4 : Certificate where
  K := [2, 1, 1, 2]
  irreps := [[0, 0, 0, 1], [1, 0, 0, 0]]
  adm := [[0, 0, 0, 1], [1, 0, 0, 0]]
  sols := [[0, 1], [3, 0]]
  T := 90386452316160000
  Wl := [30128817438720000, 90386452316160000]

theorem validF4 : F4.Valid = true := by decide +kernel
theorem rootsValidF4 : F4.RootsValid = true := by decide +kernel

theorem certF4_check : certF4.check F4 = true := by decide +kernel

theorem classification_F4 (c : List Hyper) (hv : ∀ h ∈ c, F4.HyperValid h) :
    F4.Conformal c ↔
      (∀ h ∈ c, h.w ∈ [[0, 0, 0, 1], [1, 0, 0, 0]]) ∧
      [[0, 0, 0, 1], [1, 0, 0, 0]].map (F4.mult c) ∈ [[0, 1], [3, 0]] :=
  Certificate.classify certF4_check c hv

/-- Certificate for $E6$. Canonical admissible irreps (Dynkin labels):
  * `(0, 0, 0, 0, 0, 1): dim 27, c, l=6`
  * `(0, 1, 0, 0, 0, 0): dim 78, r, l=24`
-/
def certE6 : Certificate where
  K := [2, 2, 1, 1, 1, 2]
  irreps := [[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
  adm := [[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]]
  sols := [[0, 1], [4, 0]]
  T := 262395486531905126400000
  Wl := [65598871632976281600000, 262395486531905126400000]

theorem validE6 : E6.Valid = true := by decide +kernel
theorem rootsValidE6 : E6.RootsValid = true := by decide +kernel

theorem certE6_check : certE6.check E6 = true := by decide +kernel

theorem classification_E6 (c : List Hyper) (hv : ∀ h ∈ c, E6.HyperValid h) :
    E6.Conformal c ↔
      (∀ h ∈ c, h.w ∈ [[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]) ∧
      [[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]].map (E6.mult c) ∈ [[0, 1], [4, 0]] :=
  Certificate.classify certE6_check c hv

/-- Certificate for $E7$. Canonical admissible irreps (Dynkin labels):
  * `(0, 0, 0, 0, 0, 0, 1): dim 56, p, l=12`
  * `(1, 0, 0, 0, 0, 0, 0): dim 133, r, l=36`
-/
def certE7 : Certificate where
  K := [2, 1, 1, 1, 1, 1, 2]
  irreps := [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0]]
  adm := [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0]]
  sols := [[0, 1], [6, 0]]
  T := 371615224462550228529397833991213547520000000000
  Wl := [61935870743758371421566305665202257920000000000, 371615224462550228529397833991213547520000000000]

theorem validE7 : E7.Valid = true := by decide +kernel
theorem rootsValidE7 : E7.RootsValid = true := by decide +kernel

theorem certE7_check : certE7.check E7 = true := by decide +kernel

theorem classification_E7 (c : List Hyper) (hv : ∀ h ∈ c, E7.HyperValid h) :
    E7.Conformal c ↔
      (∀ h ∈ c, h.w ∈ [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0]]) ∧
      [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0]].map (E7.mult c) ∈ [[0, 1], [6, 0]] :=
  Certificate.classify certE7_check c hv

/-- Certificate for $E8$. Canonical admissible irreps (Dynkin labels):
  * `(0, 0, 0, 0, 0, 0, 0, 1): dim 248, r, l=60`
-/
def certE8 : Certificate where
  K := [1, 1, 1, 1, 1, 1, 1, 2]
  irreps := [[0, 0, 0, 0, 0, 0, 0, 1]]
  adm := [[0, 0, 0, 0, 0, 0, 0, 1]]
  sols := [[1]]
  T := 368719310313325178497938556622728536967204296985905961479153212693495106589043597802209280000000000000000000000
  Wl := [368719310313325178497938556622728536967204296985905961479153212693495106589043597802209280000000000000000000000]

theorem validE8 : E8.Valid = true := by decide +kernel
theorem rootsValidE8 : E8.RootsValid = true := by decide +kernel

theorem certE8_check : certE8.check E8 = true := by decide +kernel

theorem classification_E8 (c : List Hyper) (hv : ∀ h ∈ c, E8.HyperValid h) :
    E8.Conformal c ↔
      (∀ h ∈ c, h.w ∈ [[0, 0, 0, 0, 0, 0, 0, 1]]) ∧
      [[0, 0, 0, 0, 0, 0, 0, 1]].map (E8.mult c) ∈ [[1]] :=
  Certificate.classify certE8_check c hv

end N2
