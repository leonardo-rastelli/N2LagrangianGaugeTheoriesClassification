import N2Classification.Higgsless.Cover.ETList
import N2Classification.Higgsless.Cover.ADEDtilde
import N2Classification.Higgsless.Affine.Enum
import N2Classification.Catalogue.Iso

/-!
# Path-type mixed `SO(7)`: the end witness through an embedding (`dpa_`)

* `dpa_tkWit`: a `TkEnd` witness of an end `eb` is a Higgs witness of **every** realised skeleton
  into which `tkX eb` embeds (`SkMap`), not only of the trunks (`TkEnd.witness`).
* `dpa_norm s fl`: `s` with the labels set to `aff_lab` and the edges `fl` reversed;
  `dpa_realizes_norm`: realisations are transported (no reversed edge at an `so4`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- **A `TkEnd` witness through any embedding of `tkX eb`.** -/
theorem dpa_tkWit {eb t : Skeleton} (T : TkEnd eb) (M : SkMap (tkX eb) t)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact (T.P.map M).exWitness D hfs hff hD ((T.P.map M).uni_of_single D (T.P.map_single4 M T.single))
    T.W (fun sn h => T.P.map_snOK M (T.hsn sn h)) T.hcov

/-- The normalised skeleton: labels `aff_lab`, edges `fl` reversed. -/
def dpa_norm (s : Skeleton) (fl : Edge → Bool) : Skeleton :=
  ⟨s.nodes.map (fun n => { n with label := aff_lab n.k }), s.edges.map (N2.Catalogue.imgE (fun i => i) fl)⟩

theorem dpa_norm_node (s : Skeleton) (fl : Edge → Bool) {i : Nat} (hi : i < s.nodes.length) :
    (dpa_norm s fl).nodes.getD i dfltNode =
      { s.nodes.getD i dfltNode with label := aff_lab (s.nodes.getD i dfltNode).k } := by
  unfold dpa_norm
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem dpa_norm_kind (s : Skeleton) (fl : Edge → Bool) {i : Nat} (hi : i < s.nodes.length) :
    kindAt (dpa_norm s fl) i = kindAt s i := by
  show ((dpa_norm s fl).nodes.getD i dfltNode).k = (s.nodes.getD i dfltNode).k
  rw [dpa_norm_node s fl hi]

theorem dpa_norm_edge (s : Skeleton) (fl : Edge → Bool) {k : Nat} (hk : k < s.edges.length) :
    (dpa_norm s fl).edges.getD k dE = N2.Catalogue.imgE (fun i => i) fl (s.edges.getD k dE) := by
  unfold dpa_norm
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem dpa_norm_map (s : Skeleton) (fl : Edge → Bool)
    (hfl : ∀ e ∈ s.edges, fl e = true → kindAt s e.a ≠ .so4 ∧ kindAt s e.b ≠ .so4) :
    N2.Catalogue.SkMap s (dpa_norm s fl) (fun i => i) (fun i => i) fl where
  len := by simp [dpa_norm]
  ltσ i hi := hi
  ltτ j hj := hj
  inv₁ _ _ := rfl
  inv₂ _ _ := rfl
  kind i hi := dpa_norm_kind s fl hi
  res i hi := by rw [dpa_norm_node s fl hi]
  edges := List.Perm.refl _
  flip := hfl

theorem dpa_realizes_norm {s : Skeleton} (fl : Edge → Bool)
    (hfl : ∀ e ∈ s.edges, fl e = true → kindAt s e.a ≠ .so4 ∧ kindAt s e.b ≠ .so4)
    {fs : List Factor} {c : List SHyper} (hR : Realizes s fs c) : Realizes (dpa_norm s fl) fs c :=
  N2.Catalogue.realizes_map (dpa_norm_map s fl hfl) hR

end N2.HU
