import N2Classification.Higgsless.Converse.Place
import N2Classification.Higgsless.Upper.Paper

/-!
# (iii), (iv): the `E₇` and `E₈` contents have no Higgs witness (`cv_E7_noWitness`, `cv_E8_noWitness`)

Every realisation of the paper's skeleta `skE7`, `skE8` is presented by the quivers `cvQE7`,
`cvQE8` (`TrkPat.cv_noWitness`), whose F-flat configurations have vanishing paths of length
`≥ 17`, `≥ 29` (`cv_E7_paths`, `cv_E8_paths`).  The only assumption is the classical input
`CvClassical` (`Converse/Content.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 100000

/-- `cvQE7` on `skE7`. -/
def cvP7 : TrkPat skE7 cvQE7 where
  nV := 7
  τ v := ([0, 1, 4, 6, 2, 3, 5] : List Nat).getD v 0
  σ e := ([0, 3, 5, 1, 2, 4] : List Nat).getD e 0
  fwd _ := true
  ρ v := ([.uspF 8, .soV 14, .soV 12, .soV 10, .uspF 4, .soV 6, .uspF 2] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5] : List Nat).getD v 0
  wf := cvQE7_wf
  bnd := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  rep_lt := by decide

/-- `cvQE8` on `skE8`. -/
def cvP8 : TrkPat skE8 cvQE8 where
  nV := 8
  τ v := ([0, 1, 5, 7, 2, 3, 4, 6] : List Nat).getD v 0
  σ e := ([0, 4, 6, 1, 2, 3, 5] : List Nat).getD e 0
  fwd _ := true
  ρ v := ([.uspF 14, .soV 24, .soV 20, .soV 16, .uspF 8, .soV 12, .uspF 2, .uspF 4] :
    List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 3, 4, 5, 6] : List Nat).getD v 0
  wf := cvQE8_wf
  bnd := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  rep_lt := by decide

/-- **(iii) The `E₇` quiver theory has no Higgs witness**, assuming the classical input `CvFFT`. -/
theorem cv_E7_noWitness {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    (hff : FlavorFree fs c) (hR : Realizes skE7 fs c)
    (hF : CvClassical) : ¬ HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine cvP7.cv_noWitness D hD hfs hv hc hff (cvP7.uni_of_noD4 D (by decide)) (by decide)
    (by decide) (by decide) ?_ 17 (fun Q hQ => cv_E7_paths cvQE7 cvQE7_wf rfl Q hQ) hF
  intro v hv'
  have hv7 : v < 7 := hv'
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, Or.inr ⟨8, by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨14, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨12, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨10, rfl⟩⟩
  · exact ⟨by decide, Or.inr ⟨4, by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨6, rfl⟩⟩
  · exact ⟨by decide, Or.inr ⟨2, by decide, rfl⟩⟩

/-- **(iv) The `E₈` quiver theory has no Higgs witness**, assuming the classical input `CvFFT`. -/
theorem cv_E8_noWitness {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    (hff : FlavorFree fs c) (hR : Realizes skE8 fs c)
    (hF : CvClassical) : ¬ HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine cvP8.cv_noWitness D hD hfs hv hc hff (cvP8.uni_of_noD4 D (by decide)) (by decide)
    (by decide) (by decide) ?_ 29 (fun Q hQ => cv_E8_paths cvQE8 cvQE8_wf rfl Q hQ) hF
  intro v hv'
  have hv8 : v < 8 := hv'
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, Or.inr ⟨14, by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨24, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨20, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨16, rfl⟩⟩
  · exact ⟨by decide, Or.inr ⟨8, by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inl ⟨12, rfl⟩⟩
  · exact ⟨by decide, Or.inr ⟨2, by decide, rfl⟩⟩
  · exact ⟨by decide, Or.inr ⟨4, by decide, rfl⟩⟩

end N2.HU
