import N2Classification.Higgsless.Cover.ETMembers

/-!
# `Ẽ` members 14, 16, 17, 19 in **every** realisation (`mx2_`)

Their witnesses (`Cover/ETMembers.lean`) place at most one real edge at every `SO(8)` pattern
node (`LPat.Single4`, decided): members 14 and 16 do not use the `SO(8)` node at all, members 17
and 19 use one of its edges.  So the realisation is locally uniform whatever `8`s it uses
(`LPat.uni_of_single`), and `D4Uniform` is not needed.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- `et_member` for a pattern with at most one real edge at each `SO(8)` node. -/
theorem mx2_et_member {t : Skeleton} {Γ : OSQ} (P : LPat t Γ) (h4 : P.Single4) {std : Nat → Bool}
    {sns : List SNode} (W : ExWitness Γ std sns) (hsn : ∀ sn ∈ sns, P.SnOK std sn)
    (hcov : ∀ v < P.nV, P.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact P.exWitness D hfs hff hD (P.uni_of_single D h4) W hsn hcov

theorem mx2_m14_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes etM14Sk fs c) : HasHiggsWitness fs c := by
  refine mx2_et_member etM14P (by unfold LPat.Single4; decide) etM14W ?_ (by decide) hfs hff hR
  intro sn hsn
  simp only [etM14WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine et_sn7s _ ?_ ?_ ?_ <;> decide

theorem mx2_m16_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes etM16Sk fs c) : HasHiggsWitness fs c := by
  refine mx2_et_member etM16P (by unfold LPat.Single4; decide) etM16W ?_ (by decide) hfs hff hR
  intro sn hsn
  simp only [etM16WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  rcases hsn with rfl | rfl
  · refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem mx2_m17_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes etM17Sk fs c) : HasHiggsWitness fs c := by
  refine mx2_et_member etM17P (by unfold LPat.Single4; decide) etM17W ?_ (by decide) hfs hff hR
  intro sn hsn
  simp only [etM17WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem mx2_m19_wit {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes etM19Sk fs c) : HasHiggsWitness fs c := by
  refine mx2_et_member etM19P (by unfold LPat.Single4; decide) etM19W ?_ (by decide) hfs hff hR
  intro sn hsn
  simp only [etM19WSN, List.mem_cons, List.not_mem_nil, or_false] at hsn
  subst hsn
  refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide

end N2.HU
