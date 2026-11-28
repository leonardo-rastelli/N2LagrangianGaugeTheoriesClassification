import N2Classification.Higgsless.Mixed.Core
import N2Classification.Higgsless.Cover.ADEStar

/-!
# Placements with locally uniform `SO(8)` copies (`mx_`)

`AdeSub.mx_cpat`: an `AdeSub` placement (padding allowed) gives a content-level `CPat` as soon as
the hypers at every **`SO`-type** pattern node use one weight there (`hu`): no `D4Uniform` is
needed.  Several pattern nodes may sit at the same `SO(8)` factor (the copies of a mixed node);
`USp`-type pattern nodes never sit at an `SO(8)` factor (`mx_not_D4`), so their weights are forced.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- A `USp`-type role is never played at `D 4`. -/
theorem mx_not_D4 {f : Factor} {w : List Nat} {ρ : Role} (h : ρ ∈ roles f w)
    (hso : roleSO ρ = false) : f ≠ .D 4 := by
  rintro rfl
  simp only [roles] at h
  have : ρ = .soV 8 := by
    revert h; split <;> split <;> simp
  subst this
  simp [roleSO, ade_SD, cov_roleSD] at hso

namespace AdeSub
variable {s : Skeleton} {P : OSQ} (A : AdeSub s P)
variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

theorem mx_wt_sp {e : Nat} (he : e < P.ne) (hv : A.virt (P.eso e) = false) :
    wAt (D.hyp (A.sk e)) (D.φ (A.node (P.esp e))) = A.wt D (P.esp e) := by
  have hvn := (A.bnd e he).2
  have hvr := A.esp_real he
  obtain ⟨hi, hiv, hio⟩ := A.inc_ok _ hvn hvr
  obtain ⟨m1, l1, t1, r1⟩ := A.endFacts D he hv (v := P.esp e) (Or.inr rfl)
  obtain ⟨m2, _, t2, r2⟩ := A.endFacts D hi hiv (v := P.esp e) (by rcases hio with h | h <;> simp [h])
  have hsd := A.sd _ hvn hvr
  have hso : roleSO (A.ρ (P.esp e)) = false := hsd.2.1.trans (A.wf.edge_types e he).2
  exact ade_role_uniq (mx_not_D4 r1 hso) r1 r2 hsd.1

theorem mx_hrole (hfs : ∀ f ∈ fs, f.Adm) : ∀ v < A.pat.nV, A.pat.virt v = false →
    RoleModel (fs.getD (D.φ (A.pat.node v)) .G2) (A.wt D v) (A.big.so v) (A.big.dim v) := by
  intro v hv hvr
  show RoleModel _ (A.wt D v) (P.so v)
    (if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v)
  rw [if_pos ⟨hv, hvr⟩]
  obtain ⟨hi, hiv, hio⟩ := A.inc_ok v hv hvr
  obtain ⟨_, l, _, r⟩ := A.endFacts D hi hiv (v := v) (by rcases hio with h | h <;> simp [h])
  obtain ⟨hs, hso, _⟩ := A.sd v hv hvr
  rw [← hso]
  exact ade_role_model (cov_adm hfs l) r (ade_SD_eq hs)

/-- **Content placement under local uniformity at the `SO` pattern nodes.** -/
noncomputable def mx_cpat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hleaf : A.pat.Leaves D (A.wt D))
    (hu : ∀ e < P.ne, A.virt (P.eso e) = false →
      wAt (D.hyp (A.sk e)) (D.φ (A.node (P.eso e))) = A.wt D (P.eso e)) : CPat A.big fs c :=
  A.pat.toCPat D hff (A.wt D) hleaf (fun e he hv => ⟨hu e he hv, A.mx_wt_sp D he hv⟩)
    (A.mx_hrole D hfs)

theorem mx_cpat_slot (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hleaf : A.pat.Leaves D (A.wt D)) (hu) (v : Nat) :
    (A.mx_cpat D hfs hff hleaf hu).slot v = if A.virt v then fs.length else D.φ (A.node v) := rfl

theorem mx_cpat_wt (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hleaf : A.pat.Leaves D (A.wt D)) (hu) (v : Nat) :
    (A.mx_cpat D hfs hff hleaf hu).wt v = A.wt D v := rfl

theorem mx_cpat_nV (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hleaf : A.pat.Leaves D (A.wt D)) (hu) :
    (A.mx_cpat D hfs hff hleaf hu).nV = A.nV := rfl

end AdeSub

end N2.HU
