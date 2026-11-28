import N2Classification.Higgsless.Mixed.StarCover
import N2Classification.Higgsless.Mixed.Chain
import N2Classification.Higgsless.Cover.TrunkD4

/-!
# Trunks with mixed `SO(8)` nodes (`mx_`)

* `TrkPat.mx_starAt`: a `TrkPat` of `trkD4Q = SO(8)[USp(2)³, USp(6)]` is a `StarAt` through
  `soV 8`, so `mx_star_witness` applies (any `8`s at the `SO(8)`): the 4-valent `SO(8)` of
  `trkX0` as the left end (`mx_trk_X0L`) and as the right end (`mx_trk_X0R`), every `L`.
* `mx_trk_Doo` (`Mixed/Chain.lean`): the `D̃` chain with two `SO(8)` ends, every `k`, any `8`s.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem mx_trk_orth {ρ : Role} (h : trk_orth ρ = .soV 8) : ρ = .soV 8 := by
  unfold trk_orth at h; split at h <;> simp_all

/-- A placed `SO(8)[USp(2)³, USp(6)]` is a star through `soV 8`. -/
theorem TrkPat.mx_starAt {s : Skeleton} (P : TrkPat s trkD4Q) (hρ : P.ρ 0 = .soV 8)
    (hinj : ∀ t < 4, ∀ t' < 4, P.τ (t + 1) = P.τ (t' + 1) → t = t') :
    StarAt s (P.τ 0) (.soV 8) P.σ (fun t => P.τ (t + 1)) where
  hi := by
    have h0 : 0 < P.nV := by have := (P.bnd 0 (by decide)).1; exact this
    exact ⟨P.nlt 0 h0, P.kind 0 h0⟩
  hk t ht := ⟨P.elt t (by rw [trkD4Q_ne]; exact ht), P.eh t (by rw [trkD4Q_ne]; exact ht)⟩
  hend t ht := by
    have he : t < trkD4Q.ne := by rw [trkD4Q_ne]; exact ht
    have hso : trkD4Q.eso t = 0 ∧ trkD4Q.esp t = t + 1 := by
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    have e1 := P.ea t he
    have e2 := P.eb t he
    obtain ⟨ρa, ha, oa⟩ := P.ra t he
    obtain ⟨ρb, hb, ob⟩ := P.rb t he
    cases hf : P.fwd t
    · simp only [hf, Bool.false_eq_true, if_false, hso.1, hso.2] at e1 e2 oa ob
      rw [hρ] at ob
      right
      refine ⟨e2, e1, ?_⟩
      rw [hb, mx_trk_orth ob]
    · simp only [hf, if_true, hso.1, hso.2] at e1 e2 oa ob
      rw [hρ] at oa
      left
      refine ⟨e1, e2, ?_⟩
      rw [ha, mx_trk_orth oa]
  hj t ht := by
    have h := (P.bnd t (by rw [trkD4Q_ne]; exact ht)).2
    have hso : trkD4Q.esp t = t + 1 := by
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    rw [hso] at h
    exact ⟨P.nlt _ h, P.kind _ h⟩
  hjinj := hinj

section
variable {fs : List Factor} {c : List SHyper}

/-- **`trkX0` on the left, any `8`s at its 4-valent `SO(8)`.** -/
theorem mx_trk_X0L {eb : Skeleton} {L : Nat} (hB0 : kindAt eb 0 = kc (L + 1))
    (hb : 0 < eb.nodes.length) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (D : RealData (trunk trkX0 eb L) fs c) : HasHiggsWitness fs c :=
  mx_star_witness D hfs hff ((trk_X0L hB0 hb).mx_starAt rfl (fun _ _ _ _ h => by
    simp only [trk_X0L, id] at h; omega))

/-- **`trkX0` on the right, any `8`s at its 4-valent `SO(8)`.** -/
theorem mx_trk_X0R {ea : Skeleton} {L : Nat} (hA0 : kindAt ea 0 = .fac (.D 4))
    (hn : 0 < ea.nodes.length) (hL : L % 2 = 1) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (D : RealData (trunk ea trkX0 L) fs c) : HasHiggsWitness fs c :=
  mx_star_witness D hfs hff ((trk_X0R hA0 hn hL).mx_starAt rfl (fun t ht t' ht' h => by
    simp only [trk_X0R] at h
    split at h <;> split at h <;> omega))

end

end N2.HU
