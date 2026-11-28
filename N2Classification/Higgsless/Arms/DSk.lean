import N2Classification.Higgsless.Arms.DPath
import N2Classification.Higgsless.Arms.Sk

/-!
# Skeleton maps from a `D`-shaped member (`armD_`)

**`armD_skmap_to`**: a realised skeleton `s` with effective graph `D_k = tri 1 1 r` is isomorphic
(`SkMap`) to any skeleton `T` whose nodes, in the order of the pattern vertices (centre, the two
leaves, the arm), have the kinds and residuals of `s`, and whose `e`-th edge is the pattern edge
`e` (`dLo e — e + 1`) with the irreps of `s`, in either orientation (not starting at an `so4`).
The families `fa_skV1 … fa_skV4`, `fa_skW`, `skDn`, `skDnDual` are numbered in this way.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- **A realised `D`-shaped skeleton is any skeleton with the same data in pattern order.** -/
theorem armD_skmap_to (hr : 1 ≤ r)
    (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
    (T : Skeleton) (hn' : T.nodes.length = r + 3)
    (hK : ∀ a < r + 3, kindAt T a = C.K a)
    (hres : ∀ a < r + 3, (T.nodes.getD a dfltNode).residual = C.gres a)
    (hEl : T.edges.length = r + 2)
    (hE : ∀ e < r + 2,
      T.edges.getD e dE = ⟨dLo e, e + 1, C.Rp e (dLo e), C.Rp e (e + 1), true⟩ ∨
      T.edges.getD e dE = ⟨e + 1, dLo e, C.Rp e (e + 1), C.Rp e (dLo e), true⟩)
    (hso : ∀ e < r + 2, kindAt T (T.edges.getD e dE).a ≠ .so4) :
    ∃ σ τ fl, N2.Catalogue.SkMap s T σ τ fl := by
  classical
  have hn := C.aff_nlen
  rw [armD_m] at hn
  have hlen := armD_len hr
  let σ : Nat → Nat := fun i => if h : ∃ a, a < r + 3 ∧ C.vx a = i then Classical.choose h else 0
  have hσ : ∀ a < r + 3, σ (C.vx a) = a := by
    intro a ha
    have h : ∃ a', a' < r + 3 ∧ C.vx a' = C.vx a := ⟨a, ha, rfl⟩
    show (if h : ∃ a', a' < r + 3 ∧ C.vx a' = C.vx a then Classical.choose h else 0) = a
    rw [dif_pos h]
    exact C.vx_inj (by rw [armD_m]; exact (Classical.choose_spec h).1) (by rw [armD_m]; exact ha)
      (Classical.choose_spec h).2
  have hsurjN : ∀ i < s.nodes.length, ∃ a < r + 3, C.vx a = i := fun i hi => by
    obtain ⟨a, ha, h⟩ := C.aff_vx_surj hi
    exact ⟨a, by rw [armD_m] at ha; exact ha, h⟩
  have hdlo : ∀ e, dLo e < e + 1 := fun e => by unfold dLo; split <;> omega
  let fl : Edge → Bool := fun E =>
    decide ((T.edges.getD (max (σ E.a) (σ E.b) - 1) dE).a ≠ σ E.a)
  have hsE : ∀ e < r + 2, T.edges.getD e dE = imgE σ fl (C.sE e) := by
    intro e he
    have he' : e < (tri 1 1 r).edges.length := by rw [hlen]; exact he
    have hp := armD_pE hr he
    have hr' := C.rng e he'
    rw [hp, armD_m] at hr'
    have hh := C.sE_half he'
    have hends := C.sE_ends he'
    rw [hp] at hends
    dsimp only at hr' hends
    have hd := hdlo e
    rcases hends with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · have r1 := C.crep_a he' ha; have r2 := C.crep_b he' hb'
      have hfl : fl (C.sE e) = decide ((T.edges.getD e dE).a ≠ dLo e) := by
        show decide ((T.edges.getD (max (σ (C.sE e).a) (σ (C.sE e).b) - 1) dE).a ≠ σ (C.sE e).a) = _
        rw [ha, hb', hσ _ hr'.1, hσ _ hr'.2, show max (dLo e) (e + 1) - 1 = e by omega]
      rcases hE e he with h | h
      · have : fl (C.sE e) = false := by rw [hfl, h]; simp
        rw [h]; unfold imgE mapE; rw [this]; simp only [Bool.false_eq_true, if_false]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr'.1, hσ _ hr'.2, hh]
      · have : fl (C.sE e) = true := by rw [hfl, h]; simp; omega
        rw [h]; unfold imgE mapE flipE; rw [this]; simp only [if_true]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr'.1, hσ _ hr'.2, hh]
    · have r1 := C.crep_b he' hb'; have r2 := C.crep_a he' ha
      have hfl : fl (C.sE e) = decide ((T.edges.getD e dE).a ≠ e + 1) := by
        show decide ((T.edges.getD (max (σ (C.sE e).a) (σ (C.sE e).b) - 1) dE).a ≠ σ (C.sE e).a) = _
        rw [ha, hb', hσ _ hr'.1, hσ _ hr'.2, show max (e + 1) (dLo e) - 1 = e by omega]
      rcases hE e he with h | h
      · have : fl (C.sE e) = true := by rw [hfl, h]; simp; omega
        rw [h]; unfold imgE mapE flipE; rw [this]; simp only [if_true]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr'.1, hσ _ hr'.2, hh]
      · have : fl (C.sE e) = false := by rw [hfl, h]; simp
        rw [h]; unfold imgE mapE; rw [this]; simp only [Bool.false_eq_true, if_false]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr'.1, hσ _ hr'.2, hh]
  have hp : ((List.range (tri 1 1 r).edges.length).map C.ks).Perm (List.range s.edges.length) := by
    refine N2.Catalogue.perm_of_nodup_mem ?_ List.nodup_range fun j => ?_
    · exact ade_nodup_map List.nodup_range (fun e he e' he' h =>
        C.ks_inj e (List.mem_range.mp he) e' (List.mem_range.mp he') h)
    · simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩; exact C.ks_lt e he
      · intro hj; exact hsurj j hj
  have hpE : ((List.range (tri 1 1 r).edges.length).map C.sE).Perm s.edges := by
    have h1 := hp.map (fun j => s.edges.getD j dE)
    rw [List.map_map] at h1
    have h2 : (List.range s.edges.length).map (fun j => s.edges.getD j dE) = s.edges := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [h2] at h1
    exact h1
  have hTE : T.edges = (List.range (tri 1 1 r).edges.length).map (fun e => imgE σ fl (C.sE e)) := by
    apply List.ext_getElem (by simp [hEl, hlen])
    intro i h1 h2
    have hi : i < r + 2 := by rw [hEl] at h1; exact h1
    rw [List.getElem_map, List.getElem_range, ← hsE i hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1]; rfl
  refine ⟨σ, C.vx, fl, ?_⟩
  refine ⟨by rw [hn', hn], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha, hn]; exact ha
  · intro j hj; rw [hn] at hj; exact C.vx_lt (by rw [armD_m]; exact hj)
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha]
  · intro j hj; rw [hn] at hj; exact hσ j hj
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha, hK a ha]; rfl
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha, hres a ha]; rfl
  · rw [hTE]
    have := hpE.map (imgE σ fl)
    rw [List.map_map] at this
    exact this
  · intro E hE' hfl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE'
    have hEk : s.edges[j] = s.edges.getD j dE := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hEk] at hfl ⊢
    refine ⟨(aff_sedge D hfs hff hj (C.half j hj)).2, ?_⟩
    obtain ⟨e, he, hke⟩ := hsurj j hj
    have he2 : e < r + 2 := by rw [hlen] at he; exact he
    have hsEe : C.sE e = s.edges.getD j dE := by unfold sE; rw [hke]
    rw [← hsEe] at hfl ⊢
    have hp' := armD_pE hr he2
    have hr' := C.rng e he
    rw [hp', armD_m] at hr'
    have hd := hdlo e
    have hends := C.sE_ends he
    rw [hp'] at hends
    dsimp only at hr' hends
    have hsoe := hso e he2
    have hfl' : (T.edges.getD (max (σ (C.sE e).a) (σ (C.sE e).b) - 1) dE).a ≠ σ (C.sE e).a := by
      simpa [fl] using hfl
    rcases hends with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rw [ha, hb', hσ _ hr'.1, hσ _ hr'.2, show max (dLo e) (e + 1) - 1 = e by omega] at hfl'
      rcases hE e he2 with h | h
      · rw [h] at hfl'; exact absurd rfl hfl'
      · rw [h] at hsoe; rw [hb']
        have := hK (e + 1) hr'.2
        show kindAt s (C.vx (e + 1)) ≠ .so4
        rw [show kindAt s (C.vx (e + 1)) = C.K (e + 1) from rfl, ← this]; exact hsoe
    · rw [ha, hb', hσ _ hr'.1, hσ _ hr'.2, show max (e + 1) (dLo e) - 1 = e by omega] at hfl'
      rcases hE e he2 with h | h
      · rw [h] at hsoe; rw [hb']
        have := hK (dLo e) hr'.1
        show kindAt s (C.vx (dLo e)) ≠ .so4
        rw [show kindAt s (C.vx (dLo e)) = C.K (dLo e) from rfl, ← this]; exact hsoe
      · rw [h] at hfl'; exact absurd rfl hfl'

end TreeCtx

end N2.HU
