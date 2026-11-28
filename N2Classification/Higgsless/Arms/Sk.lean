import N2Classification.Higgsless.Arms.Run
import N2Classification.Higgsless.Affine.Canon

/-!
# The canonical skeleton of a path member (`arm_`)

`armSk k K res r`: nodes `0 … k−1` (kind `K a`, residual `res a`), edges `e — e+1` with irreps
`r e` (written towards an `so4` end).  **`arm_skmap`**: a realised path skeleton is isomorphic
(`SkMap`) to the canonical skeleton of its kinds, residuals and irreps (the path analogue of
`aff_skmap`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The canonical skeleton of a path word. -/
def armSk (k : Nat) (K : Nat → Kind) (res : Nat → Nat) (r : Nat → Rep × Rep) : Skeleton :=
  ⟨(List.range k).map fun a => ⟨K a, 0, res a⟩,
   (List.range (k - 1)).map fun e =>
     if K e = .so4 then ⟨e + 1, e, (r e).2, (r e).1, true⟩ else ⟨e, e + 1, (r e).1, (r e).2, true⟩⟩

namespace TreeCtx
variable {s : Skeleton} {k : Nat} (C : TreeCtx s (path k))

/-- The irreps of the path edges. -/
def armR (e : Nat) : Rep × Rep := (C.Rp e e, C.Rp e (e + 1))

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- **A realised path skeleton is its canonical skeleton.** -/
theorem arm_skmap (hsurj : ∀ j < s.edges.length, ∃ e < (path k).edges.length, C.ks e = j) :
    ∃ σ τ fl, N2.Catalogue.SkMap s (armSk k C.K C.res C.armR) σ τ fl := by
  classical
  have hn := C.aff_nlen
  rw [arm_path_m] at hn
  have hlen := arm_path_len k
  let σ : Nat → Nat := fun i => if h : ∃ a, a < k ∧ C.vx a = i then Classical.choose h else 0
  have hσ : ∀ a < k, σ (C.vx a) = a := by
    intro a ha
    have h : ∃ a', a' < k ∧ C.vx a' = C.vx a := ⟨a, ha, rfl⟩
    show (if h : ∃ a', a' < k ∧ C.vx a' = C.vx a then Classical.choose h else 0) = a
    rw [dif_pos h]
    exact C.vx_inj (by rw [arm_path_m]; exact (Classical.choose_spec h).1) (by rw [arm_path_m]; exact ha)
      (Classical.choose_spec h).2
  have hsurjN : ∀ i < s.nodes.length, ∃ a < k, C.vx a = i := fun i hi => C.aff_vx_surj hi
  have hgetT : ∀ a < k, (armSk k C.K C.res C.armR).nodes.getD a dfltNode = ⟨C.K a, 0, C.res a⟩ := by
    intro a ha
    unfold armSk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]
    rfl
  let fl : Edge → Bool := fun E => decide (σ E.b < σ E.a) && !aff_isSo4 (kindAt s E.b)
  have hsE : ∀ e < k - 1, (armSk k C.K C.res C.armR).edges.getD e dE = imgE σ fl (C.sE e) := by
    intro e he
    have he' : e < (path k).edges.length := by rw [hlen]; exact he
    have hp := arm_path_pE he
    have hr := C.rng e he'
    rw [hp, arm_path_m] at hr
    have hh := C.sE_half he'
    have hT : (armSk k C.K C.res C.armR).edges.getD e dE =
        (if C.K e = .so4 then (⟨e + 1, e, C.Rp e (e + 1), C.Rp e e, true⟩ : Edge)
        else ⟨e, e + 1, C.Rp e e, C.Rp e (e + 1), true⟩) := by
      unfold armSk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]
      rfl
    rw [hT]
    have hsa := (aff_sedge D hfs hff (C.ks_lt e he') hh).2
    have hends := C.sE_ends he'
    rw [hp] at hends
    rcases hends with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · have r1 := C.crep_a he' ha; have r2 := C.crep_b he' hb'
      have hKu : C.K e ≠ .so4 := by unfold K; rw [← ha]; exact hsa
      rw [if_neg hKu]
      have hfl : fl (C.sE e) = false := by
        show (decide (σ (C.sE e).b < σ (C.sE e).a) && _) = false
        rw [ha, hb', hσ _ hr.1, hσ _ hr.2, decide_eq_false (show ¬ (e + 1 < e) by omega),
          Bool.false_and]
      unfold imgE mapE; rw [hfl]; simp only [Bool.false_eq_true, if_false]
      unfold Rp; rw [r1, r2, ha, hb', hσ _ hr.1, hσ _ hr.2, hh]
    · have r1 := C.crep_b he' hb'; have r2 := C.crep_a he' ha
      have hfl : fl (C.sE e) = !aff_isSo4 (C.K e) := by
        show (decide (σ (C.sE e).b < σ (C.sE e).a) && _) = _
        rw [ha, hb', hσ _ hr.1, hσ _ hr.2, decide_eq_true (show e < e + 1 by omega), Bool.true_and]
        rfl
      by_cases h4 : C.K e = .so4
      · rw [if_pos h4]
        have : fl (C.sE e) = false := by rw [hfl, h4]; rfl
        unfold imgE mapE; rw [this]; simp only [Bool.false_eq_true, if_false]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr.1, hσ _ hr.2, hh]
      · rw [if_neg h4]
        have : fl (C.sE e) = true := by
          rw [hfl]; unfold aff_isSo4; split
          · rename_i h; exact absurd h h4
          · rfl
        unfold imgE mapE flipE; rw [this]; simp only [if_true]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr.1, hσ _ hr.2, hh]
  have hp : ((List.range (path k).edges.length).map C.ks).Perm (List.range s.edges.length) := by
    refine N2.Catalogue.perm_of_nodup_mem ?_ List.nodup_range fun j => ?_
    · exact ade_nodup_map List.nodup_range (fun e he e' he' h =>
        C.ks_inj e (List.mem_range.mp he) e' (List.mem_range.mp he') h)
    · simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨e, he, rfl⟩; exact C.ks_lt e he
      · intro hj; exact hsurj j hj
  have hpE : ((List.range (path k).edges.length).map C.sE).Perm s.edges := by
    have h1 := hp.map (fun j => s.edges.getD j dE)
    rw [List.map_map] at h1
    have h2 : (List.range s.edges.length).map (fun j => s.edges.getD j dE) = s.edges := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [h2] at h1
    exact h1
  have hTE : (armSk k C.K C.res C.armR).edges =
      (List.range (path k).edges.length).map (fun e => imgE σ fl (C.sE e)) := by
    apply List.ext_getElem (by simp [armSk, hlen])
    intro i h1 h2
    have hi : i < k - 1 := by simpa [hlen] using h2
    rw [List.getElem_map, List.getElem_range, ← hsE i hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1]; rfl
  refine ⟨σ, C.vx, fl, ?_⟩
  refine ⟨by simp [armSk, hn], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha, hn]; exact ha
  · intro j hj; rw [hn] at hj; exact C.vx_lt (by rw [arm_path_m]; exact hj)
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha]
  · intro j hj; rw [hn] at hj; exact hσ j hj
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha]
    unfold kindAt; rw [show (⟨.so4, 0, 0⟩ : Node) = dfltNode from rfl, hgetT a ha]; rfl
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurjN i hi
    rw [hσ a ha, hgetT a ha]
    rfl
  · rw [hTE]
    have := hpE.map (imgE σ fl)
    rw [List.map_map] at this
    exact this
  · intro E hE' hfl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hE'
    have hEk : s.edges[j] = s.edges.getD j dE := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [hEk] at hfl ⊢
    refine ⟨(aff_sedge D hfs hff hj (C.half j hj)).2, fun h4 => ?_⟩
    have : fl (s.edges.getD j dE) = false := by
      show (decide _ && !aff_isSo4 (kindAt s (s.edges.getD j dE).b)) = false
      rw [h4]; simp [aff_isSo4]
    rw [this] at hfl; cases hfl

end TreeCtx

end N2.HU
