import N2Classification.Higgsless.Cover.ChTrunk
import N2Classification.Higgsless.Mixed.HardData43
import N2Classification.Higgsless.Mixed.Split4X

/-!
# Uniform trunk insertion with `SO(4)` nodes along a weak embedding (`ch_`)

* `LPat4.fbmap4`: an `LPat4` transported along an `FbEmb` that does not reverse its `SO(4)` edges;
* `ch_trunk_witness4`: the `SO(4)` analogue of `ch_trunk_witness` (base data on
  `trunk ea eb 0`, `th3_ins4` / `th3_W4` of `Mixed/TrunkIns4.lean`, uniform `SO(8)`s).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

namespace LPat4
variable {s t : Skeleton} {Γ : OSQ} (L : LPat4 s Γ) (M : FbEmb s t)

/-- **Transport along a weak embedding** (the `SO(4)` edges keep their orientation). -/
def fbmap4 (hfl : ∀ e < Γ.ne, L.n₀ ≤ e → M.fl (L.σ4 e) = false) : LPat4 t Γ where
  n₀ := L.n₀
  P := L.P.fbmap M
  nV := L.nV
  isF := L.isF
  τ4 v := M.ι (L.τ4 v)
  σ4 e := M.κ (L.σ4 e)
  rep4 := L.rep4
  wf := L.wf
  n₀_le := L.n₀_le
  nV_le := L.nV_le
  e_so := L.e_so
  e_sp := L.e_sp
  e_sk e he h0 := by
    obtain ⟨h1, h2, h3, h4⟩ := L.e_sk e he h0
    refine ⟨M.elt _ h1, ?_, ?_, ?_⟩
    · rw [M.edge _ h1, hfl e he h0]; exact h2
    · rw [M.edge _ h1, hfl e he h0]; simp only [fbImgE, Bool.false_eq_true, if_false]; rw [h3]
    · rw [M.edge _ h1, hfl e he h0]; simp only [fbImgE, Bool.false_eq_true, if_false]; rw [h4]
      show _ = if Γ.esp e < L.P.nV then M.ι (L.P.τ (Γ.esp e)) else M.ι (L.τ4 (Γ.esp e))
      split <;> rfl
  σ4_inj e he e' he' h0 h0' h :=
    L.σ4_inj e he e' he' h0 h0' (M.κinj _ (L.e_sk e he h0).1 _ (L.e_sk e' he' h0').1 h)
  n_4 v hv h0 hF := by
    obtain ⟨h1, h2⟩ := L.n_4 v hv h0 hF
    exact ⟨M.nlt _ h1, by rw [M.kind _ h1]; exact h2⟩
  n_F v hv h0 hF := by
    obtain ⟨h1, h2⟩ := L.n_F v hv h0 hF
    exact ⟨M.nlt _ h1, h2⟩
  n_sd := L.n_sd

variable {L M} {hfl : ∀ e < Γ.ne, L.n₀ ≤ e → M.fl (L.σ4 e) = false}

theorem fbmap4_τ' (v : Nat) : (L.fbmap4 M hfl).τ' v = M.ι (L.τ' v) := by
  show (if v < L.P.nV then M.ι (L.P.τ v) else M.ι (L.τ4 v)) = M.ι (if v < L.P.nV then _ else _)
  split <;> rfl

theorem fbmap4_snOK {std : Nat → Bool} {sn : SNode} (h : L.SnOK4 std sn) :
    (L.fbmap4 M hfl).SnOK4 std sn := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := h
  have hc0 := c0_mem' sn hne
  have hc0r := (hiff _ (hlt _ hc0)).mp hc0
  have hc0l := L.τ'_lt (hlt _ hc0) (L.real_hr hc0r.1)
  refine ⟨hne, hnd, hlt, fun v hv => ?_, ?_, fun i hi => ?_⟩
  · rw [hiff v hv]
    show _ ↔ (L.real v = true ∧ std v = false ∧ (L.fbmap4 M hfl).τ' v = (L.fbmap4 M hfl).τ' (sn.c 0))
    rw [fbmap4_τ', fbmap4_τ']
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, M.ιinj _ (L.τ'_lt hv (L.real_hr h1)) _ hc0l h3⟩
  · rw [fbmap4_τ', M.kind _ hc0l]; exact hng
  · have := hgen i hi
    show match roleM (L.ρ' (sn.c i)) with
      | some M => ∀ A < sn.ng, ∀ r < Γ.dim (sn.c i), ∀ t < Γ.dim (sn.c i), sn.gen i A r t = M.gen A r t
      | none => False
    exact this

end LPat4

theorem ch_shE0 (m j : Nat) : th3_shE m (2 * 0) j = j := by unfold th3_shE; split <;> omega

/-- **Uniform trunk insertion with `SO(4)` nodes along a weak embedding.** -/
theorem ch_trunk_witness4 {ea eb t : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
    (I : th3_TkIns4 L0 e0) {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn) (hcsN : ∀ sn ∈ sns, ∀ v ∈ sn.cs, v < L0.P.nV)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (K : Nat) (M : FbEmb (trunk ea eb (2 * K)) t)
    (hfl : ∀ e < G.ne, L0.n₀ ≤ e → M.fl (th3_shE ea.edges.length (2 * K) (L0.σ4 e)) = false)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  cases K with
  | zero =>
    let M0 : FbEmb (trunk ea eb 0) t := M
    have hfl0 : ∀ e < G.ne, L0.n₀ ≤ e → M0.fl (L0.σ4 e) = false := by
      intro e he h0; have := hfl e he h0; rwa [ch_shE0] at this
    exact so4_member (L0.fbmap4 M0 hfl0) W (fun sn h => LPat4.fbmap4_snOK (hsn sn h)) hcov h4std
      hfs hff hU hR
  | succ k =>
    have hK : 1 ≤ k + 1 := by omega
    have hcs : ∀ sn ∈ sns, ∀ i < sn.cs.length, sn.c i < L0.P.nV := by
      intro sn hm i hi
      exact hcsN sn hm _ (by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _)
    let W' := th3_W4 I (k + 1) hK W hws hwss hcs
    let L' := th3_ins4 I (k + 1) hK
    have hfl' : ∀ e < (th3_Q4 L0 e0 (k + 1)).ne, L'.n₀ ≤ e → M.fl (L'.σ4 e) = false := by
      intro e he h0
      rw [th3_Q4_ne] at he
      change L0.n₀ + 2 * (k + 1) ≤ e at h0
      show M.fl (th3_shE ea.edges.length (2 * (k + 1)) (L0.σ4 (e - 2 * (k + 1)))) = false
      exact hfl _ (by omega) (by omega)
    refine so4_member (L'.fbmap4 M hfl') W'
      (fun sn hm => LPat4.fbmap4_snOK (th3_snOK4 I (k + 1) hK (hsn sn hm) (hcsN sn hm))) ?_ ?_
      hfs hff hU hR
    · intro v hv hr hs
      change v < L0.nV + 2 * (k + 1) at hv
      change L'.real v = true at hr
      by_cases hl : v < L0.P.nV
      · have hr' : L0.real v = true := by
          have : L'.real v = L0.real v := by
            show (if v < L0.P.nV + 2 * (k + 1) then !th3_virt L0.P v else _) = _
            rw [if_pos (by omega), th3_virt_old hl]; unfold LPat4.real; rw [if_pos hl]
          rw [← this]; exact hr
        exact hcov v (by have := L0.nV_le; omega) hr' (by simpa [th3_std4, hl] using hs)
      · exfalso
        by_cases hl2 : v < L0.P.nV + 2 * (k + 1)
        · simp [th3_std4, hl, hl2] at hs
        · have hs' : std (v - 2 * (k + 1)) = false := by simpa [th3_std4, hl, hl2] using hs
          have hr' : L0.real (v - 2 * (k + 1)) = true := by
            have : L'.real v = L0.isF (v - 2 * (k + 1)) := by
              show (if v < L0.P.nV + 2 * (k + 1) then _ else _) = _; rw [if_neg hl2]; rfl
            unfold LPat4.real; rw [if_neg (by omega), ← this]; exact hr
          obtain ⟨sn, hm, hvm⟩ := hcov _ (by omega) hr' hs'
          have := hcsN sn hm _ hvm; omega
    · intro v hv h0 hF
      change v < L0.nV + 2 * (k + 1) at hv
      change L0.P.nV + 2 * (k + 1) ≤ v at h0
      change L0.isF (v - 2 * (k + 1)) = false at hF
      simp only [th3_std4, show ¬ (v < L0.P.nV) by omega, show ¬ (v < L0.P.nV + 2 * (k + 1)) by omega,
        if_false]
      exact h4std _ (by omega) (by omega) hF

/-- **The same with special copies at extra (`isF`) nodes** (`th3_W4X`, `th3_snOK4X`). -/
theorem ch_trunk_witness4X {ea eb t : Skeleton} {G : OSQ} {L0 : LPat4 (trunk ea eb 0) G} {e0 : Nat}
    (I : th3_TkIns4 L0 e0) {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩])
    (hsn : ∀ sn ∈ sns, L0.SnOK4 std sn)
    (hcov : ∀ v < L0.nV, L0.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h4std : ∀ v < L0.nV, L0.P.nV ≤ v → L0.isF v = false → std v = true)
    (K : Nat) (M : FbEmb (trunk ea eb (2 * K)) t)
    (hfl : ∀ e < G.ne, L0.n₀ ≤ e → M.fl (th3_shE ea.edges.length (2 * K) (L0.σ4 e)) = false)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  cases K with
  | zero =>
    let M0 : FbEmb (trunk ea eb 0) t := M
    have hfl0 : ∀ e < G.ne, L0.n₀ ≤ e → M0.fl (L0.σ4 e) = false := by
      intro e he h0; have := hfl e he h0; rwa [ch_shE0] at this
    exact so4_member (L0.fbmap4 M0 hfl0) W (fun sn h => LPat4.fbmap4_snOK (hsn sn h)) hcov h4std
      hfs hff hU hR
  | succ k =>
    have hK : 1 ≤ k + 1 := by omega
    let W' := th3_W4X I (k + 1) hK W hws hwss
    let L' := th3_ins4 I (k + 1) hK
    have hfl' : ∀ e < (th3_Q4 L0 e0 (k + 1)).ne, L'.n₀ ≤ e → M.fl (L'.σ4 e) = false := by
      intro e he h0
      rw [th3_Q4_ne] at he
      change L0.n₀ + 2 * (k + 1) ≤ e at h0
      show M.fl (th3_shE ea.edges.length (2 * (k + 1)) (L0.σ4 (e - 2 * (k + 1)))) = false
      exact hfl _ (by omega) (by omega)
    refine so4_member (L'.fbmap4 M hfl') W'
      (fun sn' hm' => by
        obtain ⟨sn, hm, rfl⟩ := List.mem_map.mp hm'
        exact LPat4.fbmap4_snOK (th3_snOK4X I (k + 1) hK (hsn sn hm))) ?_ ?_ hfs hff hU hR
    · intro v hv hr hs
      change v < L0.nV + 2 * (k + 1) at hv
      change L'.real v = true at hr
      by_cases hl : v < L0.P.nV
      · have hr' : L0.real v = true := by
          have : L'.real v = L0.real v := by
            show (if v < L0.P.nV + 2 * (k + 1) then !th3_virt L0.P v else _) = _
            rw [if_pos (by omega), th3_virt_old hl]; unfold LPat4.real; rw [if_pos hl]
          rw [← this]; exact hr
        obtain ⟨sn, hm, hvm⟩ := hcov v (by have := L0.nV_le; omega) hr' (by simpa [th3_std4, hl] using hs)
        exact ⟨SNode.shc sn (th3_sh4 L0 (k + 1)), List.mem_map_of_mem hm,
          by simp only [SNode.shc, List.mem_map]; exact ⟨v, hvm, by unfold th3_sh4; rw [if_pos hl]⟩⟩
      · by_cases hl2 : v < L0.P.nV + 2 * (k + 1)
        · exfalso; simp [th3_std4, hl, hl2] at hs
        · have hs' : std (v - 2 * (k + 1)) = false := by simpa [th3_std4, hl, hl2] using hs
          have hr' : L0.real (v - 2 * (k + 1)) = true := by
            have : L'.real v = L0.isF (v - 2 * (k + 1)) := by
              show (if v < L0.P.nV + 2 * (k + 1) then _ else _) = _; rw [if_neg hl2]; rfl
            unfold LPat4.real; rw [if_neg (by omega), ← this]; exact hr
          obtain ⟨sn, hm, hvm⟩ := hcov _ (by omega) hr' hs'
          exact ⟨SNode.shc sn (th3_sh4 L0 (k + 1)), List.mem_map_of_mem hm,
            by simp only [SNode.shc, List.mem_map]
               exact ⟨v - 2 * (k + 1), hvm, by unfold th3_sh4; rw [if_neg (by omega)]; omega⟩⟩
    · intro v hv h0 hF
      change v < L0.nV + 2 * (k + 1) at hv
      change L0.P.nV + 2 * (k + 1) ≤ v at h0
      change L0.isF (v - 2 * (k + 1)) = false at hF
      simp only [th3_std4, show ¬ (v < L0.P.nV) by omega, show ¬ (v < L0.P.nV + 2 * (k + 1)) by omega,
        if_false]
      exact h4std _ (by omega) (by omega) hF

end N2.HU
