import N2Classification.Higgsless.DTilde.Place
import N2Classification.Higgsless.Cover.ETBasic

/-!
# Placing a split `D̃` chain witness on a skeleton (`dlf_`)

`dlf_place`: `C : TreeCtx s (dtilde M)`, a placement `DPl` of a quiver `Γ` with an `ExWitness`
(special nodes: the mixed `SO(7)` pairs), and the skeleton's roles: at a non-mixed vertex `a` one
role `ρ0 a` on all edges (type `dtT b0 M a`, dimension `≥ 4` on the path, `≥ 2` on the leaves),
at a mixed vertex (an `SO(7)`) the role `so7S` on the edges marked `sp` and `soV 7` on the others.
Then every `D4Uniform` realisation has a Higgs witness: `Γ` is padded to the actual ranks
(`ExWitness.ofEmb`, copies keep their dimensions `7`, `8`) and placed by an `LPat`
(`LPat.exWitness`; the copies by `tk_sn7m`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The dimension of a role (`cov_roleSD`). -/
def dlf_rd (ρ : Role) : Nat := match cov_roleSD ρ with | some p => p.2 | none => 0

theorem dlf_cov_orth {ρ : Role} (h : (ade_SD ρ).isSome) : cov_roleSD (trk_orth ρ) = ade_SD ρ := by
  by_cases h2 : ρ = .suF 2
  · subst h2; rfl
  · have e1 : trk_orth ρ = ρ := by unfold trk_orth; split <;> simp_all
    have e2 : ade_SD ρ = cov_roleSD ρ := by unfold ade_SD; split <;> simp_all
    rw [e1, e2]

theorem dlf_rd_orth {ρ : Role} (h : (ade_SD ρ).isSome) : dlf_rd (trk_orth ρ) = roleDim ρ := by
  unfold dlf_rd roleDim; rw [dlf_cov_orth h]; cases ade_SD ρ <;> rfl

theorem dlf_ng_B3 : ∀ f ∈ kindFacs (.fac (.B 3)), ng f ≤ 49 := by decide

section
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {b0 : Bool} {mx sp : Nat → Bool} {Γ : OSQ} {std : Nat → Bool}
  {prs : List (Nat × Nat)} {N : Nat} {φ ψ cp : Nat → Nat}

/-- The role of a node of `Γ`. -/
def dlf_ρ (ρ0 : Nat → Role) (φ cp : Nat → Nat) (v : Nat) : Role :=
  if cp v = 1 then .soV 7 else if cp v = 2 then .so7S else trk_orth (ρ0 (φ v))

/-- `Γ` with the actual role dimensions. -/
def dlf_big (Γ : OSQ) (N : Nat) (ρ : Nat → Role) : OSQ :=
  ⟨Γ.so, fun v => if v < N then dlf_rd (ρ v) else Γ.dim v, Γ.edges⟩

theorem dlf_so_eq (H : DPl M b0 mx sp Γ std prs N φ ψ cp) {v : Nat} (hv : v < N) :
    Γ.so v = dtT b0 M (φ v) := by
  obtain ⟨e, he, h | h⟩ := H.inc v hv <;> subst h
  · rw [(H.wf.edge_types e he).1, (H.ty e he).1]
  · rw [(H.wf.edge_types e he).2, (H.ty e he).2]

/-- **Placement of a split `D̃` witness.** -/
theorem dlf_place {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes s fs c)
    (H : DPl M b0 mx sp Γ std prs N φ ψ cp) (W : ExWitness Γ std (dlf_sns prs))
    (ρ0 : Nat → Role)
    (hso4 : ∀ a < M + 5, C.K a ≠ .so4)
    (hmxT : ∀ a < M + 5, mx a = true → dtT b0 M a = true ∧ C.K a = .fac (.B 3))
    (hR0 : ∀ e < M + 4, ∀ a b, C.Ends e a b → mx a = false →
      roleOf (C.K a) (C.Rp e a) = some (ρ0 a))
    (hRm : ∀ e < M + 4, ∀ a b, C.Ends e a b → mx a = true →
      roleOf (C.K a) (C.Rp e a) = some (if sp e then .so7S else .soV 7))
    (hsd : ∀ a < M + 5, mx a = false → (ade_SD (ρ0 a)).isSome ∧ roleSO (ρ0 a) = dtT b0 M a ∧
      (if a ≤ M then 4 else 2) ≤ roleDim (ρ0 a)) :
    HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let ρ := dlf_ρ ρ0 φ cp
  have hlen : (dtilde M).edges.length = M + 4 := dt_len M
  have hm : (dtilde M).m = M + 5 := dt_m M
  -- ordinary nodes
  have cp0 : ∀ v < N, mx (φ v) = false → cp v = 0 := by
    intro v hv h
    by_cases h0 : cp v = 0
    · exact h0
    · rw [H.cpmx v hv h0] at h; cases h
  have ρord : ∀ v < N, cp v = 0 → ρ v = trk_orth (ρ0 (φ v)) := by
    intro v hv h; show dlf_ρ ρ0 φ cp v = _; unfold dlf_ρ; rw [if_neg (by omega), if_neg (by omega)]
  have mxsp : ∀ e < Γ.ne, mx (φ (Γ.esp e)) = false := by
    intro e he
    cases h : mx (φ (Γ.esp e))
    · rfl
    · have := (hmxT _ (H.φlt _ (H.bnd e he).2) h).1; rw [(H.ty e he).2] at this; cases this
  -- dimensions
  have dimle : ∀ v < N, Γ.dim v ≤ dlf_rd (ρ v) ∧ cov_roleSD (ρ v) = some (Γ.so v, dlf_rd (ρ v)) ∧
      (std v = false → Γ.dim v = dlf_rd (ρ v)) := by
    intro v hv
    obtain ⟨d0, d1, d2, d3⟩ := H.dim v hv
    have hso := dlf_so_eq H hv
    by_cases hc : cp v = 0
    · have hmx : mx (φ v) = false := by
        cases h : mx (φ v)
        · rfl
        · exfalso
          obtain ⟨e, he, h' | h'⟩ := H.inc v hv
          · have := (H.mxcp e he (by rw [h']; exact h)).1; rw [h'] at this; exact this hc
          · have := mxsp e he; rw [h', h] at this; cases this
      obtain ⟨s1, s2, s3⟩ := hsd (φ v) (H.φlt v hv) hmx
      rw [ρord v hv hc, dlf_rd_orth s1, dlf_cov_orth s1, ade_SD_eq s1, s2, hso]
      refine ⟨Nat.le_trans (d0 hc) s3, rfl, fun h => ?_⟩
      rw [H.std v hv, hc] at h; cases h
    · have hmx := H.cpmx v hv hc
      have hT := (hmxT _ (H.φlt v hv) hmx).1
      rw [hso, hT]
      by_cases h1 : cp v = 1
      · have : ρ v = .soV 7 := by show dlf_ρ ρ0 φ cp v = _; unfold dlf_ρ; rw [if_pos h1]
        rw [this, d1 h1]; exact ⟨Nat.le_refl _, rfl, fun _ => rfl⟩
      · have h2 : cp v = 2 := by omega
        have : ρ v = .so7S := by
          show dlf_ρ ρ0 φ cp v = _; unfold dlf_ρ; rw [if_neg h1, if_pos h2]
        rw [this, d2 h2]; exact ⟨Nat.le_refl _, rfl, fun _ => rfl⟩
  let Γb := dlf_big Γ N ρ
  have hbwf : Γb.WF := by
    refine ⟨H.wf.edge_types, fun v hv => ?_⟩
    show (if v < N then dlf_rd (ρ v) else Γ.dim v) % 2 = 0
    split
    · rename_i hvN
      have hso : Γ.so v = false := hv
      have hc : cp v = 0 := by
        by_cases h0 : cp v = 0
        · exact h0
        · have := (hmxT _ (H.φlt v hvN) (H.cpmx v hvN h0)).1
          rw [dlf_so_eq H hvN, this] at hso; cases hso
      have hmx : mx (φ v) = false := by
        cases h : mx (φ v)
        · rfl
        · have := (hmxT _ (H.φlt v hvN) h).1
          rw [dlf_so_eq H hvN, this] at hso; cases hso
      obtain ⟨s1, s2, -⟩ := hsd (φ v) (H.φlt v hvN) hmx
      rw [ρord v hvN hc, dlf_rd_orth s1]
      exact AdeSub.roleDim_even s1 (by rw [s2, ← dlf_so_eq H hvN]; exact hso)
    · exact H.wf.usp_even v hv
  -- the embedding (padding)
  let E : Emb Γ Γb :=
    { φ := id, ψ := id, ψ_lt := fun e he => he, ψ_inj := fun _ _ _ _ h => h,
      h_so := fun _ _ => rfl, h_sp := fun _ _ => rfl, φ_inj_so := fun _ _ _ _ h => h,
      φ_inj_sp := fun _ _ _ _ h => h,
      dim_le := fun v => by
        show Γ.dim v ≤ if v < N then dlf_rd (ρ v) else Γ.dim v
        split
        · exact (dimle v (by assumption)).1
        · exact Nat.le_refl _ }
  have W' : ExWitness Γb std (dlf_sns prs) := by
    refine ExWitness.ofEmb H.wf hbwf E ?_ ?_ W
    · intro w hw
      by_cases hwN : w < N
      · right; obtain ⟨e, he, h⟩ := H.inc w hwN
        exact ⟨w, rfl, hw, e, he, h⟩
      · left; intro e he
        have := H.bnd e he
        exact ⟨fun h => hwN (by show w < N; rw [← h]; exact this.1),
          fun h => hwN (by show w < N; rw [← h]; exact this.2)⟩
    · intro sn' hsn'
      right
      refine ⟨sn', hsn', ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn'
      obtain ⟨a1, a2, a3, a4, -⟩ := H.prOK p hp
      refine ⟨rfl, rfl, fun i hi => ?_⟩
      have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
      have key : ∀ v < N, v = p.1 ∨ v = p.2 → Γ.dim v = Γb.dim v ∧
          ∃ e0 < Γ.ne, Γ.eso e0 = v ∨ Γ.esp e0 = v := by
        intro v hv hvp
        refine ⟨?_, H.inc v hv⟩
        show Γ.dim v = if v < N then dlf_rd (ρ v) else Γ.dim v
        rw [if_pos hv]
        apply (dimle v hv).2.2
        rw [H.std v hv]
        rcases hvp with rfl | rfl
        · rw [a3]; rfl
        · rw [a4]; rfl
      rcases hi' with rfl | rfl
      · obtain ⟨k1, k2⟩ := key p.1 a1 (Or.inl rfl)
        exact ⟨rfl, k1, k2, fun _ _ _ _ _ _ => rfl⟩
      · obtain ⟨k1, k2⟩ := key p.2 a2 (Or.inr rfl)
        exact ⟨rfl, k1, k2, fun _ _ _ _ _ _ => rfl⟩
  -- the skeleton ends of the edges
  have hsk : ∀ e < Γ.ne,
      (((C.sE (ψ e)).a = C.vx (φ (Γ.eso e)) ∧ (C.sE (ψ e)).b = C.vx (φ (Γ.esp e))) ∨
       ((C.sE (ψ e)).a = C.vx (φ (Γ.esp e)) ∧ (C.sE (ψ e)).b = C.vx (φ (Γ.eso e)))) ∧
      C.vx (φ (Γ.eso e)) ≠ C.vx (φ (Γ.esp e)) := by
    intro e he
    have hψ : ψ e < (dtilde M).edges.length := by rw [hlen]; exact H.ψlt e he
    have hne := C.vx_ne hψ
    rcases H.ends e he with h | h <;> rw [h] at hne <;> rcases C.sE_ends hψ with h' | h' <;>
      rw [h] at h' <;> simp only at h' hne
    · exact ⟨Or.inl h', hne⟩
    · exact ⟨Or.inr h', hne⟩
    · exact ⟨Or.inr h', Ne.symm hne⟩
    · exact ⟨Or.inl h', Ne.symm hne⟩
  have hEnds : ∀ e < Γ.ne, C.Ends (ψ e) (φ (Γ.eso e)) (φ (Γ.esp e)) ∧
      C.Ends (ψ e) (φ (Γ.esp e)) (φ (Γ.eso e)) := by
    intro e he
    unfold TreeCtx.Ends
    rcases H.ends e he with h | h <;> rw [h]
    · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  -- the role at an end
  have hrole : ∀ e < Γ.ne, ∀ v, (v = Γ.eso e ∨ v = Γ.esp e) →
      ∃ ρ', roleOf (C.K (φ v)) (C.Rp (ψ e) (φ v)) = some ρ' ∧ trk_orth ρ' = ρ v := by
    intro e he v hv
    have hψ : ψ e < M + 4 := H.ψlt e he
    have hvN : v < N := by
      rcases hv with rfl | rfl
      · exact (H.bnd e he).1
      · exact (H.bnd e he).2
    have hE : ∃ b, C.Ends (ψ e) (φ v) b := by
      rcases hv with rfl | rfl
      · exact ⟨_, (hEnds e he).1⟩
      · exact ⟨_, (hEnds e he).2⟩
    obtain ⟨b, hb⟩ := hE
    cases hmx : mx (φ v)
    · exact ⟨_, hR0 _ hψ _ _ hb hmx, (ρord v hvN (cp0 v hvN hmx)).symm⟩
    · refine ⟨_, hRm _ hψ _ _ hb hmx, ?_⟩
      have hvs : v = Γ.eso e := by
        rcases hv with h | h
        · exact h
        · subst h; rw [mxsp e he] at hmx; cases hmx
      subst hvs
      obtain ⟨h1, h2⟩ := H.mxcp e he hmx
      have h3 := (H.dim _ hvN).2.2.2
      show _ = dlf_ρ ρ0 φ cp (Γ.eso e)
      unfold dlf_ρ
      by_cases hs : sp (ψ e) = true
      · rw [if_pos hs, if_neg (by have := h2.mpr hs; omega), if_pos (h2.mpr hs)]; rfl
      · have : cp (Γ.eso e) = 1 := by
          by_cases h2' : cp (Γ.eso e) = 2
          · exact absurd (h2.mp h2') hs
          · omega
        rw [if_neg hs, if_pos this]; rfl
  have rep_ex : ∀ v, ∃ e, v < N → e < Γ.ne ∧ (Γ.eso e = v ∨ Γ.esp e = v) := by
    intro v
    by_cases hv : v < N
    · obtain ⟨e, he, h⟩ := H.inc v hv; exact ⟨e, fun _ => ⟨he, h⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  let L : LPat s Γb :=
    { nV := N
      τ := fun v => C.vx (φ v)
      virt := fun _ => false
      σ := fun e => C.ks (ψ e)
      fwd := fun e => decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e)))
      ρ := ρ
      rep := fun v => Classical.choose (rep_ex v)
      wf := hbwf
      bnd := H.bnd
      vdim := fun _ _ h => absurd h (by decide)
      nlt := fun v hv _ => C.vx_lt (by rw [hm]; exact H.φlt v hv)
      kind := fun v hv _ => hso4 _ (H.φlt v hv)
      sd := fun v hv _ => by
        show cov_roleSD (ρ v) = some (Γ.so v, if v < N then dlf_rd (ρ v) else Γ.dim v)
        rw [if_pos hv]; exact (dimle v hv).2.1
      elt := fun e he _ => C.ks_lt _ (by rw [hlen]; exact H.ψlt e he)
      eh := fun e he _ => C.sE_half (by rw [hlen]; exact H.ψlt e he)
      ea := fun e he _ => by
        show (C.sE (ψ e)).a = _
        rcases (hsk e he).1 with h | h
        · simp only [h, decide_true, if_true]; rfl
        · rw [show decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e))) = false by
            rw [h.1]; simp only [decide_eq_false_iff_not]; exact Ne.symm (hsk e he).2]
          simp only [Bool.false_eq_true, if_false]; exact h.1
      eb := fun e he _ => by
        show (C.sE (ψ e)).b = _
        rcases (hsk e he).1 with h | h
        · simp only [h, decide_true, if_true]; rfl
        · rw [show decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e))) = false by
            rw [h.1]; simp only [decide_eq_false_iff_not]; exact Ne.symm (hsk e he).2]
          simp only [Bool.false_eq_true, if_false]; exact h.2
      ra := fun e he _ => by
        have hψ : ψ e < (dtilde M).edges.length := by rw [hlen]; exact H.ψlt e he
        rcases (hsk e he).1 with h | h
        · rw [show decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e))) = true by simp [h]]
          simp only [if_true]
          obtain ⟨ρ', r1, r2⟩ := hrole e he _ (Or.inl rfl)
          refine ⟨ρ', ?_, r2⟩
          show roleOf (kindAt s (C.sE (ψ e)).a) (C.sE (ψ e)).ra = _
          rw [← C.crep_a hψ h.1, h.1]; exact r1
        · rw [show decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e))) = false by
            rw [h.1]; simp only [decide_eq_false_iff_not]; exact Ne.symm (hsk e he).2]
          simp only [Bool.false_eq_true, if_false]
          obtain ⟨ρ', r1, r2⟩ := hrole e he _ (Or.inr rfl)
          refine ⟨ρ', ?_, r2⟩
          show roleOf (kindAt s (C.sE (ψ e)).a) (C.sE (ψ e)).ra = _
          rw [← C.crep_a hψ h.1, h.1]; exact r1
      rb := fun e he _ => by
        have hψ : ψ e < (dtilde M).edges.length := by rw [hlen]; exact H.ψlt e he
        rcases (hsk e he).1 with h | h
        · rw [show decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e))) = true by simp [h]]
          simp only [if_true]
          obtain ⟨ρ', r1, r2⟩ := hrole e he _ (Or.inr rfl)
          refine ⟨ρ', ?_, r2⟩
          show roleOf (kindAt s (C.sE (ψ e)).b) (C.sE (ψ e)).rb = _
          rw [← C.crep_b hψ h.2, h.2]; exact r1
        · rw [show decide ((C.sE (ψ e)).a = C.vx (φ (Γ.eso e))) = false by
            rw [h.1]; simp only [decide_eq_false_iff_not]; exact Ne.symm (hsk e he).2]
          simp only [Bool.false_eq_true, if_false]
          obtain ⟨ρ', r1, r2⟩ := hrole e he _ (Or.inl rfl)
          refine ⟨ρ', ?_, r2⟩
          show roleOf (kindAt s (C.sE (ψ e)).b) (C.sE (ψ e)).rb = _
          rw [← C.crep_b hψ h.2, h.2]; exact r1
      inj := fun e he e' he' _ _ h => H.ψinj e he e' he'
        (C.ks_inj _ (by rw [hlen]; exact H.ψlt e he) _ (by rw [hlen]; exact H.ψlt e' he') h)
      leaf := fun _ _ h => absurd h (by decide)
      leaf_inj := fun _ _ _ _ h => absurd h (by decide)
      rep_lt := fun v hv _ => by
        obtain ⟨h1, h2⟩ := Classical.choose_spec (rep_ex v) hv
        exact ⟨h1, rfl, h2⟩ }
  refine L.exWitness D hfs hff hD (L.uni_of_D4Uniform D hfs hU) W' ?_ ?_
  · intro sn hsn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn
    obtain ⟨a1, a2, a3, a4, a5⟩ := H.prOK p hp
    have hd1 : Γb.dim p.1 = 7 := by
      show (if p.1 < N then dlf_rd (ρ p.1) else Γ.dim p.1) = 7
      rw [if_pos a1]; show dlf_rd (dlf_ρ ρ0 φ cp p.1) = 7; unfold dlf_ρ; rw [if_pos a3]; rfl
    have hd2 : Γb.dim p.2 = 8 := by
      show (if p.2 < N then dlf_rd (ρ p.2) else Γ.dim p.2) = 8
      rw [if_pos a2]; show dlf_rd (dlf_ρ ρ0 φ cp p.2) = 8
      unfold dlf_ρ; rw [if_neg (by omega), if_pos a4]; rfl
    have hmx := H.cpmx _ a1 (by omega)
    refine tk_sn7m L (by show dlf_ρ ρ0 φ cp p.1 = _; unfold dlf_ρ; rw [if_pos a3])
      (by show dlf_ρ ρ0 φ cp p.2 = _; unfold dlf_ρ; rw [if_neg (by omega), if_pos a4]) hd1 hd2
      ⟨by simp, ?_, ?_, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h; rw [h] at a3; omega
    · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
    · intro v hv
      show v ∈ [p.1, p.2] ↔ (false = false ∧ std v = false ∧ C.vx (φ v) = C.vx (φ p.1))
      have e1 : v ∈ [p.1, p.2] ↔ (v = p.1 ∨ v = p.2) := by simp
      rw [e1, a5 v hv, H.std v hv]
      have hl1 := H.φlt v hv
      have hl2 := H.φlt _ a1
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨rfl, by simp [h1], by rw [h2]⟩
      · rintro ⟨-, h1, h2⟩
        refine ⟨by simpa using h1, C.vx_inj (by rw [hm]; exact hl1) (by rw [hm]; exact hl2) h2⟩
    · show ∀ f ∈ kindFacs (C.K (φ p.1)), ng f ≤ 49
      rw [(hmxT _ (H.φlt _ a1) hmx).2]; exact dlf_ng_B3
  · intro v hv _ hs
    have hc : cp v ≠ 0 := by
      intro h; rw [H.std v hv, h] at hs; cases hs
    obtain ⟨p, hp, hvp⟩ := H.cov v hv hc
    refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    rcases hvp with rfl | rfl <;> simp

end

end N2.HU
