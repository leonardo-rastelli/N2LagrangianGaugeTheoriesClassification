import N2Classification.Higgsless.DTilde.Place
import N2Classification.Higgsless.DTilde.LeafW

/-!
# Split `D̃` variants (`dlf_`)

An end of `D̃_{M+4}` is regular (`0`) or a mixed `SO(7)` whose two leaves are both spinor (`1`),
spinor/vector (`2`) or vector/spinor (`3`).  `dmx M c0 cM`: the mixed vertices; `dsp c0 cM`: the
spinor leaf edges.  `DPlC`: the decidable part of `DPl` (concrete placements are checked by
`decide`); `dlf_fam`: a base placement with an insertion edge gives every length `M0 + 2k`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

def dmx (M c0 cM a : Nat) : Bool := (a == 0 && c0 != 0) || (a == M && cM != 0)
def dsp (c0 cM p : Nat) : Bool :=
  (p == 0 && (c0 == 1 || c0 == 2)) || (p == 1 && (c0 == 1 || c0 == 3)) ||
    (p == 2 && (cM == 1 || cM == 2)) || (p == 3 && (cM == 1 || cM == 3))

/-- The decidable part of `DPl`. -/
def DPlC (M : Nat) (b0 : Bool) (mx sp : Nat → Bool) (Γ : OSQ) (std : Nat → Bool)
    (prs : List (Nat × Nat)) (N : Nat) (φ ψ cp : Nat → Nat) : Prop :=
  (∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) ∧
  (∀ e < Γ.ne, ψ e < M + 4) ∧
  (∀ e < Γ.ne, ∀ e' < Γ.ne, ψ e = ψ e' → e = e') ∧
  (∀ e < Γ.ne, pE (dtilde M) (ψ e) = (φ (Γ.eso e), φ (Γ.esp e)) ∨
    pE (dtilde M) (ψ e) = (φ (Γ.esp e), φ (Γ.eso e))) ∧
  (∀ e < Γ.ne, dtT b0 M (φ (Γ.eso e)) = true ∧ dtT b0 M (φ (Γ.esp e)) = false) ∧
  (∀ v < N, φ v < M + 5) ∧
  (∀ v < N, ∃ e < Γ.ne, Γ.eso e = v ∨ Γ.esp e = v) ∧
  (∀ v < N, std v = (cp v == 0)) ∧
  (∀ v < N, cp v ≠ 0 → mx (φ v) = true) ∧
  (∀ e < Γ.ne, mx (φ (Γ.eso e)) = true →
    cp (Γ.eso e) ≠ 0 ∧ (cp (Γ.eso e) = 2 ↔ sp (ψ e) = true)) ∧
  (∀ v < N, (cp v = 0 → Γ.dim v ≤ if φ v ≤ M then 4 else 2) ∧
    (cp v = 1 → Γ.dim v = 7) ∧ (cp v = 2 → Γ.dim v = 8) ∧ cp v ≤ 2) ∧
  (∀ p ∈ prs, p.1 < N ∧ p.2 < N ∧ cp p.1 = 1 ∧ cp p.2 = 2 ∧
    ∀ w < N, (w = p.1 ∨ w = p.2) ↔ (cp w ≠ 0 ∧ φ w = φ p.1)) ∧
  (∀ v < N, cp v ≠ 0 → ∃ p ∈ prs, v = p.1 ∨ v = p.2)

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
instance (M : Nat) (b0 : Bool) (mx sp : Nat → Bool) (Γ : OSQ) (std : Nat → Bool)
    (prs : List (Nat × Nat)) (N : Nat) (φ ψ cp : Nat → Nat) :
    Decidable (DPlC M b0 mx sp Γ std prs N φ ψ cp) := by unfold DPlC; infer_instance

theorem DPl.of_C {M : Nat} {b0 : Bool} {mx sp : Nat → Bool} {Γ : OSQ} {std : Nat → Bool}
    {prs : List (Nat × Nat)} {N : Nat} {φ ψ cp : Nat → Nat} (hwf : Γ.WF)
    (h : DPlC M b0 mx sp Γ std prs N φ ψ cp) : DPl M b0 mx sp Γ std prs N φ ψ cp :=
  ⟨hwf, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem DPl.congr {M : Nat} {b0 : Bool} {mx sp mx' sp' : Nat → Bool} {Γ : OSQ} {std : Nat → Bool}
    {prs : List (Nat × Nat)} {N : Nat} {φ ψ cp : Nat → Nat} (H : DPl M b0 mx sp Γ std prs N φ ψ cp)
    (hmx : ∀ a < M + 5, mx a = mx' a) (hsp : ∀ p < M + 4, sp p = sp' p) :
    DPl M b0 mx' sp' Γ std prs N φ ψ cp where
  wf := H.wf
  bnd := H.bnd
  ψlt := H.ψlt
  ψinj := H.ψinj
  ends := H.ends
  ty := H.ty
  φlt := H.φlt
  inc := H.inc
  std := H.std
  cpmx v hv h := by rw [← hmx _ (H.φlt v hv)]; exact H.cpmx v hv h
  mxcp e he h := by
    rw [← hmx _ (H.φlt _ (H.bnd e he).1)] at h
    rw [← hsp _ (H.ψlt e he)]; exact H.mxcp e he h
  dim := H.dim
  prOK := H.prOK
  cov := H.cov

theorem dlf_imx_dmx {M0 i k c0 cM : Nat} (hi : i < M0) (a : Nat) :
    dlf_imx (dmx M0 c0 cM) i k a = dmx (M0 + 2 * k) c0 cM a := by
  unfold dlf_imx dmx
  by_cases h1 : a ≤ i
  · rw [if_pos h1]
    have : (a == M0) = false := by simp; omega
    have : (a == M0 + 2 * k) = false := by simp; omega
    simp [*]
  · rw [if_neg h1]
    by_cases h2 : a ≤ i + 2 * k
    · rw [if_pos h2]
      have : (a == 0) = false := by simp; omega
      have : (a == M0 + 2 * k) = false := by simp; omega
      simp [*]
    · rw [if_neg h2]
      have : (a - 2 * k == 0) = false := by simp; omega
      have : (a == 0) = false := by simp; omega
      have e : (a - 2 * k == M0) = (a == M0 + 2 * k) := by
        by_cases h : a = M0 + 2 * k
        · simp [h]
        · have : (a == M0 + 2 * k) = false := by simp [h]
          rw [this]; simp; omega
      simp [*]

theorem dsp_ge4 {c0 cM p : Nat} (hp : 4 ≤ p) : dsp c0 cM p = false := by
  unfold dsp
  have : (p == 0) = false := by simp; omega
  have : (p == 1) = false := by simp; omega
  have : (p == 2) = false := by simp; omega
  have : (p == 3) = false := by simp; omega
  simp [*]

theorem dlf_isp_dsp {i k c0 cM : Nat} (p : Nat) :
    dlf_isp (dsp c0 cM) i k p = dsp c0 cM p := by
  unfold dlf_isp
  by_cases h1 : p < 4 + i
  · rw [if_pos h1]
  · rw [if_neg h1, dsp_ge4 (p := p) (by omega)]
    split
    · rfl
    · exact dsp_ge4 (by omega)

theorem dlf_dtT_0 (b0 : Bool) (M : Nat) : dtT b0 M 0 = b0 := by rw [dtT_path (by omega)]; rfl
theorem dlf_dtT_M (b0 : Bool) (M : Nat) : dtT b0 M M = if M % 2 = 0 then b0 else !b0 :=
  dtT_path (Nat.le_refl M)

/-- The variant statement at one length. -/
def DVar (M : Nat) (b0 : Bool) (c0 cM : Nat) : Prop :=
  ∃ (Γ : OSQ) (std : Nat → Bool) (prs : List (Nat × Nat)) (N : Nat) (φ ψ cp : Nat → Nat),
    DPl M b0 (dmx M c0 cM) (dsp c0 cM) Γ std prs N φ ψ cp ∧
    Nonempty (ExWitness Γ std (dlf_sns prs))

/-- **A base with an insertion edge gives every length `M0 + 2k`.** -/
theorem dlf_fam {M0 : Nat} {b0 : Bool} {c0 cM : Nat} {Γ : OSQ} {std : Nat → Bool}
    {prs : List (Nat × Nat)} {N : Nat} {φ ψ cp : Nat → Nat}
    (H : DPl M0 b0 (dmx M0 c0 cM) (dsp c0 cM) Γ std prs N φ ψ cp)
    (W : ExWitness Γ std (dlf_sns prs)) {e0 i : Nat}
    (P : ∀ k, 1 ≤ k → ExWitness (insQ Γ e0 N k) (mx_insStd std N) (dlf_sns prs))
    (he0 : e0 < Γ.ne) (hψ0 : ψ e0 = 4 + i) (hi : i < M0)
    (hc : cp (Γ.eso e0) = 0 ∧ cp (Γ.esp e0) = 0) (k : Nat) :
    DVar (M0 + 2 * k) b0 c0 cM := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Γ, std, prs, N, φ, ψ, cp, H, ⟨W⟩⟩
  · exact ⟨_, _, _, _, _, _, _, (dlf_DPl_ins H he0 hψ0 hi hk hc).congr
      (fun a _ => dlf_imx_dmx hi a) (fun p _ => dlf_isp_dsp p), ⟨P k hk⟩⟩

end N2.HU
