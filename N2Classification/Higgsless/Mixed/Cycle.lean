import N2Classification.Higgsless.Mixed.Split
import N2Classification.Higgsless.Cover.Cycle

/-!
# Mixed-triality `SO(8)` cycles (`mec_`)

* `CovLoop.mec_trk`: a placed loop (`CovLoop`) as a `TrkPat` on `loopQ k (2n+2) (2n)`.
* `CovLoop.mec_witness`: **every** realisation of a placed loop has a Higgs witness (no
  `D4Uniform`): for `n = 3` by `TrkPat.mx_split` with the reference configuration `mlC`
  (`Q₀, iQ₀, Q₀, …`, `hl-exact`'s `ml_witness` block, whose moment `M₀` lies in the common
  equaliser of the three `8`s, so no transport is needed); for `n ≠ 3` no pattern node sits at
  `D 4`, so the placement is locally uniform and `loop_witness` applies.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem mec_orth_loopRole (n v : Nat) : trk_orth (cov_loopRole n v) = cov_loopRole n v := by
  unfold cov_loopRole; split <;> rfl

namespace CovLoop
variable {s : Skeleton} {n k : Nat} (L : CovLoop s n k)

theorem mec_ne : (loopQ k (2 * n + 2) (2 * n + 2 - 2)).ne = 2 * k := loopQ_ne _ _ _

/-- **The loop as a `TrkPat`.** -/
def mec_trk : TrkPat s (loopQ k (2 * n + 2) (2 * n + 2 - 2)) where
  nV := 2 * k
  τ := L.τ
  σ := L.τ
  fwd e := e % 2 == 0
  ρ v := cov_loopRole n v
  rep v := v
  wf := L.pat.wf
  bnd := L.pat.bnd
  nlt := L.nlt
  kind := L.kind
  sd v _ := by
    have := L.hn
    unfold cov_loopRole loopQ
    by_cases h : v % 2 = 0 <;> simp [h, cov_roleSD] <;> omega
  elt e he := L.elt e (by rwa [mec_ne] at he)
  eh e he := L.eh e (by rwa [mec_ne] at he)
  ea e he := by
    rw [mec_ne] at he
    rw [loopQ_eso _ _ _ he, loopQ_esp _ _ _ he, L.ea e he]
    unfold loopEdge
    by_cases h : e % 2 = 0 <;> simp [h]
  eb e he := by
    rw [mec_ne] at he
    rw [loopQ_eso _ _ _ he, loopQ_esp _ _ _ he, L.eb e he]
    unfold loopEdge
    by_cases h : e % 2 = 0
    · simp [h, cov_succ_mod_even he h]
    · simp [h]
  ra e he := by
    rw [mec_ne] at he
    refine ⟨cov_loopRole n e, ?_, ?_⟩
    · rw [L.ea e he]; exact L.era e he
    · rw [mec_orth_loopRole, loopQ_eso _ _ _ he, loopQ_esp _ _ _ he]
      unfold loopEdge
      by_cases h : e % 2 = 0 <;> simp [h]
  rb e he := by
    rw [mec_ne] at he
    refine ⟨cov_loopRole n ((e + 1) % (2 * k)), ?_, ?_⟩
    · rw [L.eb e he]; exact L.erb e he
    · rw [mec_orth_loopRole, loopQ_eso _ _ _ he, loopQ_esp _ _ _ he]
      unfold loopEdge
      by_cases h : e % 2 = 0
      · simp [h, cov_succ_mod_even he h]
      · simp [h]
  inj e he e' he' h := L.inj e (by rwa [mec_ne] at he) e' (by rwa [mec_ne] at he') h
  rep_lt v hv := by
    refine ⟨by rw [mec_ne]; exact hv, ?_⟩
    rw [loopQ_eso _ _ _ hv, loopQ_esp _ _ _ hv]
    unfold loopEdge
    by_cases h : v % 2 = 0 <;> simp [h]

end CovLoop

/-! ## The reference configuration `mlC` on `loopQ k 8 6` -/

theorem mec_dim (k v : Nat) : (loopQ k 8 6).dim v = if v % 2 = 0 then 8 else 6 := rfl

theorem mec_emom (k : Nat) {e : Nat} (he : e < 2 * k) (v a b : Nat) :
    emom (loopQ k 8 6) mlC v e a b =
      (if (loopEdge k e).1 = v then mlM (e % 2) a b else 0) +
      (if (loopEdge k e).2 = v then mlN (e % 2) a b else 0) := by
  unfold emom
  rw [loopQ_eso k 8 6 he, loopQ_esp k 8 6 he]
  have h1 : (loopEdge k e).2 % 2 = 1 := by
    unfold loopEdge; split <;> simp <;> omega
  have h2 : (loopEdge k e).1 % 2 = 0 := by
    unfold loopEdge; split
    · simp; omega
    · simp only; rw [Nat.mod_mod_of_dvd _ (by omega)]; omega
  have d1 : (loopQ k 8 6).dim (loopEdge k e).2 = 6 := by rw [mec_dim, if_neg (by omega)]
  have d2 : (loopQ k 8 6).dim (loopEdge k e).1 = 8 := by rw [mec_dim, if_pos h2]
  rw [d1, d2]
  rfl

theorem mec_flat (k : Nat) (hk : 1 ≤ k) : FFlat (loopQ k 8 6) mlC := by
  intro v a ha b hb
  unfold mom
  rw [loopQ_ne]
  rw [fsum_congr _ (fun e he => mec_emom k he v a b)]
  by_cases hv : v < 2 * k
  · by_cases hpar : v % 2 = 0
    · rw [mec_dim, if_pos hpar] at ha hb
      -- edges `v` (out) and the incoming odd edge
      let p' := if v = 0 then 2 * k - 1 else v - 1
      have hp' : p' < 2 * k := by simp only [p']; split <;> omega
      have hne : v ≠ p' := by simp only [p']; split <;> omega
      have hp'odd : p' % 2 = 1 := by simp only [p']; split <;> omega
      have hp'e : (loopEdge k p').1 = v := by
        unfold loopEdge; rw [if_neg (by omega)]
        show (p' + 1) % (2 * k) = v
        simp only [p']; split
        · next h0 => subst h0; rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
        · rw [show v - 1 + 1 = v by omega]; exact Nat.mod_eq_of_lt hv
      rw [fsum_two (p := v) (p' := p') hv hp' hne]
      · have e1 : (loopEdge k v).1 = v := by unfold loopEdge; rw [if_pos hpar]
        have e2 : (loopEdge k v).2 ≠ v := by unfold loopEdge; rw [if_pos hpar]; simp
        have e3 : (loopEdge k p').2 ≠ v := by
          unfold loopEdge; rw [if_neg (by omega)]; exact fun h => hne h.symm
        rw [if_pos e1, if_neg e2, if_pos hp'e, if_neg e3, hpar, hp'odd]
        have := ml_M1 a ha b hb; grind
      · intro e he h1 h2
        have g1 : (loopEdge k e).1 ≠ v := by
          unfold loopEdge; split
          · simp; omega
          · next ho =>
            simp only; intro h; apply h2
            simp only [p']
            rw [ml_succ_mod (by omega)] at h
            split at h
            · split <;> omega
            · split <;> omega
        have g2 : (loopEdge k e).2 ≠ v := by
          unfold loopEdge; split <;> simp <;> omega
        rw [if_neg g1, if_neg g2]; grind
    · rw [mec_dim, if_neg hpar] at ha hb
      rw [fsum_two (p := v - 1) (p' := v) (by omega) hv (by omega)]
      · have e1 : (loopEdge k (v - 1)).2 = v := by
          simp [loopEdge, show (v - 1) % 2 = 0 by omega]; omega
        have e2 : (loopEdge k v).2 = v := by simp [loopEdge, hpar]
        have f1 : (loopEdge k (v - 1)).1 ≠ v := by
          simp [loopEdge, show (v - 1) % 2 = 0 by omega]; omega
        have f2 : (loopEdge k v).1 ≠ v := by
          simp only [loopEdge, hpar, if_false]
          intro h; have := Nat.mod_mod_of_dvd (v + 1) (show 2 ∣ 2 * k by omega)
          rw [h] at this; omega
        rw [if_pos e1, if_neg f1, if_pos e2, if_neg f2, show (v - 1) % 2 = 0 by omega,
          show v % 2 = 1 by omega]
        have := ml_N a ha b hb; grind
      · intro e he h1 h2
        have g1 : (loopEdge k e).1 ≠ v := by
          unfold loopEdge; split
          · simp; omega
          · simp only; intro h; have := Nat.mod_mod_of_dvd (e + 1) (show 2 ∣ 2 * k by omega)
            rw [h] at this; omega
        have g2 : (loopEdge k e).2 ≠ v := by
          unfold loopEdge; split <;> simp <;> omega
        rw [if_neg g1, if_neg g2]; grind
  · refine fsum_eq_zero _ fun e he => ?_
    have g1 : (loopEdge k e).1 ≠ v := by
      unfold loopEdge; split
      · simp; omega
      · simp only; have := Nat.mod_lt (e + 1) (show 0 < 2 * k by omega); omega
    have g2 : (loopEdge k e).2 ≠ v := by
      unfold loopEdge; split <;> simp <;> omega
    rw [if_neg g1, if_neg g2]; grind

theorem mec_gen_tr (p l A : Nat) (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (mlM p)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mlM p)) := by
  by_cases hp : p = 0
  · subst hp; exact ml_gen_tr l A hA
  · have : mlM p = mlM 1 := by unfold mlM mlCp; simp [hp]
    rw [this, ml_tr_neg, ml_tr_neg, ml_gen_tr l A hA]

theorem mec_inv (k : Nat) (hk : 1 ≤ k) :
    wtrace (loopQ k 8 6) mlC ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩] ≠ 0 := by
  have a1 : (loopQ k 8 6).eso 0 = 0 := by rw [loopQ_eso _ _ _ (by omega)]; rfl
  have a2 : (loopQ k 8 6).esp 0 = 1 := by rw [loopQ_esp _ _ _ (by omega)]; rfl
  have b1 : (mlQ 1).eso 0 = 1 := by rw [mlQ_eso (by omega)]; simp [mlEdge]
  have b2 : (mlQ 1).esp 0 = 2 := by rw [mlQ_esp (by omega)]; simp [mlEdge]
  have hag : ∀ t ∈ (⟨0, true⟩ : Step) :: [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩],
      StepAgree (loopQ k 8 6) (mlQ 1) mlC mlC t := by
    intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp [Step.src, Step.tgt, a1, a2, b1, b2, mec_dim, mlQ_dim] <;> rfl
  rw [wtrace_congr2 _ _ _ _ _ _ hag]
  exact ml_ne

namespace CovLoop
variable {s : Skeleton} {n k : Nat} (L : CovLoop s n k)

/-- `soV N` at `D 4` forces `N = 8`. -/
theorem mec_soV_D4 {N : Nat} {w : List Nat} (h : Role.soV N ∈ roles (.D 4) w) : N = 8 := by
  simp [roles] at h; omega

/-- For `n ≠ 3` no pattern node of a placed loop sits at `D 4`. -/
theorem mec_not_D4 (hn3 : n ≠ 3) {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) {v : Nat} (hv : v < 2 * k) :
    fs.getD (D.φ (L.mec_trk.τ v)) .G2 ≠ .D 4 := by
  intro h4
  have r := L.mec_trk.rep_lt v hv
  have hend : TrkPat.IsEnd (Γ := loopQ k (2 * n + 2) (2 * n + 2 - 2)) (L.mec_trk.rep v) v := by
    rcases r.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have m := (L.mec_trk.at_end D hfs r.1 hend).2
  rw [h4] at m
  change cov_loopRole n v ∈ _ at m
  unfold cov_loopRole at m
  split at m
  · have := mec_soV_D4 m; omega
  · simp [roles] at m

include L in
/-- **Every realisation of a placed loop has a Higgs witness** (any `8`s at the `SO(8)`s). -/
theorem mec_witness {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  have hk := L.hk
  by_cases hn3 : n = 3
  · subst hn3
    have hΓ : loopQ k (2 * 3 + 2) (2 * 3 + 2 - 2) = loopQ k 8 6 := rfl
    refine L.mec_trk.mx_split D hfs hff ?_ mlC (hΓ ▸ mec_flat k (by omega)) (fun e _ => mlC e)
      ?_ (fun _ _ _ _ _ _ _ => rfl) (e₀ := 0) (by rw [mec_ne]; omega) (fun _ => rfl)
      (hΓ ▸ mec_inv k (by omega))
    · intro e he
      rw [mec_ne] at he
      show cov_loopRole 3 _ = _
      rw [loopQ_eso _ _ _ he]
      unfold cov_loopRole loopEdge
      split
      · simp [*]
      · rw [if_pos (by rw [Nat.mod_mod_of_dvd _ (by omega)]; omega)]
    · intro e he l A hA
      rw [mec_ne] at he
      have hd : (loopQ k (2 * 3 + 2) (2 * 3 + 2 - 2)).dim
          ((loopQ k (2 * 3 + 2) (2 * 3 + 2 - 2)).esp e) = 6 := by
        rw [loopQ_esp _ _ _ he]; show (if _ then 8 else 6) = 6
        unfold loopEdge; split <;> simp <;> omega
      rw [hd]
      exact mec_gen_tr (e % 2) l A hA
  · have hu : L.mec_trk.Uni D := by
      intro e he _ _ v hv _ h4
      exact absurd h4 (L.mec_not_D4 hn3 D hfs (L.mec_trk.end_lt he hv))
    exact L.mec_trk.witness D hfs hff hu
      (loop_witness k (2 * n + 2) (by omega) (by have := L.hn; omega) (by omega))

end CovLoop

/-! ## The double edge `SO(8) × USp(6)` (`soUspLoop 3 1`)

The full skeleton edge is realised by two half-hypers `h₁ ≠ h₂`; the pattern is `mlQ 1`
(`SO(8)` copies `0` (edge `1`, hyper `h₂`) and `1` (edge `0`, hyper `h₁`), `USp(6)` node `2`),
placed directly as a `CPat`; `mx_witness` with `Q = Q₀ = mlC`. -/

theorem mec_l31_kind0 : kindAt (soUspLoop 3 1) 0 = .fac (.D 4) := by
  rw [Catalogue.kindAt_eq, soUsp_node 3 1 0 (by omega)]; rfl
theorem mec_l31_kind1 : kindAt (soUspLoop 3 1) 1 = .fac (.C 3) := by
  rw [Catalogue.kindAt_eq, soUsp_node 3 1 1 (by omega)]; rfl

theorem mec_mlQ1_e : (mlQ 1).eso 0 = 1 ∧ (mlQ 1).esp 0 = 2 ∧ (mlQ 1).eso 1 = 0 ∧
    (mlQ 1).esp 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mlQ_eso (by omega)]; rfl
  · rw [mlQ_esp (by omega)]; rfl
  · rw [mlQ_eso (by omega)]; rfl
  · rw [mlQ_esp (by omega)]; rfl

theorem mec_mlQ1_ne : (mlQ 1).ne = 2 := mlQ_ne

/-- The two half-hypers of the double edge. -/
theorem mec_l31_hypers {fs : List Factor} {c : List SHyper} (hff : FlavorFree fs c)
    (D : RealData (soUspLoop 3 1) fs c) :
    ∃ h₁ h₂, h₁ ∈ c ∧ h₂ ∈ c ∧ h₁ ≠ h₂ ∧
      EdgeHyp fs D.φ D.ψ (soUspLoop 3 1) ⟨0, 1, soRep 3, .F, false⟩ h₁ ∧
      EdgeHyp fs D.φ D.ψ (soUspLoop 3 1) ⟨0, 1, soRep 3, .F, false⟩ h₂ := by
  have he : (⟨0, 1, soRep 3, .F, false⟩ : Edge) ∈ (soUspLoop 3 1).edges := by simp [soUspLoop]
  rw [← D.hR] at he
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he
  have hmem := edge_hypers_mem (fs := fs) (s := soUspLoop 3 1) D.hc hp
  rcases D.real p hp with ⟨h, hs, hh, _⟩ | ⟨h₁, h₂, hs, _, _, _, hE₁, hE₂⟩
  · have := hff.1 h (hmem h (by rw [hs]; exact List.mem_singleton_self _))
    rw [hh, hpe] at this; exact absurd this (by decide)
  · have hnd := edge_hypers_nodup D.hc hff.2 hp
    rw [hs] at hnd
    have hne : h₁ ≠ h₂ := by intro e; subst e; simp at hnd
    rw [hpe] at hE₁ hE₂
    exact ⟨h₁, h₂, hmem h₁ (by rw [hs]; simp), hmem h₂ (by rw [hs]; simp), hne, hE₁, hE₂⟩

theorem mec_l31_edge {fs : List Factor} {φ ψ : Nat → Nat} {h : SHyper}
    (hE : EdgeHyp fs φ ψ (soUspLoop 3 1) ⟨0, 1, soRep 3, .F, false⟩ h) :
    Valid (gaugeOf fs) h ∧ Gon2 (gaugeOf fs) h (φ 0) (φ 1) ∧
      Role.soV 8 ∈ roles (fs.getD (φ 0) .G2) (wAt h (φ 0)) ∧
      Role.uspF 3 ∈ roles (fs.getD (φ 1) .G2) (wAt h (φ 1)) := by
  obtain ⟨hv, hE⟩ := hE
  simp only [mec_l31_kind1] at hE
  rw [if_neg (by decide)] at hE
  obtain ⟨g, ⟨ρa, hka, hra⟩, ⟨ρb, hkb, hrb⟩⟩ := hE
  simp only [mec_l31_kind0] at hka hkb
  have e1 : ρa = .soV 8 := by
    have : roleOf (.fac (.D 4)) (soRep 3) = some (.soV 8) := rfl
    rw [this] at hka; cases hka; rfl
  have e2 : ρb = .uspF 3 := by
    have : roleOf (.fac (.C 3)) .F = some (.uspF 3) := rfl
    rw [this] at hkb; cases hkb; rfl
  subst e1 e2
  exact ⟨hv, g, hra, hrb⟩

/-- **The double edge `SO(8) × USp(6)` has a Higgs witness**, for every realisation (the two
half-hypers may use any two `8`s). -/
theorem mec_loop31_witness {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (soUspLoop 3 1) fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨h₁, h₂, m1, m2, hne, E1, E2⟩ := mec_l31_hypers hff D
  obtain ⟨v1, g1, ra1, rb1⟩ := mec_l31_edge E1
  obtain ⟨v2, g2, ra2, rb2⟩ := mec_l31_edge E2
  obtain ⟨E0s, E0p, E1s, E1p⟩ := mec_mlQ1_e
  have hφ0 : D.φ 0 < fs.length := by simpa [gaugeOf] using g1.2.1
  have hφ1 : D.φ 1 < fs.length := by simpa [gaugeOf] using g1.2.2.1
  have hD4 : fs.getD (D.φ 0) .G2 = .D 4 := (mx_soV8 ra1).1
  have hC : fs.getD (D.φ 1) .G2 ≠ .D 4 := TrkPat.mx_not_D4' rb1 (d := 6) rfl
  have wb : wAt h₂ (D.φ 1) = wAt h₁ (D.φ 1) := cov_role_uniq hC rb2 rb1 rfl
  have he2 : ∀ e < (mlQ 1).ne, e = 0 ∨ e = 1 := fun e he => by rw [mec_mlQ1_ne] at he; omega
  let slot : Nat → Nat := fun v => if v = 2 then D.φ 1 else D.φ 0
  let wt : Nat → List Nat := fun v =>
    if v = 0 then wAt h₂ (D.φ 0) else if v = 1 then wAt h₁ (D.φ 0) else wAt h₁ (D.φ 1)
  let hyp : Nat → SHyper := fun e => if e = 0 then h₁ else h₂
  have hdim : ∀ v, (mlQ 1).dim v = if v % 3 = 2 then 6 else 8 := fun _ => rfl
  have hso : ∀ v, (mlQ 1).so v = (v % 3 != 2) := fun _ => rfl
  let P : CPat (mlQ 1) fs c :=
    { nV := 3
      slot := slot
      wt := wt
      hyp := hyp
      wf := mlQ_wf (by omega)
      bnd := fun e he => by rcases he2 e he with rfl | rfl <;> simp [E0s, E0p, E1s, E1p]
      slot_le := fun v _ => by simp only [slot]; split <;> omega
      virt := fun v _ h => by simp only [slot] at h; split at h <;> omega
      mem := fun e he => by rcases he2 e he with rfl | rfl <;> simp [hyp, m1, m2]
      inj := fun e he e' he' h => by
        rcases he2 e he with rfl | rfl <;> rcases he2 e' he' with rfl | rfl <;>
          simp_all [hyp]
      ends := fun e he => by
        rcases he2 e he with rfl | rfl <;> simp [slot, E0s, E0p, E1s, E1p, g1.1]
      valid := fun e he => by rcases he2 e he with rfl | rfl <;> simp [hyp, v1, v2]
      half := fun e he => by rcases he2 e he with rfl | rfl <;> simp [hyp, hff.1 _ m1, hff.1 _ m2]
      w_so := fun e he _ => by rcases he2 e he with rfl | rfl <;> simp [hyp, slot, wt, E0s, E1s]
      w_sp := fun e he _ => by
        rcases he2 e he with rfl | rfl <;> simp [hyp, slot, wt, E0p, E1p, wb]
      triv := fun e he b hb h1 h2 => by
        rcases he2 e he with rfl | rfl
        · simp only [hyp, slot, E0s, E0p] at h1 h2 ⊢; simp at h1 h2 ⊢
          exact g1.2.2.2.2.2 b (by simpa [gaugeOf] using hb) h1 h2
        · simp only [hyp, slot, E1s, E1p] at h1 h2 ⊢; simp at h1 h2 ⊢
          exact g2.2.2.2.2.2 b (by simpa [gaugeOf] using hb) h1 h2
      role := fun v hv _ => by
        have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv3 with rfl | rfl | rfl
        · simp only [slot, wt, hdim, hso]
          exact cov_role_model (cov_adm hfs hφ0) ra2 rfl
        · simp only [slot, wt, hdim, hso]
          exact cov_role_model (cov_adm hfs hφ0) ra1 rfl
        · simp only [slot, wt, hdim, hso]
          exact cov_role_model (cov_adm hfs hφ1) rb1 rfl }
  refine mx_witness P mlStd mlC mlC ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
    ?_ ?_ ?_ ?_ ?_ (mx_closed1 _ _) ml_ne
  · intro v hv hs
    have : v = 0 ∨ v = 1 := by
      change v < 3 at hv; simp [mlStd] at hs; omega
    rcases this with rfl | rfl
    · refine ⟨rfl, rfl, hφ0, hD4, ?_⟩
      show Role.soV 8 ∈ roles (.D 4) (wAt h₂ (D.φ 0)); rw [← hD4]; exact ra2
    · refine ⟨rfl, rfl, hφ0, hD4, ?_⟩
      show Role.soV 8 ∈ roles (.D 4) (wAt h₁ (D.φ 0)); rw [← hD4]; exact ra1
  · intro v hv hs r hr t ht
    have : v = 2 := by change v < 3 at hv; simp [mlStd] at hs; omega
    subst this
    exact ml_mom_sp (k := 1) (by omega) (j := 0) (by omega) r t hr ht
  · intro e he _ A hA
    rcases he2 e he with rfl | rfl
    · rw [E0p]; exact mec_gen_tr 0 _ A hA
    · rw [E1p]; exact mec_gen_tr 1 _ A hA
  · intro a _ r hr t ht
    rw [mec_mlQ1_ne]
    show fsum 0 _ + _ + _ = 0
    simp only [fsum_zero, E0s, E1s, E0p, E1p]
    have d2 : (mlQ 1).dim 2 = 6 := rfl
    have c1 : (mlStd 1) = false := rfl
    have c0 : (mlStd 0) = false := rfl
    have s1 : P.slot 1 = D.φ 0 := rfl
    have s0 : P.slot 0 = D.φ 0 := rfl
    rw [d2, c1, c0, s1, s0]
    by_cases ha : D.φ 0 = a
    · rw [if_pos ⟨ha, rfl⟩, if_pos ⟨ha, rfl⟩]
      have := ml_M1 r hr t ht
      show (0 : GI) + mlM 0 r t + mlM 1 r t = 0
      grind
    · rw [if_neg (fun h => ha h.1), if_neg (fun h => ha h.1)]; grind
  · refine ⟨by rw [mec_mlQ1_ne]; exact Nat.zero_lt_two, fun t ht => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rw [mec_mlQ1_ne]; rcases ht with rfl | rfl | rfl <;> exact Nat.zero_lt_two

/-- **`MixedSO8Cyc` holds**: every flavor-free cycle content has a Higgs witness. -/
theorem mec_cycle_witness {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (h : FFCycle fs c) : HasHiggsWitness fs c := by
  obtain ⟨s, hs, hR⟩ := h
  rcases hs with ⟨n, k, hn2, hk, rfl⟩ | rfl | ⟨w, hw, hm, ht, rfl⟩
  · exact (cov_soUspLoopL n k hn2 hk).mec_witness hfs hff hR
  · exact mec_loop31_witness hfs hff hR
  · obtain ⟨sh, hsh⟩ := cov_mix_sh hm ht hw
    exact (cov_mixLoopL w sh hw (cov_mix_even hm ht (by omega)) hsh).mec_witness hfs hff hR

end N2.HU
