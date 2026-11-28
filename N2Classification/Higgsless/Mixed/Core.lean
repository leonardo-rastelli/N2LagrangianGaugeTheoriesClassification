import N2Classification.Higgsless.Cover.TrunkPat
import N2Classification.Higgsless.Witness.ExLoop8P
import N2Classification.Higgsless.Witness.Insert

/-!
# Triality-mixed `SO(8)` nodes: the transport principle (`mx_`)

A realisation may let an `SO(8)` factor act on different half-hypers through different `8`s
(`8_v`, `8₊`, `8₋`, labels `0, 1, 2`: `mx_lab`).  In a pattern quiver such a node is a set of
**copies** (pattern nodes at the same factor, one per `8` used, or one per edge), each with the
content's generators `ρ_l(T_A)` (`mx_gen`: they are `ml_so8Gen l A`).

**Transport.**  Let `Q₀` be a configuration of the pattern in which every `SO(8)` group is treated
as a vector node (`Q₀`'s edge moments `soC(Q₀ e)` sum to zero over the edges at each `SO(8)`
factor: `hbase`).  If the actual configuration `Q` satisfies, edge by edge,
`tr(ρ_{l}(T_A) · soC(Q e)) = tr(ρ_v(T_A) · soC(Q₀ e))` for the label `l` of the edge's copy
(`htr`), then every `SO(8)` F-term of `Q` equals the vector F-term of `Q₀`, which vanishes.
This is `mx_witness`: with the ordinary F-terms at the other nodes and a closed walk with
non-zero trace it gives `HasHiggsWitness`, for **any** assignment of `8`s.

Such transports exist edge by edge when `soC(Q₀ e)` is a minimal nilpotent of `so(8)` (an
isotropic `USp(2)`-type edge; the minimal orbit is triality invariant), or when `soC(Q₀ e)` lies
in the common equaliser `E = {M : tr(ρ_l(T)M) independent of l}` (a 2-dimensional Cartan of a
`g₂`; then `Q = Q₀`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The three `8`s -/

/-- Label of an `8` of `SO(8)`: `8_v ↦ 0`, `8₊ = [0,0,0,1] ↦ 1`, `8₋ = [0,0,1,0] ↦ 2`. -/
def mx_lab (w : List Nat) : Nat := if w = [0, 0, 0, 1] then 1 else if w = [0, 0, 1, 0] then 2 else 0

theorem mx_soV8 {f : Factor} {w : List Nat} (h : Role.soV 8 ∈ roles f w) :
    f = .D 4 ∧ (w = [1, 0, 0, 0] ∨ w = [0, 0, 1, 0] ∨ w = [0, 0, 0, 1]) := by
  cases f with
  | B n => simp [roles] at h; omega
  | D n =>
    simp [roles] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain rfl : n = 4 := by omega
      exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr h⟩
  | _ => simp [roles] at h

/-- `ml_so8Gen` only distinguishes `0`, `1` and the rest. -/
theorem ml_so8Gen_ge2 {l : Nat} (h0 : l ≠ 0) (h1 : l ≠ 1) (A : Nat) : ml_so8Gen l A = ml_so8Gen 2 A := by
  unfold ml_so8Gen; simp [h0, h1]

theorem mx_d4p : ex_d4pRaw = d4p := by decide +kernel
theorem mx_d4m : ex_d4mRaw = d4m := by decide +kernel

/-- **The content's `SO(8)` generators are `ml_so8Gen`.** -/
theorem mx_gen {fs : List Factor} {a : Nat} (ha : a < fs.length) (hD : fs.getD a .G2 = .D 4)
    {w : List Nat} (hw : Role.soV 8 ∈ roles (.D 4) w) (A : Nat) :
    MEq 8 8 ((nodeM fs a w).gen A) (ml_so8Gen (mx_lab w) A) := by
  obtain ⟨-, hw⟩ := mx_soV8 hw
  unfold nodeM; rw [if_pos ha, hD]
  intro r _ s _
  rcases hw with rfl | rfl | rfl
  · rfl
  · show tget d4m A r s = ex_tget ex_d4mRaw A r s
    rw [mx_d4m]; rfl
  · show tget d4p A r s = ex_tget ex_d4pRaw A r s
    rw [mx_d4p]; rfl

/-! ## Traces and moment maps -/

theorem mx_tr_fsum (d n : Nat) (G : Mat GI) (F : Nat → Mat GI) :
    tr d (mmul d G (fun a b => fsum n (fun e => F e a b))) =
      fsum n (fun e => tr d (mmul d G (F e))) := by
  unfold tr mmul
  have h1 : (fsum d fun i => fsum d fun l => G i l * fsum n (fun e => F e l i)) =
      fsum d fun i => fsum d fun l => fsum n fun e => G i l * F e l i :=
    fsum_congr _ fun i _ => fsum_congr _ fun l _ => (fsum_mul_left _ _ _).symm
  rw [h1]
  rw [show (fsum d fun i => fsum d fun l => fsum n fun e => G i l * F e l i) =
      fsum d fun i => fsum n fun e => fsum d fun l => G i l * F e l i from
    fsum_congr _ fun i _ => fsum_comm _ _ _]
  exact fsum_comm _ _ _

theorem mx_tr_zero (d : Nat) (G X : Mat GI) (h : ∀ a < d, ∀ b < d, X a b = 0) :
    tr d (mmul d G X) = 0 := by
  unfold tr mmul
  exact fsum_eq_zero _ fun i hi => fsum_eq_zero _ fun l hl => by rw [h l hl i hi]; grind

theorem mx_mom_so {Γ : OSQ} (hΓ : Γ.WF) (Q : Config GI) {v : Nat} (hv : Γ.so v = true)
    (a b : Nat) : mom Γ Q v a b =
      fsum Γ.ne (fun e => if Γ.eso e = v then soC (Γ.dim (Γ.esp e)) (Q e) a b else 0) := by
  unfold mom
  refine fsum_congr _ fun e he => ?_
  rw [emom_eq]
  have : Γ.esp e ≠ v := fun h => by
    have := (hΓ.edge_types e he).2; rw [h, hv] at this; exact absurd this (by decide)
  rw [if_neg this]; grind

theorem mx_mom_sp {Γ : OSQ} (hΓ : Γ.WF) (Q : Config GI) {v : Nat} (hv : Γ.so v = false)
    (a b : Nat) : mom Γ Q v a b =
      fsum Γ.ne (fun e => if Γ.esp e = v then spC (Γ.dim (Γ.eso e)) (Q e) a b else 0) := by
  unfold mom
  refine fsum_congr _ fun e he => ?_
  rw [emom_eq]
  have : Γ.eso e ≠ v := fun h => by
    have := (hΓ.edge_types e he).1; rw [h, hv] at this; exact absurd this (by decide)
  rw [if_neg this]; grind

/-- At a `USp` node the moment map depends only on the `USp`-side moments `spC` of its edges. -/
theorem mx_mom_sp_congr {Γ : OSQ} (hΓ : Γ.WF) {Q Q' : Config GI} {v : Nat} (hv : Γ.so v = false)
    (h : ∀ e < Γ.ne, Γ.esp e = v → ∀ a < Γ.dim v, ∀ b < Γ.dim v,
      spC (Γ.dim (Γ.eso e)) (Q e) a b = spC (Γ.dim (Γ.eso e)) (Q' e) a b)
    {a b : Nat} (ha : a < Γ.dim v) (hb : b < Γ.dim v) : mom Γ Q v a b = mom Γ Q' v a b := by
  rw [mx_mom_sp hΓ Q hv, mx_mom_sp hΓ Q' hv]
  refine fsum_congr _ fun e he => ?_
  by_cases hh : Γ.esp e = v
  · rw [if_pos hh, if_pos hh, h e he hh a ha b hb]
  · rw [if_neg hh, if_neg hh]

theorem mx_tr_mom_so {Γ : OSQ} (hΓ : Γ.WF) (Q : Config GI) {v : Nat} (hv : Γ.so v = true)
    (d : Nat) (G : Mat GI) : tr d (mmul d G (mom Γ Q v)) =
      fsum Γ.ne (fun e => if Γ.eso e = v then tr d (mmul d G (soC (Γ.dim (Γ.esp e)) (Q e)))
        else 0) := by
  have : mom Γ Q v = fun a b => fsum Γ.ne (fun e =>
      (if Γ.eso e = v then soC (Γ.dim (Γ.esp e)) (Q e) else fun _ _ => 0) a b) := by
    funext a b; rw [mx_mom_so hΓ Q hv]; exact fsum_congr _ fun e _ => by split <;> rfl
  rw [this, mx_tr_fsum]
  refine fsum_congr _ fun e _ => ?_
  split
  · rfl
  · exact mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)

/-! ## The transport theorem -/

/-- **Mixed `SO(8)` nodes by transport.**  `std v = false` marks the `SO(8)` copies (any `8`s);
the other nodes have ordinary F-terms.  Every copy's F-term is reduced edge by edge (`htr`) to
the vector F-term of the reference configuration `Q₀`, which vanishes (`hbase`). -/
theorem mx_witness {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : CPat Γ fs c)
    (std : Nat → Bool) (Q Q0 : Config GI) (s : Step) (ss : List Step)
    (hns : ∀ v < P.nV, std v = false → Γ.so v = true ∧ Γ.dim v = 8 ∧ P.slot v < fs.length ∧
      fs.getD (P.slot v) .G2 = .D 4 ∧ Role.soV 8 ∈ roles (.D 4) (P.wt v))
    (hstd : ∀ v < P.nV, std v = true → ∀ r < Γ.dim v, ∀ t < Γ.dim v, mom Γ Q v r t = 0)
    (htr : ∀ e < Γ.ne, std (Γ.eso e) = false → ∀ A < 64,
      tr 8 (mmul 8 (ml_so8Gen (mx_lab (P.wt (Γ.eso e))) A) (soC (Γ.dim (Γ.esp e)) (Q e))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (Q0 e))))
    (hbase : ∀ a < fs.length, ∀ r < 8, ∀ t < 8, fsum Γ.ne (fun e =>
      if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then soC (Γ.dim (Γ.esp e)) (Q0 e) r t
      else 0) = 0)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) : HasHiggsWitness fs c := by
  refine P.hasWitness Q s ss hin hcl hne (P.toQModel.nodeFlat_of_tr std hstd ?_)
  intro a ha A hA
  let g : Nat → GI := fun e => tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (Q0 e)))
  have key : ∀ v < P.toQModel.nV, (if P.toQModel.slot v = a ∧ std v = false then
      tr (Γ.dim v) (mmul (Γ.dim v) (P.toQModel.Pi v A) (mom Γ Q v)) else 0) =
      fsum Γ.ne (fun e => if Γ.eso e = v ∧ P.slot v = a ∧ std v = false then g e else 0) := by
    intro v hv
    change v < P.nV at hv
    by_cases hc : P.slot v = a ∧ std v = false
    · rw [if_pos (show P.toQModel.slot v = a ∧ std v = false from hc)]
      obtain ⟨hso, hd, hsl, hD, hrole⟩ := hns v hv hc.2
      have hA64 : A < 64 := by
        have : fs.getD a .G2 = .D 4 := by rw [← hc.1]; exact hD
        rw [this] at hA; exact hA
      have hPi : MEq 8 8 (P.toQModel.Pi v A) (ml_so8Gen (mx_lab (P.wt v)) A) := by
        unfold QModel.Pi; rw [if_pos hso]; exact mx_gen hsl hD hrole A
      rw [hd, tr_congr (mmul_congr hPi (MEq.refl _ _ _)), mx_tr_mom_so P.wf Q hso]
      refine fsum_congr _ fun e he => ?_
      by_cases he' : Γ.eso e = v
      · rw [if_pos he', if_pos ⟨he', hc⟩]
        subst he'
        exact htr e he hc.2 A hA64
      · rw [if_neg he', if_neg (fun h => he' h.1)]
    · rw [if_neg (show ¬ (P.toQModel.slot v = a ∧ std v = false) from hc)]
      exact (fsum_eq_zero _ fun e _ => if_neg (fun h => hc h.2)).symm
  rw [fsum_congr _ key, fsum_comm]
  have hsing : ∀ e < Γ.ne, fsum P.toQModel.nV (fun v =>
      if Γ.eso e = v ∧ P.slot v = a ∧ std v = false then g e else 0) =
      fsum Γ.ne (fun _ => 0) + (if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then g e else 0) := by
    intro e he
    change fsum P.nV _ = _
    rw [fsum_const_zero, fsum_single (p := Γ.eso e) (P.bnd e he).1 (fun v _ hv => if_neg
      (fun (h : Γ.eso e = v ∧ _) => hv h.1.symm))]
    by_cases h : P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false
    · rw [if_pos ⟨rfl, h⟩, if_pos h]; grind
    · rw [if_neg (fun h' => h h'.2), if_neg h]; grind
  rw [fsum_congr _ hsing]
  have hz : (fsum Γ.ne fun e => fsum Γ.ne (fun _ => (0 : GI)) +
      (if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then g e else 0)) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (fun r t => fsum Γ.ne (fun e =>
        (if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then soC (Γ.dim (Γ.esp e)) (Q0 e)
          else fun _ _ => 0) r t))) := by
    rw [mx_tr_fsum]
    refine fsum_congr _ fun e _ => ?_
    rw [fsum_const_zero]
    split
    · grind
    · rw [mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]; grind
  rw [hz]
  refine mx_tr_zero _ _ _ (fun r hr t ht => ?_)
  refine Eq.trans ?_ (hbase a ha r hr t ht)
  refine fsum_congr _ fun e _ => ?_
  by_cases h : P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

end N2.HU
