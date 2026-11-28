import N2Classification.Higgsless.Upper.Defs
import N2Classification.Higgsless.Witness.Cert

/-!
# Lemmas for the bridge: ring homomorphisms, multi-index sums, matrices over algebras
-/

namespace N2.HU
open N2.HW Semisimple

section
variable {S T : Type} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T]

theorem RHom.map_zero (φ : RHom S T) : φ.f 0 = 0 := by
  have h := φ.map_add 0 0
  have e : (0 : S) + 0 = 0 := by grind
  rw [e] at h
  grind

theorem RHom.map_neg (φ : RHom S T) (x : S) : φ.f (-x) = - φ.f x := by
  have h := φ.map_add (-x) x
  have e : -x + x = 0 := by grind
  rw [e, φ.map_zero] at h
  grind

theorem RHom.map_fsum (φ : RHom S T) (n : Nat) (g : Nat → S) :
    φ.f (fsum n g) = fsum n (fun k => φ.f (g k)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih => rw [fsum_succ, fsum_succ, φ.map_add, ih]

theorem RHom.map_pow (φ : RHom S T) (x : S) (n : Nat) : φ.f (x ^ n) = φ.f x ^ n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, φ.map_one]
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, φ.map_mul, ih]
end

/-! ## Multi-indices -/

theorem upd_same (κ : Nat → Nat) (k i : Nat) : upd κ k i k = i := by simp [upd]
theorem upd_ne (κ : Nat → Nat) {k b : Nat} (i : Nat) (h : b ≠ k) : upd κ k i b = κ b := by
  simp [upd, h]
theorem upd_zidx_zero (k : Nat) : upd zidx k 0 = zidx := by
  funext b; simp [upd, zidx]
theorem upd_upd_comm (κ : Nat → Nat) {k l : Nat} (h : k ≠ l) (i j : Nat) :
    upd (upd κ k i) l j = upd (upd κ l j) k i := by
  funext b; simp only [upd]; split <;> split <;> grind
theorem upd_upd_same (κ : Nat → Nat) (k i j : Nat) : upd (upd κ k i) k j = upd κ k j := by
  funext b; simp only [upd]; split <;> rfl
theorem upd_eq_self (κ : Nat → Nat) (k : Nat) : upd κ k (κ k) = κ := by
  funext b; simp only [upd]; split <;> grind

/-- The two-slot multi-index. -/
def k2 (s1 s2 i j : Nat) : Nat → Nat := upd (upd zidx s1 i) s2 j

section
variable {S : Type} [Lean.Grind.CommRing S]

theorem fsum_one (g : Nat → S) : fsum 1 g = g 0 := by
  rw [fsum_succ, fsum_zero]; grind

/-- Bounds of the two slots below `k`. -/
def bd (d : Nat → Nat) (s k : Nat) : Nat := if s < k then d s else 1

theorem bd_succ (d : Nat → Nat) {s k : Nat} (h : s ≠ k) : bd d s (k + 1) = bd d s k := by
  unfold bd
  by_cases h' : s < k
  · rw [if_pos (by omega), if_pos h']
  · rw [if_neg (by omega), if_neg h']

theorem bd_self (d : Nat → Nat) (k : Nat) : bd d k (k + 1) = d k ∧ bd d k k = 1 := by
  unfold bd; exact ⟨by rw [if_pos (by omega)], by rw [if_neg (by omega)]⟩

/-- **A multi-index sum with at most two non-trivial slots.** -/
theorem tsum_two (d : Nat → Nat) {s1 s2 : Nat} (h12 : s1 ≠ s2) :
    ∀ (k : Nat) (f : (Nat → Nat) → S), (∀ b < k, b ≠ s1 → b ≠ s2 → d b = 1) →
      tsum k d f = fsum (bd d s1 k) fun i => fsum (bd d s2 k) fun j => f (k2 s1 s2 i j) := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp only [tsum, bd, Nat.not_lt_zero, if_false, fsum_one, k2, upd_zidx_zero]
  | succ k ih =>
    intro f hd
    rw [tsum]
    have ih' := fun i => ih (fun κ => f (upd κ k i)) (fun b hb h1 h2 => hd b (by omega) h1 h2)
    simp only [ih']
    by_cases hk1 : k = s1
    · subst hk1
      have hb1 := (bd_self d k).1
      have hb1' := (bd_self d k).2
      have hb2 : bd d s2 (k + 1) = bd d s2 k := bd_succ d (Ne.symm h12)
      rw [hb1, hb1', hb2]
      refine fsum_congr _ fun i _ => ?_
      rw [fsum_one]
      refine fsum_congr _ fun j _ => ?_
      unfold k2; rw [upd_zidx_zero, upd_upd_comm _ (Ne.symm h12)]
    · by_cases hk2 : k = s2
      · subst hk2
        have hb2 := (bd_self d k).1
        have hb2' := (bd_self d k).2
        have hb1 : bd d s1 (k + 1) = bd d s1 k := bd_succ d h12
        rw [hb2, hb2', hb1, fsum_comm]
        refine fsum_congr _ fun i _ => ?_
        refine fsum_congr _ fun j _ => ?_
        rw [fsum_one]
        unfold k2; rw [upd_upd_same]
      · have hdk : d k = 1 := hd k (by omega) hk1 hk2
        have hb1 : bd d s1 (k + 1) = bd d s1 k := bd_succ d (Ne.symm hk1)
        have hb2 : bd d s2 (k + 1) = bd d s2 k := bd_succ d (Ne.symm hk2)
        rw [hdk, fsum_one, hb1, hb2]
        refine fsum_congr _ fun i _ => fsum_congr _ fun j _ => ?_
        have : upd (k2 s1 s2 i j) k 0 = k2 s1 s2 i j := by
          funext b; unfold k2 upd zidx
          by_cases hb : b = k
          · subst hb; simp [hk1, hk2]
          · simp [hb]
        rw [this]

theorem gprod_two (g : Nat → S) {s1 s2 : Nat} (h12 : s1 ≠ s2) :
    ∀ k, (∀ b < k, b ≠ s1 → b ≠ s2 → g b = 1) →
      gprod k g = (if s1 < k then g s1 else 1) * (if s2 < k then g s2 else 1) := by
  intro k
  induction k with
  | zero => intro _; simp [gprod]; grind
  | succ k ih =>
    intro hg
    rw [gprod, ih (fun b hb h1 h2 => hg b (by omega) h1 h2)]
    by_cases hk1 : k = s1
    · subst hk1
      have : ¬ s2 = k := Ne.symm h12
      by_cases h2 : s2 < k
      · simp [h2, show s2 < k + 1 by omega]; grind
      · simp [h2, show ¬ s2 < k + 1 by omega]; grind
    · by_cases hk2 : k = s2
      · subst hk2
        by_cases h1 : s1 < k
        · simp [h1, show s1 < k + 1 by omega]; grind
        · simp [h1, show ¬ s1 < k + 1 by omega]; grind
      · rw [hg k (by omega) hk1 hk2]
        have e1 : (s1 < k + 1) ↔ s1 < k := by omega
        have e2 : (s2 < k + 1) ↔ s2 < k := by omega
        simp only [e1, e2]; grind

theorem tsum_congr (k : Nat) (d : Nat → Nat) {f g : (Nat → Nat) → S} (h : ∀ κ, f κ = g κ) :
    tsum k d f = tsum k d g := by
  have : f = g := funext h
  rw [this]

theorem tsum_zero (k : Nat) (d : Nat → Nat) : tsum k d (fun _ => (0 : S)) = 0 := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [tsum]; simp only [ih]; exact fsum_const_zero _

/-! ## Matrix sums -/

/-- Frobenius pairing over `r, t < d`. -/
def fro (d : Nat) (K M : Mat S) : S :=
  fsum d fun r => fsum d fun t => K r t * M r t


/-- Entrywise sum. -/
def madd (A B : Mat S) : Mat S := fun i j => A i j + B i j

theorem mmul_madd_left (k : Nat) (A B C : Mat S) :
    mmul k (madd A B) C = madd (mmul k A C) (mmul k B C) := by
  funext i j; unfold mmul madd; rw [← fsum_add]; exact fsum_congr _ fun l _ => by grind

theorem mmul_madd_right (k : Nat) (A B C : Mat S) :
    mmul k A (madd B C) = madd (mmul k A B) (mmul k A C) := by
  funext i j; unfold mmul madd; rw [← fsum_add]; exact fsum_congr _ fun l _ => by grind

theorem tp_madd (A B : Mat S) : tp (madd A B) = madd (tp A) (tp B) := rfl
theorem tp_msmul (c : S) (A : Mat S) : tp (msmul c A) = msmul c (tp A) := rfl

theorem tp_one : tp (one : Mat S) = one := by
  funext i j; unfold tp one; by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

end

/-! ## Walk invariants: entries used, naturality -/

section
variable {S T : Type} [Lean.Grind.CommRing S] [Lean.Grind.CommRing T]

/-- Two configurations agree on the in-range entries of the edges of `Γ`. -/
def CfgEq (Γ : OSQ) (Q Q' : Config S) : Prop :=
  ∀ e < Γ.ne, MEq (Γ.dim (Γ.eso e)) (Γ.dim (Γ.esp e)) (Q e) (Q' e)

theorem X_congr {Γ : OSQ} {Q Q' : Config S} (h : CfgEq Γ Q Q') {s : Step} (hs : s.e < Γ.ne) :
    MEq (Γ.dim (s.src Γ)) (Γ.dim (s.tgt Γ)) (X Q s) (X Q' s) := by
  unfold X Step.src Step.tgt
  cases s.fwd
  · intro i hi j hj; exact h s.e hs j hj i hi
  · exact h s.e hs

theorem Zw_cfg_congr (Γ : OSQ) {Q Q' : Config S} (h : CfgEq Γ Q Q') :
    ∀ (s : Step) (ss : List Step), s.e < Γ.ne → (∀ t ∈ ss, t.e < Γ.ne) → Chain Γ s ss →
      MEq (Γ.dim (s.src Γ)) (Γ.dim (lastTgt Γ s ss)) (Zw Γ Q s ss) (Zw Γ Q' s ss) := by
  intro s ss
  induction ss generalizing s with
  | nil => intro hs _ _; exact X_congr h hs
  | cons t ts ih =>
    intro hs hts hc
    simp only [Zw, lastTgt]
    have ih' := ih t (hts t (by simp)) (fun u hu => hts u (by simp [hu])) hc.2
    rw [← hc.1] at ih'
    exact mmul_congr (X_congr h hs) (mmul_congr (MEq.refl _ _ _) ih')

theorem wtrace_cfg_congr (Γ : OSQ) {Q Q' : Config S} (h : CfgEq Γ Q Q') (s : Step)
    (ss : List Step) (hs : s.e < Γ.ne) (hss : ∀ t ∈ ss, t.e < Γ.ne) (hc : Closed Γ s ss) :
    wtrace Γ Q s ss = wtrace Γ Q' s ss := by
  have hZ := Zw_cfg_congr Γ h s ss hs hss hc.1
  rw [hc.2] at hZ
  unfold wtrace pm
  exact tr_congr (mmul_congr (MEq.refl _ _ _) hZ)

/-- Entrywise image of a matrix. -/
def mmap (φ : RHom S T) (A : Mat S) : Mat T := fun i j => φ.f (A i j)

theorem mmap_mmul (φ : RHom S T) (k : Nat) (A B : Mat S) :
    mmap φ (mmul k A B) = mmul k (mmap φ A) (mmap φ B) := by
  funext i j; unfold mmap mmul; rw [φ.map_fsum]; exact fsum_congr _ fun l _ => φ.map_mul _ _

theorem mmap_Pf (φ : RHom S T) (Γ : OSQ) (v : Nat) : mmap φ (Pf Γ v) = Pf Γ v := by
  funext i j; unfold mmap Pf
  cases Γ.so v
  · simp only [Bool.false_eq_true, if_false]; unfold Jm
    split
    · exact φ.map_one
    · split
      · rw [φ.map_neg, φ.map_one]
      · exact φ.map_zero
  · simp only [if_true]; unfold one; split
    · exact φ.map_one
    · exact φ.map_zero

theorem X_map (φ : RHom S T) (Q : Config S) (s : Step) :
    X (fun e => mmap φ (Q e)) s = mmap φ (X Q s) := by
  unfold X; cases s.fwd <;> rfl

theorem Zw_map (φ : RHom S T) (Γ : OSQ) (Q : Config S) :
    ∀ (s : Step) (ss : List Step), Zw Γ (fun e => mmap φ (Q e)) s ss = mmap φ (Zw Γ Q s ss) := by
  intro s ss
  induction ss generalizing s with
  | nil => exact X_map φ Q s
  | cons t ts ih =>
    simp only [Zw, pm, ih, X_map, mmap_mmul, mmap_Pf]

theorem wtrace_map (φ : RHom S T) (Γ : OSQ) (Q : Config S) (s : Step) (ss : List Step) :
    wtrace Γ (fun e => mmap φ (Q e)) s ss = φ.f (wtrace Γ Q s ss) := by
  unfold wtrace pm tr
  rw [Zw_map, ← mmap_Pf φ Γ (s.src Γ), ← mmap_mmul, φ.map_fsum]
  rfl

end

end N2.HU
