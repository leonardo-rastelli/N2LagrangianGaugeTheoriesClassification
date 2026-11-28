import N2Classification.Higgsless.Upper.Lemmas

/-!
# Algebra for the bridge: infinitesimal gauge transformations, and the F-term of one edge
-/

namespace N2.HU
open N2.HW

section
variable {S : Type} [Lean.Grind.CommRing S]

theorem mmul_zero_left (k : Nat) (B : Mat S) : mmul k (fun _ _ => 0) B = fun _ _ => 0 := by
  funext i j; unfold mmul; exact fsum_eq_zero _ fun _ _ => by grind

theorem mmul_zero_right (k : Nat) (A : Mat S) : mmul k A (fun _ _ => 0) = fun _ _ => 0 := by
  funext i j; unfold mmul; exact fsum_eq_zero _ fun _ _ => by grind

/-- `(1 + εX) Q (1 + εY)ᵀ = Q + ε (X Q + Q Yᵀ)` when `ε² = 0`. -/
theorem act_eps {d1 d2 : Nat} (Q X Y : Mat S) {ε : S} (hε : ε * ε = 0) {i j : Nat}
    (hi : i < d1) (hj : j < d2) :
    mmul d1 (madd one (msmul ε X)) (mmul d2 Q (tp (madd one (msmul ε Y)))) i j =
      Q i j + ε * (mmul d1 X Q i j + mmul d2 Q (tp Y) i j) := by
  simp only [tp_madd, tp_one, tp_msmul, mmul_madd_left, mmul_madd_right, mmul_smul_left,
    mmul_smul_right, madd, msmul]
  have h1 : mmul d1 one (mmul d2 Q one) i j = Q i j := by
    rw [one_mmul d1 d2 _ i hi j hj, mmul_one d1 d2 Q i hi j hj]
  have h2 : mmul d1 one (mmul d2 Q (tp Y)) i j = mmul d2 Q (tp Y) i j :=
    one_mmul d1 d2 _ i hi j hj
  have h3 : mmul d1 X (mmul d2 Q one) i j = mmul d1 X Q i j :=
    mmul_congr (MEq.refl d1 d1 X) (mmul_one d1 d2 Q) i hi j hj
  grind

/-- `(1 + εX)ᵀ P (1 + εX) = P` when `Xᵀ P + P X = 0` and `ε² = 0`. -/
theorem pres_eps {d : Nat} (P X : Mat S) {ε : S} (hε : ε * ε = 0)
    (hX : MEq d d (madd (mmul d (tp X) P) (mmul d P X)) (fun _ _ => 0)) :
    MEq d d (mmul d (tp (madd one (msmul ε X))) (mmul d P (madd one (msmul ε X)))) P := by
  intro i hi j hj
  simp only [tp_madd, tp_one, tp_msmul, mmul_madd_left, mmul_madd_right, mmul_smul_left,
    mmul_smul_right, madd, msmul]
  have h1 : mmul d one (mmul d P one) i j = P i j := by
    rw [one_mmul d d _ i hi j hj, mmul_one d d P i hi j hj]
  have h2 : mmul d one (mmul d P X) i j = mmul d P X i j := one_mmul d d _ i hi j hj
  have h3 : mmul d (tp X) (mmul d P one) i j = mmul d (tp X) P i j :=
    mmul_congr (MEq.refl d d _) (mmul_one d d P) i hi j hj
  have h4 := hX i hi j hj
  simp only [madd] at h4
  grind

/-! ### The F-term of one edge -/

/-- `∑_{i,j,i',j'} Q_{ij} δ_{ii'} J_{jj'} (XQ + QYᵀ)_{i'j'} = ⟨X, QJQᵀ⟩ + ⟨JY, QᵀQ⟩`. -/
theorem edge_alg (d1 d2 : Nat) (Q X Y : Mat S) :
    (fsum d1 fun i => fsum d2 fun j => fsum d1 fun i' => fsum d2 fun j' =>
      Q i j * (one i i' * Jm j j') * (mmul d1 X Q i' j' + mmul d2 Q (tp Y) i' j')) =
    fro d1 X (mmul d2 (mmul d2 Q Jm) (tp Q)) + fro d2 (mmul d2 Jm Y) (mmul d1 (tp Q) Q) := by
  -- collapse `i'`
  have c1 : (fsum d1 fun i => fsum d2 fun j => fsum d1 fun i' => fsum d2 fun j' =>
      Q i j * (one i i' * Jm j j') * (mmul d1 X Q i' j' + mmul d2 Q (tp Y) i' j')) =
      fsum d1 fun i => fsum d2 fun j => fsum d2 fun j' =>
        Q i j * Jm j j' * mmul d1 X Q i j' + Q i j * Jm j j' * mmul d2 Q (tp Y) i j' := by
    refine fsum_congr _ fun i hi => fsum_congr _ fun j _ => ?_
    rw [fsum_single hi (fun i' _ hne => fsum_eq_zero _ fun j' _ => by
      simp [one, Ne.symm hne]; grind)]
    exact fsum_congr _ fun j' _ => by simp [one]; grind
  rw [c1]
  have split : (fsum d1 fun i => fsum d2 fun j => fsum d2 fun j' =>
        Q i j * Jm j j' * mmul d1 X Q i j' + Q i j * Jm j j' * mmul d2 Q (tp Y) i j') =
      (fsum d1 fun i => fsum d2 fun j => fsum d2 fun j' => Q i j * Jm j j' * mmul d1 X Q i j') +
      (fsum d1 fun i => fsum d2 fun j => fsum d2 fun j' =>
        Q i j * Jm j j' * mmul d2 Q (tp Y) i j') := by
    rw [← fsum_add]; refine fsum_congr _ fun i _ => ?_
    rw [← fsum_add]; refine fsum_congr _ fun j _ => ?_
    rw [← fsum_add]
  rw [split]
  congr 1
  · -- part `X`
    unfold fro mmul tp
    have l1 : (fsum d1 fun i => fsum d2 fun j => fsum d2 fun j' =>
        Q i j * Jm j j' * fsum d1 fun l => X i l * Q l j') =
        fsum d1 fun i => fsum d1 fun l => fsum d2 fun j' => fsum d2 fun j =>
          X i l * (Q i j * Jm j j' * Q l j') := by
      refine fsum_congr _ fun i _ => ?_
      have : (fsum d2 fun j => fsum d2 fun j' => Q i j * Jm j j' * fsum d1 fun l => X i l * Q l j')
          = fsum d2 fun j => fsum d1 fun l => fsum d2 fun j' => X i l * (Q i j * Jm j j' * Q l j') :=
        fsum_congr _ fun j _ => by
          rw [fsum_comm]
          exact fsum_congr _ fun j' _ => by
            rw [← fsum_mul_left]; exact fsum_congr _ fun l _ => by grind
      rw [this, fsum_comm]
      exact fsum_congr _ fun l _ => fsum_comm _ _ _
    rw [l1]
    refine fsum_congr _ fun i _ => fsum_congr _ fun l _ => ?_
    rw [← fsum_mul_left]
    refine fsum_congr _ fun j' _ => ?_
    rw [← fsum_mul_right, ← fsum_mul_left]
  · -- part `Y`
    unfold fro mmul tp
    have l2 : (fsum d1 fun i => fsum d2 fun j => fsum d2 fun j' =>
        Q i j * Jm j j' * fsum d2 fun m => Q i m * Y j' m) =
        fsum d2 fun j => fsum d2 fun m => fsum d2 fun j' => fsum d1 fun i =>
          Jm j j' * Y j' m * (Q i j * Q i m) := by
      rw [fsum_comm]
      refine fsum_congr _ fun j _ => ?_
      have : (fsum d1 fun i => fsum d2 fun j' => Q i j * Jm j j' * fsum d2 fun m => Q i m * Y j' m)
          = fsum d1 fun i => fsum d2 fun j' => fsum d2 fun m => Jm j j' * Y j' m * (Q i j * Q i m) :=
        fsum_congr _ fun i _ => fsum_congr _ fun j' _ => by
          rw [← fsum_mul_left]; exact fsum_congr _ fun m _ => by grind
      rw [this, fsum_comm]
      have : (fsum d2 fun j' => fsum d1 fun i => fsum d2 fun m => Jm j j' * Y j' m * (Q i j * Q i m))
          = fsum d2 fun j' => fsum d2 fun m => fsum d1 fun i => Jm j j' * Y j' m * (Q i j * Q i m) :=
        fsum_congr _ fun j' _ => fsum_comm _ _ _
      rw [this, fsum_comm]
    rw [l2]
    refine fsum_congr _ fun j _ => fsum_congr _ fun m _ => ?_
    rw [← fsum_mul_right]
    refine fsum_congr _ fun j' _ => ?_
    rw [← fsum_mul_left]
end

end N2.HU
