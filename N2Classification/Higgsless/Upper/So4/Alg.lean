import N2Classification.Higgsless.Upper.So4.Bridge4

/-!
# Algebra for `SO(4)` edges: the F-term of `½(2,2,R)` after the change of basis (`so4_`)

`so4_alg`: with `Z = V Q` (`Q` a `4 × d` configuration in the `δ` basis) and the content form
`B = J ⊗ J` on the `(2,2)` index, the edge pairing `∑ Z B J W` equals `2i ∑ Q δ J W'` as soon
as `C W = 2i W'` (`C = Vᵀ B`).  This is the bridge between the content F-term of an `SO(4)`
edge and `edge_alg`.
-/

namespace N2.HU
open N2.HW

section
variable {S : Type} [Lean.Grind.CommRing S]

/-- The bilinear edge sum `∑_{p,j,p',j'} Z_{pj} (F_{pp'} J_{jj'}) W_{p'j'}`. -/
def bil (d1 d2 : Nat) (Z F W : Mat S) : S :=
  fsum d1 fun p => fsum d2 fun j => fsum d1 fun p' => fsum d2 fun j' =>
    Z p j * (F p p' * Jm j j') * W p' j'

theorem bil_fro (d1 d2 : Nat) (Z F W : Mat S) :
    bil d1 d2 Z F W = fsum d1 fun p => fsum d1 fun p' =>
      F p p' * mmul d2 (mmul d2 Z Jm) (tp W) p p' := by
  unfold bil
  refine fsum_congr _ fun p _ => ?_
  rw [fsum_comm]
  refine fsum_congr _ fun p' _ => ?_
  unfold mmul tp
  rw [← fsum_mul_left, fsum_comm]
  refine fsum_congr _ fun j' _ => ?_
  rw [← fsum_mul_right, ← fsum_mul_left]
  exact fsum_congr _ fun j _ => by grind

theorem fro_left (k d : Nat) (V F N : Mat S) :
    (fsum d fun p => fsum d fun p' => F p p' * mmul k V N p p') =
      fsum k fun l => fsum d fun p' => mmul d (tp V) F l p' * N l p' := by
  unfold mmul tp
  have e1 : (fsum d fun p => fsum d fun p' => F p p' * fsum k fun l => V p l * N l p') =
      fsum d fun p => fsum k fun l => fsum d fun p' => V p l * F p p' * N l p' :=
    fsum_congr _ fun p _ => by
      rw [← fsum_comm]
      exact fsum_congr _ fun p' _ => by
        rw [← fsum_mul_left]; exact fsum_congr _ fun l _ => by grind
  rw [e1, fsum_comm]
  refine fsum_congr _ fun l _ => ?_
  rw [fsum_comm]
  refine fsum_congr _ fun p' _ => ?_
  rw [← fsum_mul_right]

theorem fro_diag (k d : Nat) (C A W : Mat S) (l : Nat) :
    (fsum k fun p' => C l p' * mmul d A (tp W) l p') = mmul d A (tp (mmul k C W)) l l := by
  unfold mmul tp
  have e1 : (fsum k fun p' => C l p' * fsum d fun j => A l j * W p' j) =
      fsum k fun p' => fsum d fun j => A l j * (C l p' * W p' j) :=
    fsum_congr _ fun p' _ => by rw [← fsum_mul_left]; exact fsum_congr _ fun j _ => by grind
  rw [e1, fsum_comm]
  exact fsum_congr _ fun j _ => by rw [← fsum_mul_left]

theorem bil_one (d1 d2 : Nat) (Z W : Mat S) :
    bil d1 d2 Z one W = fsum d1 fun l => mmul d2 (mmul d2 Z Jm) (tp W) l l := by
  rw [bil_fro]
  refine fsum_congr _ fun l hl => ?_
  rw [fsum_single hl (fun p' _ hne => by simp [one, Ne.symm hne]; grind)]
  simp [one]; grind

end

/-- **The `SO(4)` edge pairing after the change of basis.** -/
theorem so4_alg (d2 : Nat) (Q W W' : Mat GI)
    (hW : MEq 4 d2 (mmul 4 so4C W) (msmul gi2 W')) :
    bil 4 d2 (mmul 4 so4V Q) so4B W = gi2 * bil 4 d2 Q one W' := by
  rw [bil_fro, bil_one]
  have e1 : mmul d2 (mmul d2 (mmul 4 so4V Q) Jm) (tp W) =
      mmul 4 so4V (mmul d2 (mmul d2 Q Jm) (tp W)) := by
    rw [mmul_assoc, mmul_assoc, mmul_assoc]
  rw [e1, fro_left]
  rw [← fsum_mul_left]
  refine fsum_congr _ fun l hl => ?_
  have e2 : (fsum 4 fun p' => mmul 4 (tp so4V) so4B l p' * mmul d2 (mmul d2 Q Jm) (tp W) l p') =
      fsum 4 fun p' => so4C l p' * mmul d2 (mmul d2 Q Jm) (tp W) l p' :=
    fsum_congr _ fun p' hp' => by rw [so4_VB l hl p' hp']
  rw [e2, fro_diag]
  unfold mmul tp
  rw [← fsum_mul_left]
  refine fsum_congr _ fun j hj => ?_
  have := hW l hl j hj
  unfold mmul at this
  show _ * (fsum 4 fun l' => so4C l l' * W l' j) = _
  rw [this]; simp only [msmul]; grind

end N2.HU
