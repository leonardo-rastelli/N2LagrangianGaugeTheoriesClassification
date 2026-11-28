import N2Classification.Families.SU
import N2Classification.Semisimple.Bounds

/-!
# `SU(n+1)`, all `n ≥ 1`: the data of `□`, `□̄`, `adj` used by the quiver bridge

* `wf_A`: `A n` is well formed (`WF`), so `dim 0 = 1` and all dimensions are `≥ 1`;
* `dim_fw`: `dim □ = dim □̄ = n+1`;
* `ind_fw`: `ind □̄ = ind □ =: uA n > 0`;
* `ind_adjoint_A`: `ind adj = 2(n+1) · ind □` (i.e. `ℓ(adj) = 2N`), hence `target = 4N · ind □`.

For `n ≥ 4` these come from `Families/` (closed forms); for `n = 1, 2, 3` by kernel evaluation.
-/

namespace N2
namespace Semisimple

/-- `□` (`s = false`) or `□̄` (`s = true`) of `SU(n+1)`. -/
def fw (n : Nat) (s : Bool) : List Nat := if s then ω n (n - 1) else ω n 0

/-- `ind □`. -/
def uA (n : Nat) : Nat := (A n).ind (ω n 0)

theorem ω_eq_w1 (n i : Nat) : ω n i = w1 n i 1 := single_eq_wv _ _ _

theorem dimDen_A (n : Nat) : (A n).dimDen = dd n := by
  unfold SimpleData.dimDen dd dn SimpleData.coroots
  simp only [List.length_replicate, List.map_replicate]
  show lprod ((rootsA n).map _) = _
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [dot_replicate_one n c (by rw [length_of_mem_rootsA hc]; exact Nat.le_refl _)]

theorem wf_A (n : Nat) : WF (A n) := by
  refine ⟨by rw [dimDen_A]; exact dd_pos n, ?_⟩
  intro c hc
  simp only [SimpleData.coroots, A] at hc
  rw [rank_A, length_of_mem_rootsA hc]; exact Nat.le_refl _

theorem zeroW_A (n : Nat) : (A n).zeroW = List.replicate n 0 := by
  rw [SimpleData.zeroW, rank_A]

theorem fw_length (n : Nat) (s : Bool) : (fw n s).length = n := by
  cases s <;> simp [fw, ω, single_eq_wv, wv]

theorem dim_fw0 (m : Nat) : (A (m + 1)).dim (ω (m + 1) 0) = m + 2 := by
  have hp : dn (1 :: List.replicate m 0) = dd (m + 1) * (m + 2) := by
    have := dn_D1 1 m
    simp only [fact, rf, Nat.mul_one] at this
    simpa using this
  unfold SimpleData.dim
  rw [dimNum_A _ _ (by simp [ω, single_eq_wv, wv]), dimDen_A]
  rw [show ω (m + 1) 0 = 1 :: List.replicate m 0 by rw [ω_eq_w1, w1_zero], hp]
  rw [Nat.mul_comm]; exact Nat.mul_div_cancel _ (dd_pos _)

theorem dn_fw1 (m : Nat) : dn (ω (m + 1) m) = dn (ω (m + 1) 0) := by
  rw [ω_eq_w1, ω_eq_w1]
  have := dn_w1_rev (m + 1) 0 1 (by omega)
  simpa using this

theorem dim_fw (n : Nat) (hn : 1 ≤ n) (s : Bool) : (A n).dim (fw n s) = n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases s
  · exact dim_fw0 m
  · simp only [fw, if_true, Nat.add_sub_cancel]
    rw [← dim_fw0 m]
    unfold SimpleData.dim
    rw [dimNum_A _ _ (by simp [ω, single_eq_wv, wv]),
      dimNum_A _ _ (by simp [ω, single_eq_wv, wv]), dn_fw1]

theorem ind_fw1 (n : Nat) (hn : 1 ≤ n) : (A n).ind (ω n (n - 1)) = uA n := by
  unfold uA
  match n, hn with
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | j + 4, _ =>
    rw [ω_eq_w1, ω_eq_w1, show j + 4 - 1 = j + 3 by omega, ind_first1, ind_last1]

theorem ind_fw (n : Nat) (hn : 1 ≤ n) (s : Bool) : (A n).ind (fw n s) = uA n := by
  cases s
  · rfl
  · exact ind_fw1 n hn

theorem uA_pos (n : Nat) (hn : 1 ≤ n) : 0 < uA n := by
  unfold uA
  match n, hn with
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | j + 4, _ =>
    rw [ω_eq_w1, ind_first1]
    have hK : 0 < KA j := by
      unfold KA; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (dd_pos _) hK) (by omega)

theorem ind_adjoint_A (n : Nat) (hn : 1 ≤ n) :
    (A n).ind (A n).adjoint = 2 * (n + 1) * uA n := by
  unfold uA
  match n, hn with
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | j + 4, _ =>
    rw [adjoint_A _ (by omega), ind_adjW, ω_eq_w1, ind_first1]
    simp only [Nat.mul_one]
    rw [show 2 * (j + 4 + 1) = 2 * (j + 5) by omega]
    rw [Nat.mul_comm (2 * (j + 5))]

theorem target_A_uA (n : Nat) (hn : 1 ≤ n) : (A n).target = 4 * (n + 1) * uA n := by
  unfold SimpleData.target; rw [ind_adjoint_A n hn]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]

theorem dim_zero_A (n : Nat) : (A n).dim (List.replicate n 0) = 1 := by
  rw [← zeroW_A]; exact dim_zeroW (wf_A n)

theorem ind_zero_A (n : Nat) : (A n).ind (List.replicate n 0) = 0 := by
  rw [← zeroW_A]; exact SimpleData.ind_zeroW _

end Semisimple
end N2
