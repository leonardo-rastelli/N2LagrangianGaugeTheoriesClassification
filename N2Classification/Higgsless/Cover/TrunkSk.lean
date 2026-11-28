import N2Classification.Higgsless.Cover.TrunkPat
import N2Classification.Higgsless.Trees

/-!
# The trunk skeleton `trunk ea eb L`: edges, kinds, the flavor-free ends (`trk_`)

* `trk_edge_left`, `trk_edge_chain`, `trk_edge_right`: the edge list of `trunk ea eb L` is
  `ea.edges`, the `L + 1` chain edges `chainE n k` (joining chain positions `cpos n k`,
  `cpos n (k+1)`, position `L + 1` being node `0` of `eb`), and the shifted `eb.edges`;
* `trk_kind_left`, `trk_kind_right` (and `kind_c` of `Catalogue/TrunkSound.lean` for the chain);
* the three flavor-free exotic `SO(8)` ends `trkX0 = SO(8)[SU(2)³]`,
  `trkE1 = SO(8)[SU(2), USp(4)[SU(2)[SO(3)]]]` (`USp(4)` acting on the `SU(2)` through `Λ² = 5`),
  `trkE4 = SO(8)[SU(2), USp(4)[SO(4)]]`, and `ffSO8Exo = ffSO8 = [trkX0, trkE1, trkE4]`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section
variable (ea eb : Skeleton) (L : Nat)

theorem trk_edges_len :
    (trunk ea eb L).edges.length = ea.edges.length + (L + 1) + eb.edges.length := by
  rw [trunk_edges]; simp; omega

theorem trk_edge_left {i : Nat} (hi : i < ea.edges.length) :
    (trunk ea eb L).edges.getD i dE = ea.edges.getD i dE := by
  rw [trunk_edges, List.append_assoc, getD_app_left _ _ _ hi]

theorem trk_edge_chain {k : Nat} (hk : k ≤ L) :
    (trunk ea eb L).edges.getD (ea.edges.length + k) dE = chainE ea.nodes.length k := by
  rw [trunk_edges, List.append_assoc, getD_app_right,
    getD_app_left _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, show k < L + 1 by omega]

theorem trk_edge_right {j : Nat} (hj : j < eb.edges.length) :
    (trunk ea eb L).edges.getD (ea.edges.length + (L + 1) + j) dE =
      shiftE (ea.nodes.length + L) (eb.edges.getD j dE) := by
  have : ea.edges.length + (L + 1) =
      (ea.edges ++ (List.range (L + 1)).map (chainE ea.nodes.length)).length := by simp
  rw [trunk_edges, this, getD_app_right]
  simp [List.getD_eq_getElem?_getD, hj]

theorem trk_kind_left {i : Nat} (hi : i < ea.nodes.length) :
    kindAt (trunk ea eb L) i = kindAt ea i := by
  rw [Catalogue.kindAt_eq, node_left ea eb L hi]; rfl

theorem trk_kind_right (j : Nat) :
    kindAt (trunk ea eb L) (ea.nodes.length + L + j) = kindAt eb j := by
  rw [Catalogue.kindAt_eq, node_right ea eb L j]; rfl

theorem trk_nodes_len :
    (trunk ea eb L).nodes.length = ea.nodes.length + L + eb.nodes.length :=
  trunk_length ea eb L

end

theorem trk_chainE_a (n k : Nat) : (chainE n k).a = cpos n k := by
  unfold chainE; split <;> rfl
theorem trk_chainE_b (n k : Nat) : (chainE n k).b = cpos n (k + 1) := by
  unfold chainE; split <;> rfl
theorem trk_chainE_half (n k : Nat) : (chainE n k).half = true := by
  unfold chainE; split <;> rfl
theorem trk_chainE_ra (n k : Nat) : (chainE n k).ra = if k % 2 = 0 then .V else .F := by
  unfold chainE; split <;> simp_all
theorem trk_chainE_rb (n k : Nat) : (chainE n k).rb = if k % 2 = 0 then .F else .V := by
  unfold chainE; split <;> simp_all

theorem trk_cpos_succ (n k : Nat) : cpos n (k + 1) = n + k := by
  unfold cpos; simp

/-- Kind of chain position `k` (`0 < k ≤ L`, or `k = L + 1` given the kind of `eb`'s node `0`). -/
theorem trk_kind_chain {ea eb : Skeleton} {L : Nat} (hA0 : kindAt ea 0 = .fac (.D 4))
    (hn : 0 < ea.nodes.length) (hB0 : kindAt eb 0 = kc (L + 1)) {k : Nat} (hk : k ≤ L + 1) :
    kindAt (trunk ea eb L) (cpos ea.nodes.length k) =
      if k % 2 = 0 then .fac (.D 4) else .fac (.C 3) := by
  rw [kind_c hA0 hn hB0 hk]; rfl

theorem trk_role_D4V : roleOf (.fac (.D 4)) .V = some (.soV 8) := rfl
theorem trk_role_C3F : roleOf (.fac (.C 3)) .F = some (.uspF 3) := rfl
theorem trk_role_C2F : roleOf (.fac (.C 2)) .F = some (.uspF 2) := rfl
theorem trk_role_A1F : roleOf (.fac (.A 1)) .F = some (.suF 2) := rfl

/-- Role of a chain edge at its chain positions. -/
theorem trk_chain_roles {ea eb : Skeleton} {L : Nat} (hA0 : kindAt ea 0 = .fac (.D 4))
    (hn : 0 < ea.nodes.length) (hB0 : kindAt eb 0 = kc (L + 1)) {k : Nat} (hk : k ≤ L) :
    roleOf (kindAt (trunk ea eb L) (chainE ea.nodes.length k).a) (chainE ea.nodes.length k).ra =
      some (if k % 2 = 0 then .soV 8 else .uspF 3) ∧
    roleOf (kindAt (trunk ea eb L) (chainE ea.nodes.length k).b) (chainE ea.nodes.length k).rb =
      some (if k % 2 = 0 then .uspF 3 else .soV 8) := by
  rw [trk_chainE_a, trk_chainE_b, trk_chainE_ra, trk_chainE_rb,
    trk_kind_chain hA0 hn hB0 (by omega), trk_kind_chain hA0 hn hB0 (by omega)]
  by_cases h : k % 2 = 0
  · have : ¬ (k + 1) % 2 = 0 := by omega
    simp only [h, this, if_true, if_false]; exact ⟨rfl, rfl⟩
  · have : (k + 1) % 2 = 0 := by omega
    simp only [h, this, if_true, if_false]; exact ⟨rfl, rfl⟩

/-! ## The flavor-free ends -/

/-- `SO(8)[SU(2)³]`. -/
def trkX0 : Skeleton :=
  ⟨[⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.A 1), 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨0, 3, .V, .F, true⟩]⟩
/-- `SO(8)[SU(2), USp(4)[SU(2)[SO(3)]]]` (`USp(4) –(5, 2)– SU(2) –(2, 3)– SU(2)`). -/
def trkE1 : Skeleton :=
  ⟨[⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.fac (.A 1), 2, 0⟩,
    ⟨.fac (.A 1), 1, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .L2, .F, true⟩, ⟨3, 4, .F, .adj, true⟩]⟩
/-- `SO(8)[SU(2), USp(4)[SO(4)]]`. -/
def trkE4 : Skeleton :=
  ⟨[⟨.fac (.D 4), 6, 0⟩, ⟨.fac (.A 1), 2, 0⟩, ⟨.fac (.C 2), 4, 0⟩, ⟨.so4, 2, 0⟩],
   [⟨0, 1, .V, .F, true⟩, ⟨0, 2, .V, .F, true⟩, ⟨2, 3, .F, .V, true⟩]⟩

theorem trk_ffSO8Exo : ffSO8Exo = [trkX0, trkE1, trkE4] := by decide +kernel
theorem trk_ffSO8 : ffSO8 = [trkX0, trkE1, trkE4] := by decide +kernel

end N2.HU
