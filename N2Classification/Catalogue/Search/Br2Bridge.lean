import N2Classification.Catalogue.Search.Br2Content
import N2Classification.Catalogue.CycBridge

/-!
# The P6 bridge (`BridgeStmt`)

Let `(fs, c)` be generic, not `InADE`, without plateau; `s = c7b_sk fs c` its own skeleton
(`c7b_realizes`), whose effective graph is the effective graph of the content on the factors
that are not the second `SU(2)` leg of a 3-gon (`br2_effAdj`). Root it at a node `r` of maximal
clean label.

* If the effective component is finite or affine ADE (`CompADE`): a tree type gives `InADE`
  (`c7b_compADE`), excluded; a cycle `Ã_{m-1}` with `m ≥ 3` has a plateau at a vertex of minimal
  label (weak concavity `wconc'`, `br2_cyc3`), excluded; `m = 1` is a loop, excluded; `m = 2` (a
  double edge `Ã₁`: `SU(N)²` with two bifundamentals, `SO(2n+2) × USp(2n)` with a full
  bifundamental) is the hypothesis **`Br2Cycle2`** (realisation as `suLoop n 2` /
  `soUspLoop n 1`; not covered by `CycleBridge`, whose plateau hypothesis fails for `m = 2`).
* Otherwise no cycle embeds (`CQ.cycle_iso`), the effective graph is a BFS tree (`br2_tree`),
  labels are non-increasing away from `r` (`wconc'`), strictly after an equal step and with at
  most one equal child (no plateau), the edges are tree edges (`br2_edgeOK`; the `G₂ × SU(4)` row
  only occurs with two factors), the residuals are fillable (`br2_fill`), so the extracted tree
  `trk_ext s F r n` satisfies `Br` at the root state (`br2_br`), with root label `≤ 100`
  (`eff_nondynkin_le100`), and is isomorphic to `s` (`trk_skMap`): `br2_tree_case`.

**`bridge_of_cycle2 : Br2Cycle2 → BridgeStmt`.**
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple Semisimple.Trunk Quiver Quiver.CleanTrunk

/-- **Cycle bridge for double edges** (open): a generic content whose effective component is a
double edge `Ã₁` is a catalogue cycle. -/
def Br2Cycle2 : Prop :=
  ∀ fs c, Generic fs c → ∀ x₁ < fs.length, (∃ j, 0 < effW fs c x₁ j) → ∀ vs : List Nat,
    vs.length = 2 → vs.Nodup → (∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) x₁ v) →
    (∀ i j, i < 2 → j < 2 →
      effW fs c (vs.getD i 0) (vs.getD j 0) = (Quiver.cycle 2).adj i j) → InCycle fs c

/-- A cycle of length `≥ 3` has a plateau (at a vertex of minimal clean label). -/
theorem br2_cyc3 {fs : List Factor} {c : List SHyper} (G : Generic fs c)
    (hP : ¬ HasPlateau fs c) {x₁ : Nat} (hx₁ : x₁ < fs.length) {m : Nat} (hm : 3 ≤ m)
    {vs : List Nat} (hlen : vs.length = m) (hnd : vs.Nodup)
    (hmem : ∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) x₁ v)
    (hadj : ∀ i j, i < m → j < m →
      effW fs c (vs.getD i 0) (vs.getD j 0) = (Quiver.cycle m).adj i j) : False := by
  have hq := content_cq_eff G.adm G.valid G.conf
  obtain ⟨z, hz, hmin⟩ := cyc_min (Yc fs c) vs (by intro e; rw [e] at hlen; simp at hlen; omega)
  obtain ⟨ha, hza⟩ := c7b_pos_spec hz
  generalize c7b_pos vs z = a at ha hza
  rw [hlen] at ha
  have glt : ∀ i < m, vs.getD i 0 < fs.length := fun i hi =>
    Quiver.CleanTrunk.reach_lt (effW_supp fs c) hx₁ ((hmem _).mp (c7b_getD_mem (by omega)))
  have gmem : ∀ i < m, vs.getD i 0 ∈ vs := fun i hi => c7b_getD_mem (by omega)
  have nx := succ_mod_lt (j := a) (show 0 < m by omega)
  have pr : prv m a < m := by unfold prv; split <;> omega
  have hne : (a + 1) % m ≠ prv m a := by rw [succ_mod ha]; unfold prv; split <;> split <;> omega
  have h1 : 0 < effW fs c z (vs.getD ((a + 1) % m) 0) := by
    rw [← hza, hadj _ _ ha nx]; exact cyc_adj_pos ha
  have h2 : 0 < effW fs c z (vs.getD (prv m a) 0) := by
    have := cyc_adj_pos pr
    rw [succ_prv (by omega) ha, ← hadj _ _ pr ha, hza, effW_symm] at this
    exact this
  have gne : vs.getD ((a + 1) % m) 0 ≠ vs.getD (prv m a) 0 := fun e =>
    hne (c7b_getD_inj hnd (by omega) (by omega) e)
  have zl : z < fs.length := by rw [← hza]; exact glt a ha
  have e1 := Quiver.Clean.wconc' hq.bal zl (glt _ nx) (glt _ pr) gne h1 h2 (hmin _ (gmem _ pr))
  have e2 := Quiver.Clean.wconc' hq.bal zl (glt _ pr) (glt _ nx) (Ne.symm gne) h2 h1
    (hmin _ (gmem _ nx))
  have e1' := hmin _ (gmem _ nx)
  have e2' := hmin _ (gmem _ pr)
  exact hP ⟨z, zl, _, glt _ nx, _, glt _ pr, gne, h1, h2, by omega, by omega⟩

theorem br2_max (f : Nat → Nat) : ∀ (l : List Nat), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨x, hx, hmax⟩ := br2_max f (b :: l) (by simp)
    by_cases h : f x ≤ f a
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax y hy) h
    · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact hmax y hy

theorem br2_two_mem {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  match l, ha, hb with
  | _ :: _ :: _, _, _ => simp
  | [], ha, _ => simp at ha
  | [x], ha, hb => simp at ha hb; omega

/-- **The P6 bridge**, from the double-edge cycle bridge. -/
theorem bridge_of_cycle2 (H2 : Br2Cycle2) : BridgeStmt := by
  intro fs c G hA hP
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have hn2 : 2 ≤ (c7b_reps fs c).length := by
    have two := G.two
    have t3 : ∀ x, c7b_IsQ fs c x → 2 ≤ (c7b_reps fs c).length := by
      rintro x ⟨h, hh, p, u, t⟩
      exact br2_two_mem ((c7b_mem_reps fs c).mpr ⟨t.lt.1, c7b_P_notQ hfs hv hc hh t⟩)
        ((c7b_mem_reps fs c).mpr ⟨t.lt.2.2, (c7b_U_notPQ (c := c) t).1⟩) t.2.2.2.1
    by_cases hq0 : c7b_IsQ fs c 0
    · exact t3 0 hq0
    by_cases hq1 : c7b_IsQ fs c 1
    · exact t3 1 hq1
    exact br2_two_mem ((c7b_mem_reps fs c).mpr ⟨by omega, hq0⟩)
      ((c7b_mem_reps fs c).mpr ⟨by omega, hq1⟩) (by omega)
  obtain ⟨r, hrm, hmax⟩ := br2_max (fun i => Yc fs c (c7b_φ fs c i))
    (List.range (c7b_reps fs c).length) (by
      intro e; rw [← List.length_eq_zero_iff, List.length_range] at e; omega)
  have hr := List.mem_range.mp hrm
  by_cases hC : CompADE (effW fs c) (c7b_φ fs c r)
  · have hnb : ∃ j, 0 < effW fs c (c7b_φ fs c r) j := by
      have step : ∀ y, Reach (br2_A fs c) y r → y ≠ r → ∃ j, 0 < br2_A fs c j r := by
        intro y h hy
        cases h with
        | refl => exact absurd rfl hy
        | step _ h' => exact ⟨_, h'⟩
      have hy : (if r = 0 then 1 else 0) < (c7b_reps fs c).length := by split <;> omega
      obtain ⟨j, hj⟩ := step _ (br2_conn G hr _ r hy hr) (by split <;> omega)
      have hjl : j < (c7b_reps fs c).length := by
        unfold br2_A Quiver.CleanTrunk.resA at hj; split at hj
        · rename_i h'; exact h'.1
        · omega
      rw [br2_A_eq G hjl hr, effW_symm] at hj
      exact ⟨_, hj⟩
    rcases c7b_compADE G hnb hC with h | ⟨m, vs, hm, hlen, hnd, hmem, hadj⟩
    · exact absurd h hA
    · left
      rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
      · exfalso
        have := hadj 0 0 (by omega) (by omega)
        rw [effW_loop] at this
        have h2 : (Quiver.cycle 1).adj 0 0 = 2 := by decide
        omega
      · exact H2 fs c G _ (c7b_φ_mem fs c hr).1 hnb vs hlen hnd hmem hadj
      · exact (br2_cyc3 G hP (c7b_φ_mem fs c hr).1 h3 hlen hnd hmem hadj).elim
  · exact .inr (br2_tree_case G hP hr hC (fun x hx => hmax x (List.mem_range.mpr hx)))

/-- **P6** from the double-edge cycle bridge and the finite statement. -/
theorem p6_of_cycle2 (H2 : Br2Cycle2) (hF : ∀ M, M ≤ 100 → P6FinAt M) : P6Stmt :=
  p6_reduce (bridge_of_cycle2 H2) hF

end Search
end Catalogue
end N2
