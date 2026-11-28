import N2Classification.Higgsless.Witness.ExSpin
import N2Classification.Higgsless.Witness.Loop

/-!
# Mixed-`SO(8)` loops, all lengths and all colourings (parametric)

`soUspLoop 3 k`: `SO(8)^k × USp(6)^k` alternating, half-hypers `½(8_{a}, 6)` with an arbitrary
label `a ∈ {v, +, −}` (`0, 1, 2`; any other value is read as `−`) at every `SO(8)`-incidence.
Every `SO(8)` node `j` is modelled by two copies, `3j` (its edge to `USp(6)_{j−1}`) and `3j+1`
(its edge to `USp(6)_j`), with the generators of `hl-target`'s models for the labels `col j`
(`ml_so8Gen`).  For a uniform node (equal labels) this is the ordinary `SO(8)` F-term
(`tr(T(M_L + M_R)) = 0` for all `T` iff `M_L + M_R = 0`).

Witness (`ml_witness`): `Q₀` (integer, `Q₀ J Q₀ᵀ = M₀`) on the edges `2j` (`SO(8)_j → USp(6)_j`)
and `i Q₀` on the edges `2j+1` (`SO(8)_{j+1} → USp(6)_j`).  `M₀ = ρ_a(Y)` for the same `Y` in all
three models, and the three trace forms agree (`ml_gen_tr`), so every `SO(8)` F-term is
`−tr(ρ_a(T) M₀) + tr(ρ_b(T) M₀) = 0`; the `USp(6)` F-terms are `Q₀ᵀQ₀ − Q₀ᵀQ₀ = 0`; the invariant
`tr((Q₀ J Q₀ᵀ)²) = −112`.
-/

namespace N2.HW

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Generator `A` of `so(8)` on the `8` with label `l` (`0`: vector, `1`: `8₊`, else `8₋`). -/
def ml_so8Gen (l A : Nat) : Mat GI :=
  if l = 0 then ex_vecGen 8 A else if l = 1 then (fun r s => ex_tget ex_d4pRaw A r s)
  else (fun r s => ex_tget ex_d4mRaw A r s)

/-- Edge `e`: `2j` joins copy `3j+1` to `USp(6)` node `3j+2`; `2j+1` joins copy
`3((j+1) mod k)` to `3j+2`. -/
def mlEdge (k e : Nat) : Nat × Nat :=
  if e % 2 = 0 then (3 * (e / 2) + 1, 3 * (e / 2) + 2) else (3 * ((e / 2 + 1) % k), 3 * (e / 2) + 2)

/-- The loop. -/
def mlQ (k : Nat) : OSQ :=
  ⟨fun v => v % 3 != 2, fun v => if v % 3 = 2 then 6 else 8, (List.range (2 * k)).map (mlEdge k)⟩

/-- `Q₀`: columns `(e₀, 2e₂ | 4e₀+2e₄, e₆ | e₃, 4e₅−4e₁)`. -/
def mlQ0 : Mat GI := fun r s =>
  match r, s with
  | 0, 0 => 1 | 2, 1 => 2 | 0, 2 => 4 | 4, 2 => 2 | 6, 3 => 1 | 3, 4 => 1 | 5, 5 => 4 | 1, 5 => -4
  | _, _ => 0

/-- `Q₀` or `i Q₀`. -/
def mlCp (p : Nat) : Mat GI := fun r s => (if p = 0 then 1 else GI.I) * mlQ0 r s

/-- The configuration. -/
def mlC : Config GI := fun e => mlCp (e % 2)

/-- Special nodes. -/
def mlSN (col : Nat → Nat × Nat) (j : Nat) : SNode :=
  ⟨[3 * j, 3 * j + 1], 64, fun i A => ml_so8Gen (if i = 0 then (col j).1 else (col j).2) A⟩

/-- Ordinary nodes: the `USp(6)` nodes (and everything beyond the quiver). -/
def mlStd (v : Nat) : Bool := v % 3 == 2

/-- Moment maps of one edge. -/
def mlM (p : Nat) : Mat GI := mmul 6 (mmul 6 (mlCp p) Jm) (tp (mlCp p))
def mlN (p : Nat) : Mat GI := mmul 8 (tp (mlCp p)) (mlCp p)

theorem ml_M1 : ∀ a < 8, ∀ b < 8, mlM 1 a b = - mlM 0 a b := by decide +kernel
theorem ml_N : ∀ a < 6, ∀ b < 6, mlN 0 a b + mlN 1 a b = 0 := by decide +kernel
/-- The three models have the same trace against `M₀` (same `Y`, same trace form). -/
theorem ml_gen_tr0 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 1 A) (mlM 0)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mlM 0)) := by
  decide +kernel
theorem ml_gen_tr1 : ∀ A < 64, tr 8 (mmul 8 (ml_so8Gen 2 A) (mlM 0)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mlM 0)) := by
  decide +kernel
theorem ml_inv : tr 8 (mmul 8 (mlM 0) (mlM 0)) = -112 := by decide +kernel

theorem ml_gen_tr (l A : Nat) (hA : A < 64) :
    tr 8 (mmul 8 (ml_so8Gen l A) (mlM 0)) = tr 8 (mmul 8 (ml_so8Gen 0 A) (mlM 0)) := by
  by_cases h0 : l = 0
  · subst h0; rfl
  by_cases h1 : l = 1
  · subst h1; exact ml_gen_tr0 A hA
  have : ml_so8Gen l A = ml_so8Gen 2 A := by unfold ml_so8Gen; simp [h0, h1]
  rw [this]; exact ml_gen_tr1 A hA

section
variable {k : Nat}

theorem mlQ_ne : (mlQ k).ne = 2 * k := by simp [mlQ, OSQ.ne]

theorem mlQ_edge {e : Nat} (he : e < 2 * k) : (mlQ k).edges.getD e (0, 0) = mlEdge k e := by
  simp [mlQ, List.getD_eq_getElem?_getD, he]

theorem mlQ_eso {e : Nat} (he : e < 2 * k) : (mlQ k).eso e = (mlEdge k e).1 := by
  unfold OSQ.eso; rw [mlQ_edge he]

theorem mlQ_esp {e : Nat} (he : e < 2 * k) : (mlQ k).esp e = (mlEdge k e).2 := by
  unfold OSQ.esp; rw [mlQ_edge he]

theorem mlQ_dim (v : Nat) : (mlQ k).dim v = if v % 3 = 2 then 6 else 8 := rfl

theorem mlQ_wf (hk : 0 < k) : (mlQ k).WF := by
  constructor
  · intro e he
    rw [mlQ_ne] at he
    rw [mlQ_eso he, mlQ_esp he]
    simp only [mlQ, mlEdge]
    split <;> simp <;> omega
  · intro v _
    show (if v % 3 = 2 then 6 else 8) % 2 = 0
    split <;> rfl

/-- The edge-moment of edge `e` at node `v`. -/
theorem ml_emom (e v a b : Nat) (he : e < 2 * k) :
    emom (mlQ k) mlC v e a b =
      (if (mlEdge k e).1 = v then mlM (e % 2) a b else 0) +
      (if (mlEdge k e).2 = v then mlN (e % 2) a b else 0) := by
  unfold emom
  rw [mlQ_eso he, mlQ_esp he]
  have h1 : (mlQ k).dim (mlEdge k e).2 = 6 := by
    rw [mlQ_dim]; unfold mlEdge; split <;> simp <;> omega
  have h2 : (mlQ k).dim (mlEdge k e).1 = 8 := by
    rw [mlQ_dim]; unfold mlEdge; split <;> simp <;> omega
  rw [h1, h2]; rfl

theorem ml_succ_mod {x k : Nat} (hx : x < k) : (x + 1) % k = if x + 1 = k then 0 else x + 1 := by
  split
  · next h => rw [h, Nat.mod_self]
  · next h => exact Nat.mod_eq_of_lt (by omega)

theorem ml_edge1_lt {k e : Nat} (hk : 0 < k) (he : e < 2 * k) : (mlEdge k e).1 < 3 * k := by
  unfold mlEdge; split
  · simp; omega
  · simp; have := Nat.mod_lt (e / 2 + 1) hk; omega

theorem ml_edge1_mod {k e : Nat} : (mlEdge k e).1 % 3 ≠ 2 := by
  unfold mlEdge; split <;> simp <;> omega

theorem ml_mom (hk : 0 < k) (v a b : Nat) : mom (mlQ k) mlC v a b =
    fsum (2 * k) (fun e => (if (mlEdge k e).1 = v then mlM (e % 2) a b else 0) +
      (if (mlEdge k e).2 = v then mlN (e % 2) a b else 0)) := by
  unfold mom; rw [mlQ_ne]; exact fsum_congr _ (fun e he => ml_emom e v a b he)

theorem ml_mom_right (hk : 0 < k) {j : Nat} (hj : j < k) (a b : Nat) :
    mom (mlQ k) mlC (3 * j + 1) a b = mlM 0 a b := by
  rw [ml_mom hk, fsum_single (p := 2 * j) (by omega)]
  · simp [mlEdge]; grind
  · intro e he hne
    have h1 : (mlEdge k e).1 ≠ 3 * j + 1 := by
      unfold mlEdge; split
      · simp; omega
      · simp; omega
    have h2 : (mlEdge k e).2 ≠ 3 * j + 1 := by unfold mlEdge; split <;> simp <;> omega
    simp [h1, h2]; grind

theorem ml_mom_sp (hk : 0 < k) {j : Nat} (hj : j < k) (a b : Nat) (ha : a < 6) (hb : b < 6) :
    mom (mlQ k) mlC (3 * j + 2) a b = 0 := by
  rw [ml_mom hk, fsum_two (p := 2 * j) (p' := 2 * j + 1) (by omega) (by omega) (by omega)]
  · have e1 : (mlEdge k (2 * j)).1 ≠ 3 * j + 2 := fun h => ml_edge1_mod (h ▸ (by omega : (3 * j + 2) % 3 = 2))
    have e2 : (mlEdge k (2 * j + 1)).1 ≠ 3 * j + 2 := fun h => ml_edge1_mod (h ▸ (by omega : (3 * j + 2) % 3 = 2))
    have f1 : (mlEdge k (2 * j)).2 = 3 * j + 2 := by simp [mlEdge]
    have f2 : (mlEdge k (2 * j + 1)).2 = 3 * j + 2 := by simp [mlEdge]; omega
    rw [if_neg e1, if_neg e2, if_pos f1, if_pos f2]
    have : (2 * j) % 2 = 0 := by omega
    have h' : (2 * j + 1) % 2 = 1 := by omega
    rw [this, h']
    have := ml_N a ha b hb; grind
  · intro e he h1 h2
    have g1 : (mlEdge k e).1 ≠ 3 * j + 2 := fun h => ml_edge1_mod (h ▸ (by omega : (3 * j + 2) % 3 = 2))
    have g2 : (mlEdge k e).2 ≠ 3 * j + 2 := by unfold mlEdge; split <;> simp <;> omega
    simp [g1, g2]; grind

/-- The incoming edge of `SO(8)` node `j`. -/
def mlIn (k j : Nat) : Nat := if j = 0 then 2 * (k - 1) + 1 else 2 * (j - 1) + 1

theorem ml_mom_left (hk : 0 < k) {j : Nat} (hj : j < k) (a b : Nat) :
    mom (mlQ k) mlC (3 * j) a b = mlM 1 a b := by
  rw [ml_mom hk, fsum_single (p := mlIn k j) (by unfold mlIn; split <;> omega)]
  · have h1 : (mlEdge k (mlIn k j)).1 = 3 * j := by
      by_cases h0 : j = 0
      · subst h0
        have e : mlIn k 0 = 2 * (k - 1) + 1 := by simp [mlIn]
        rw [e]; unfold mlEdge
        rw [if_neg (by omega)]
        have : (2 * (k - 1) + 1) / 2 = k - 1 := by omega
        simp only [this]; rw [ml_succ_mod (by omega), if_pos (by omega)]
      · have e : mlIn k j = 2 * (j - 1) + 1 := by simp [mlIn, h0]
        rw [e]; unfold mlEdge
        rw [if_neg (by omega)]
        have : (2 * (j - 1) + 1) / 2 = j - 1 := by omega
        simp only [this]; rw [ml_succ_mod (by omega), if_neg (by omega)]; omega
    have h2 : (mlEdge k (mlIn k j)).2 ≠ 3 * j := by unfold mlEdge; split <;> simp <;> omega
    have h3 : mlIn k j % 2 = 1 := by unfold mlIn; split <;> omega
    rw [if_pos h1, if_neg h2, h3]; grind
  · intro e he hne
    have h2 : (mlEdge k e).2 ≠ 3 * j := by unfold mlEdge; split <;> simp <;> omega
    have h1 : (mlEdge k e).1 ≠ 3 * j := by
      unfold mlEdge; split
      · simp; omega
      · next hodd =>
        simp only
        rw [ml_succ_mod (by omega)]
        intro h; apply hne
        by_cases h0 : j = 0
        · simp only [mlIn, h0, if_true]; split at h <;> omega
        · simp only [mlIn, h0, if_false]; split at h <;> omega
    simp [h1, h2]; grind

theorem ml_mom_out (hk : 0 < k) {v : Nat} (hv : 3 * k ≤ v) (a b : Nat) :
    mom (mlQ k) mlC v a b = 0 := by
  rw [ml_mom hk]
  apply fsum_eq_zero
  intro e he
  have h1 : (mlEdge k e).1 ≠ v := by have := ml_edge1_lt hk he; omega
  have h2 : (mlEdge k e).2 ≠ v := by unfold mlEdge; split <;> simp <;> omega
  simp [h1, h2]; grind

theorem ml_tr_congr (G X Y : Mat GI) (h : ∀ a < 8, ∀ b < 8, X a b = Y a b) :
    tr 8 (mmul 8 G X) = tr 8 (mmul 8 G Y) := by
  unfold tr mmul
  exact fsum_congr _ (fun a ha => fsum_congr _ (fun b hb => by rw [h b hb a ha]))

theorem ml_tr_neg (G : Mat GI) :
    tr 8 (mmul 8 G (mlM 1)) = - tr 8 (mmul 8 G (mlM 0)) := by
  rw [ml_tr_congr G (mlM 1) (fun a b => - mlM 0 a b) ml_M1]
  unfold tr mmul
  rw [← fsum_neg]
  exact fsum_congr _ (fun a _ => by rw [← fsum_neg]; exact fsum_congr _ (fun b _ => by grind))

theorem ml_sflat (hk : 0 < k) (col : Nat → Nat × Nat) {j : Nat} (hj : j < k) {A : Nat}
    (hA : A < 64) : (mlSN col j).F (mlQ k) mlC A = 0 := by
  unfold SNode.F
  show fsum 2 _ = 0
  rw [fsum_succ, fsum_succ, fsum_zero]
  simp only [SNode.pi, mlSN, SNode.c, List.getD_cons_zero, List.getD_cons_succ]
  have s0 : (mlQ k).so (3 * j) = true := by simp [mlQ] <;> omega
  have s1 : (mlQ k).so (3 * j + 1) = true := by simp [mlQ] <;> omega
  have d0 : (mlQ k).dim (3 * j) = 8 := by rw [mlQ_dim]; simp <;> omega
  have d1 : (mlQ k).dim (3 * j + 1) = 8 := by rw [mlQ_dim]; simp <;> omega
  rw [if_pos s0, if_pos s1, d0, d1]
  simp only [if_true, show (1 : Nat) ≠ 0 from by decide, if_false]
  rw [ml_tr_congr _ _ (mlM 1) (fun a _ b _ => ml_mom_left hk hj a b),
    ml_tr_congr _ _ (mlM 0) (fun a _ b _ => ml_mom_right hk hj a b),
    ml_tr_neg, ml_gen_tr _ _ hA, ml_gen_tr (col j).2 _ hA]
  grind

theorem ml_wtrace (hk : 0 < k) :
    wtrace (mlQ k) mlC ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩] =
      wtrace (mlQ 1) mlC ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩] := by
  have a1 : (mlQ k).eso 0 = 1 := by rw [mlQ_eso (by omega)]; simp [mlEdge]
  have a2 : (mlQ k).esp 0 = 2 := by rw [mlQ_esp (by omega)]; simp [mlEdge]
  have b1 : (mlQ 1).eso 0 = 1 := by rw [mlQ_eso (by omega)]; simp [mlEdge]
  have b2 : (mlQ 1).esp 0 = 2 := by rw [mlQ_esp (by omega)]; simp [mlEdge]
  simp only [wtrace, Zw, Step.src, Step.tgt, pm, Pf, if_true, Bool.false_eq_true, if_false,
    a1, a2, b1, b2]
  rfl

theorem ml_ne : wtrace (mlQ 1) mlC ⟨0, true⟩ [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩] ≠ 0 := by
  decide +kernel

/-- **Every mixed/uniform `SO(8)^k × USp(6)^k` loop has a Higgs-branch witness**, for all `k ≥ 1`
and every labelling `col j = (label of the edge to USp(6)_{j−1}, label of the edge to USp(6)_j)`
of the `SO(8)` incidences by `8_v, 8₊, 8₋` (`0, 1, ≥ 2`). -/
def ml_witness (k : Nat) (hk : 0 < k) (col : Nat → Nat × Nat) :
    ExWitness (mlQ k) mlStd ((List.range k).map (mlSN col)) where
  Q := mlC
  s := ⟨0, true⟩
  ss := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]
  flat := by
    intro v hv a ha b hb
    simp only [mlStd, beq_iff_eq] at hv
    by_cases hlt : v < 3 * k
    · obtain ⟨j, rfl⟩ : ∃ j, v = 3 * j + 2 := ⟨v / 3, by omega⟩
      have hd : (mlQ k).dim (3 * j + 2) = 6 := by rw [mlQ_dim]; simp <;> omega
      rw [hd] at ha hb
      exact ml_mom_sp hk (by omega) a b ha hb
    · exact ml_mom_out hk (by omega) a b
  sflat := by
    intro sn hsn A hA
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hsn
    exact ml_sflat hk col (List.mem_range.1 hj) hA
  inΓ := ⟨show 0 < (mlQ k).ne by rw [mlQ_ne]; omega, by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> (show 0 < (mlQ k).ne; rw [mlQ_ne]; omega)⟩
  closed := by
    refine ⟨⟨?_, ?_, ?_, trivial⟩, ?_⟩ <;> simp [Step.src, Step.tgt, lastTgt]
  ne := by rw [ml_wtrace hk]; exact ml_ne

end

end N2.HW
