import N2Classification.Higgsless.Witness.Local

/-!
# Base certificates with local matter, all ranks (`ex_`, branch `ub-exotic`)

**`V` ends** (`fa_skV1`, `fa_skV2`: `SO(12) + ½32` hanging from the tip `USp(12)` of the `D`-type
family (v) at `m = 4k`).  At `k = 3`: `exVQ = USp(12)[SO(8), SO(8), SO(12)]` (nodes `0, 1, 2, 3`;
edges `(1,0), (2,0), (3,0)`), configuration `exVC χ`:
* `SO(12) – USp(12)`: `Q = 1₁₂` (`χ = true`: `diag(−1, 1, …)`), so `Q Qᵀ`-moment `QJQᵀ = J₁₂` at
  `SO(12)`, cancelled by the local `½32_s` (`½32_c`) with `μ = −Λ`, `Λ = −J₁₂` (`exΛ`); and
  `QᵀQ = 1₁₂` at the centre;
* the legs `P₁ = i Σ_k E_(k, 2k)`, `P₂ = i Σ_k E_(k, 2k+1)` (isotropic: `PJPᵀ = 0`) with
  `P₁ᵀP₁ + P₂ᵀP₂ = −1₁₂`;
* invariant: the walk `SO(8) → USp(12) → SO(8) → USp(12) → SO(8)` (`tr(P₁JP₂ᵀP₂JP₁ᵀ) = −6`).
The `SO(12)–USp(12)` edge is then a trunk (`Witness/Insert.lean`): `exVPQ j` (`j` inserted pairs,
`k = j + 3`), and `exVAQ j` the actual ranks (`USp(12+4j)[SO(8+2j)², SO(12) …]`).

**`W` end** (`fa_skW`: `SO(10)[USp(6) + ½□ + ½14′]` at `m = 4k + 2`).  At `k = 2`:
`exWQ = USp(10)[SO(7), SO(7), SO(10)[USp(6)]]` (edges `(1,0), (2,0), (3,0), (3,4)`):
* `SO(10) – USp(6)`: columns `u_i, ū_i` (`u_i = ε_(2i) + i ε_(2i+1)`), `QᵀQ = 2 Σ (E_(2i,2i+1) +
  E_(2i+1,2i))`, cancelled at `USp(6)` by the `½14′` (`Λ = exΛW`); `QJQᵀ = −2i J₆`;
* `SO(10) – USp(10)`: `(1+i) 1₆` (cancels `−2i J₆`), legs `(1−i) E_(k,2k)`, `(1−i) E_(k,2k+1)`;
* invariant: the leg walk (`12`).  The `½□` of `USp(6)` is not used.
The `SO(10) – USp(10)` edge is a trunk: `exWPQ j`, actual ranks `exWAQ j` (`k = j + 2`).
-/

set_option Elab.async false

namespace N2.HW

/-- `F`-flatness away from the special node, from a bounded check. -/
theorem loc_flat_of_B {q : OSQ} {nV vs : Nat} {Q : Config GI}
    (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV)
    (h : ∀ v < nV, v ≠ vs → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0) :
    ∀ v, v ≠ vs → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0 := by
  intro v hv a ha b hb'
  by_cases hvn : v < nV
  · exact h v hvn hv a ha b hb'
  · unfold mom
    exact fsum_eq_zero _ (fun e he => by
      have h1 : q.eso e ≠ v := by have := (hb e he).1; omega
      have h2 : q.esp e ≠ v := by have := (hb e he).2; omega
      simp [emom, h1, h2]; grind)

/-! ## `V` -/

/-- `USp(12)[SO(8), SO(8), SO(12)]`. -/
def exVQ : OSQ := mkQ [false, true, true, true] [12, 8, 8, 12] [(1, 0), (2, 0), (3, 0)]

theorem exVQ_wf : exVQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

/-- Configuration, `½32_s` (`χ = false`) or `½32_c` (`χ = true`). -/
def exVC (χ : Bool) : Config GI := if χ then mkC
  [[[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]] else mkC
  [[[⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]]

/-- The local F-term to cancel at `SO(12)`. -/
def exΛ (χ : Bool) : Mat GI := fun r t => if χ ∧ r < 2 ∧ t < 2 then Jm r t else - Jm r t

theorem exV_flat (χ : Bool) : ∀ v < 4, v ≠ 3 → ∀ a < exVQ.dim v, ∀ b < exVQ.dim v,
    mom exVQ (exVC χ) v a b = 0 := by
  cases χ <;> decide +kernel

theorem exV_sflat (χ : Bool) : ∀ a < exVQ.dim 3, ∀ b < exVQ.dim 3,
    mom exVQ (exVC χ) 3 a b + exΛ χ a b = 0 := by
  cases χ <;> decide +kernel

theorem exV_ne (χ : Bool) : wtrace exVQ (exVC χ) ⟨0, true⟩ [⟨1, false⟩, ⟨1, true⟩, ⟨0, false⟩] ≠ 0 := by
  cases χ <;> decide +kernel

/-- **The `V` base certificate** (`k = 3`). -/
def exV (χ : Bool) : LocWitness exVQ 3 (exΛ χ) where
  Q := exVC χ
  s := ⟨0, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨0, false⟩]
  flat := loc_flat_of_B (nV := 4) (by decide) (exV_flat χ)
  sflat := exV_sflat χ
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := exV_ne χ

/-- The pattern with `j` inserted pairs on `SO(12) – USp(12)`. -/
def exVPQ (j : Nat) : OSQ := insQ exVQ 2 4 j

def exVP (χ : Bool) (j : Nat) (hj : 1 ≤ j) : LocWitness (exVPQ j) 3 (exΛ χ) :=
  (exV χ).insert exVQ_wf 2 4 j (by decide) (by decide) hj (Or.inl (by cases χ <;> decide)) (by decide)

theorem exVPQ_wf (j : Nat) : (exVPQ j).WF := insQ_wf exVQ_wf (by decide) (by decide)

/-- Actual ranks at `k = j + 3`: centre `USp(12+4j)`, legs `SO(8+2j)`, `SO(12)` (node 3), the
chain `4 + u`: `USp(12+2u)` (`u` even), `SO(14+2u)` (`u` odd). -/
def exVD (j v : Nat) : Nat :=
  if v = 0 then 12 + 4 * j else if v = 1 ∨ v = 2 then 8 + 2 * j else if v = 3 then 12
  else if (v - 4) % 2 = 0 then 12 + 2 * (v - 4) else 14 + 2 * (v - 4)

def exVAQ (j : Nat) : OSQ := { exVPQ j with dim := exVD j }

theorem exVAQ_wf (j : Nat) : (exVAQ j).WF := by
  have h := exVPQ_wf j
  refine ⟨h.edge_types, fun v hv => ?_⟩
  change (exVPQ j).so v = false at hv
  simp only [exVAQ, exVD]
  by_cases h0 : v < 4
  · have : (exVPQ j).so v = exVQ.so v := insQ_so_old _ _ _ _ h0
    rw [this] at hv
    revert hv; revert h0
    match v with
    | 0 => intro _ _; simp; omega
    | 1 => intro _ hv; exact absurd hv (by decide)
    | 2 => intro _ hv; exact absurd hv (by decide)
    | 3 => intro _ hv; exact absurd hv (by decide)
    | _ + 4 => intro h; omega
  · simp only [exVPQ, insQ, h0, if_false] at hv
    have : (v - 4) % 2 = 0 := by simpa using hv
    simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega, this]

/-- Identity embedding with padding. -/
def exVEmb (j : Nat) : Emb (exVPQ j) (exVAQ j) where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    show (exVPQ j).dim v ≤ exVD j v
    unfold exVD
    by_cases h0 : v < 4
    · rw [show (exVPQ j).dim v = exVQ.dim v from insQ_dim_old _ _ _ _ h0]
      revert h0
      match v with
      | 0 => intro _; simp [exVQ, mkQ]
      | 1 => intro _; simp [exVQ, mkQ]
      | 2 => intro _; simp [exVQ, mkQ]
      | 3 => intro _; simp [exVQ, mkQ]
      | _ + 4 => intro h; omega
    · simp only [exVPQ, insQ, h0, if_false]
      have e1 : exVQ.dim (exVQ.esp 2) = 12 := by decide
      have e2 : exVQ.dim (exVQ.eso 2) = 12 := by decide
      rw [e1, e2]
      simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega]
      split <;> omega

/-- **`V` end, actual ranks, `k = j + 3 ≥ 4`.** -/
def exVA (χ : Bool) (j : Nat) (hj : 1 ≤ j) : LocWitness (exVAQ j) 3 (exΛ χ) :=
  LocWitness.ofEmb (exVPQ_wf j) (exVAQ_wf j) (exVEmb j) (exVP χ j hj) (ev := 2)
    (by rw [exVPQ, insQ_ne]; show 2 < 3 + 2 * j; omega)
    (Or.inl (by rw [exVPQ, insQ_eso_old _ _ _ _ (by decide)]; rfl))
    (by show (exVPQ j).dim 3 = exVD j 3
        rw [exVPQ, insQ_dim_old _ _ _ _ (by decide)]; rfl)

/-! ## `W` -/

/-- `USp(10)[SO(7), SO(7), SO(10)[USp(6)]]`. -/
def exWQ : OSQ := mkQ [false, true, true, true, false] [10, 7, 7, 10, 6] [(1, 0), (2, 0), (3, 0), (3, 4)]

theorem exWQ_wf : exWQ.WF := mkQ_wf _ _ _ (by decide) (by decide)

def exWC : Config GI := mkC
  [[[⟨1, -1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨1, -1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨1, -1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[0, ⟨1, -1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨1, -1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨1, -1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[⟨1, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, ⟨1, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, ⟨1, 1⟩, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, ⟨1, 1⟩, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, ⟨1, 1⟩, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, ⟨1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[1, 1, 0, 0, 0, 0], [⟨0, 1⟩, ⟨0, -1⟩, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, ⟨0, 1⟩, ⟨0, -1⟩, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 0, ⟨0, 1⟩, ⟨0, -1⟩], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]]

/-- The local F-term to cancel at `USp(6)`. -/
def exΛW : Mat GI := fun r t =>
  if (r % 2 = 0 ∧ t = r + 1) ∨ (t % 2 = 0 ∧ r = t + 1) then -2 else 0

theorem exW_flat : ∀ v < 5, v ≠ 4 → ∀ a < exWQ.dim v, ∀ b < exWQ.dim v,
    mom exWQ exWC v a b = 0 := by decide +kernel

theorem exW_sflat : ∀ a < exWQ.dim 4, ∀ b < exWQ.dim 4, mom exWQ exWC 4 a b + exΛW a b = 0 := by
  decide +kernel

theorem exW_ne : wtrace exWQ exWC ⟨0, true⟩ [⟨1, false⟩, ⟨1, true⟩, ⟨0, false⟩] ≠ 0 := by
  decide +kernel

/-- **The `W` base certificate** (`k = 2`). -/
def exW : LocWitness exWQ 4 exΛW where
  Q := exWC
  s := ⟨0, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨0, false⟩]
  flat := loc_flat_of_B (nV := 5) (by decide) exW_flat
  sflat := exW_sflat
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := exW_ne

/-- The pattern with `j` inserted pairs on `SO(10) – USp(10)`. -/
def exWPQ (j : Nat) : OSQ := insQ exWQ 2 5 j

def exWP (j : Nat) (hj : 1 ≤ j) : LocWitness (exWPQ j) 4 exΛW :=
  exW.insert exWQ_wf 2 5 j (by decide) (by decide) hj (Or.inl (by decide)) (by decide)

theorem exWPQ_wf (j : Nat) : (exWPQ j).WF := insQ_wf exWQ_wf (by decide) (by decide)

/-- Actual ranks at `k = j + 2`: centre `USp(10+4j)`, legs `SO(7+2j)`, `SO(10)` (3), `USp(6)` (4),
the chain `5 + u`: `USp(10+2u)` (`u` even), `SO(12+2u)` (`u` odd). -/
def exWD (j v : Nat) : Nat :=
  if v = 0 then 10 + 4 * j else if v = 1 ∨ v = 2 then 7 + 2 * j else if v = 3 then 10
  else if v = 4 then 6 else if (v - 5) % 2 = 0 then 10 + 2 * (v - 5) else 12 + 2 * (v - 5)

def exWAQ (j : Nat) : OSQ := { exWPQ j with dim := exWD j }

theorem exWAQ_wf (j : Nat) : (exWAQ j).WF := by
  have h := exWPQ_wf j
  refine ⟨h.edge_types, fun v hv => ?_⟩
  change (exWPQ j).so v = false at hv
  simp only [exWAQ, exWD]
  by_cases h0 : v < 5
  · have : (exWPQ j).so v = exWQ.so v := insQ_so_old _ _ _ _ h0
    rw [this] at hv
    revert hv; revert h0
    match v with
    | 0 => intro _ _; simp; omega
    | 1 => intro _ hv; exact absurd hv (by decide)
    | 2 => intro _ hv; exact absurd hv (by decide)
    | 3 => intro _ hv; exact absurd hv (by decide)
    | 4 => intro _ _; simp
    | _ + 5 => intro h; omega
  · simp only [exWPQ, insQ, h0, if_false] at hv
    have : (v - 5) % 2 = 0 := by simpa using hv
    simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega,
      show v ≠ 4 by omega, this]

def exWEmb (j : Nat) : Emb (exWPQ j) (exWAQ j) where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    show (exWPQ j).dim v ≤ exWD j v
    unfold exWD
    by_cases h0 : v < 5
    · rw [show (exWPQ j).dim v = exWQ.dim v from insQ_dim_old _ _ _ _ h0]
      revert h0
      match v with
      | 0 => intro _; simp [exWQ, mkQ]
      | 1 => intro _; simp [exWQ, mkQ]
      | 2 => intro _; simp [exWQ, mkQ]
      | 3 => intro _; simp [exWQ, mkQ]
      | 4 => intro _; simp [exWQ, mkQ]
      | _ + 5 => intro h; omega
    · simp only [exWPQ, insQ, h0, if_false]
      have e1 : exWQ.dim (exWQ.esp 2) = 10 := by decide
      have e2 : exWQ.dim (exWQ.eso 2) = 10 := by decide
      rw [e1, e2]
      simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega, show v ≠ 3 by omega,
        show v ≠ 4 by omega]
      split <;> omega

/-- **`W` end, actual ranks, `k = j + 2 ≥ 3`.** -/
def exWA (j : Nat) (hj : 1 ≤ j) : LocWitness (exWAQ j) 4 exΛW :=
  LocWitness.ofEmb (exWPQ_wf j) (exWAQ_wf j) (exWEmb j) (exWP j hj) (ev := 3)
    (by rw [exWPQ, insQ_ne]; show 3 < 4 + 2 * j; omega)
    (Or.inr (by rw [exWPQ, insQ_esp_old _ _ _ _ (by decide) (by decide)]; rfl))
    (by show (exWPQ j).dim 4 = exWD j 4
        rw [exWPQ, insQ_dim_old _ _ _ _ (by decide)]; rfl)

end N2.HW
