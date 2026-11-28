import N2Classification.Higgsless.Witness.Cert

/-!
# Single loops: all lengths, all ranks (paper §3.5, "Single loops")

The `SO(m) – USp(m−2)` loop of length `2k` (`k ≥ 1`) with bifundamental half-hypers
(Figure `fig:loop`, affine `Ã_{2k−1}`).  Paper: "placing `q₀` and `i q₀` alternately on the `2k`
edges makes the two contributions cancel at every node; the quartic invariant `tr M²` of a
single edge is non-zero."

`loopQ k m n`: nodes `2j` are `SO(m)`, nodes `2j+1` are `USp(n)`; edge `2j` joins `2j` to
`2j+1`, edge `2j+1` joins `2j+2 (mod 2k)` to `2j+1`.

* `loopW k`: the witness at `m = n = 2`, `q₀ = 1₂`, factors `1, i, 1, i, …`; invariant
  `tr((q₀ J q₀ᵀ)²) = tr(J²) = -2`.
* `loop_witness`: for all `k ≥ 1` and all even `m ≥ 4`, the `SO(m) – USp(m−2)` loop of length
  `2k` has a Higgs-branch witness (padding, `Witness.ofEmb`).
-/

namespace N2.HW

/-- Edge `e` of the loop of length `2k`. -/
def loopEdge (k e : Nat) : Nat × Nat :=
  if e % 2 = 0 then (e, e + 1) else ((e + 1) % (2 * k), e)

/-- The `SO(m) – USp(n)` loop of length `2k`. -/
def loopQ (k m n : Nat) : OSQ :=
  ⟨fun v => v % 2 == 0, fun v => if v % 2 = 0 then m else n, (List.range (2 * k)).map (loopEdge k)⟩

theorem loopQ_ne (k m n : Nat) : (loopQ k m n).ne = 2 * k := by
  simp [loopQ, OSQ.ne]

theorem loopQ_edge (k m n : Nat) {e : Nat} (he : e < 2 * k) :
    (loopQ k m n).edges.getD e (0, 0) = loopEdge k e := by
  simp [loopQ, List.getD_eq_getElem?_getD, he]

theorem loopQ_eso (k m n : Nat) {e : Nat} (he : e < 2 * k) :
    (loopQ k m n).eso e = (loopEdge k e).1 := by
  unfold OSQ.eso; rw [loopQ_edge k m n he]

theorem loopQ_esp (k m n : Nat) {e : Nat} (he : e < 2 * k) :
    (loopQ k m n).esp e = (loopEdge k e).2 := by
  unfold OSQ.esp; rw [loopQ_edge k m n he]

theorem loopQ_wf (k m n : Nat) (hn : n % 2 = 0) : (loopQ k m n).WF := by
  constructor
  · intro e he
    rw [loopQ_ne] at he
    rw [loopQ_eso k m n he, loopQ_esp k m n he]
    simp only [loopQ, loopEdge]
    by_cases h : e % 2 = 0
    · simp [h]; omega
    · simp [h]
      have : (e + 1) % (2 * k) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 k)]; omega
      omega
  · intro v hv
    simp only [loopQ, beq_eq_false_iff_ne, ne_eq] at hv ⊢
    simp [hv, hn]

/-- The coefficient on edge `e`: `1` on even edges, `i` on odd edges. -/
def loopc (e : Nat) : GI := if e % 2 = 0 then 1 else GI.I

/-- The small witness configuration: `Q e = c_e · 1₂`. -/
def loopC : Config GI := fun e a b => loopc e * (if a = b then 1 else 0)

/-- Two-term sums. -/
theorem fsum_two {R : Type} [Lean.Grind.CommRing R] {n p p' : Nat} (hp : p < n) (hp' : p' < n)
    (hne : p ≠ p') {f : Nat → R} (h : ∀ k < n, k ≠ p → k ≠ p' → f k = 0) :
    fsum n f = f p + f p' := by
  have hsplit : fsum n f = fsum n (fun k => if k = p then f k else 0) +
      fsum n (fun k => if k = p then 0 else f k) := by
    rw [← fsum_add]; exact fsum_congr n (fun k _ => by by_cases hk : k = p <;> simp [hk] <;> grind)
  rw [hsplit, fsum_single hp (fun k _ hk => by simp [hk]),
    fsum_single hp' (fun k hk hk' => by
      by_cases hkp : k = p
      · simp [hkp]
      · simp [hkp, h k hk hkp hk'])]
  simp [Ne.symm hne]

theorem loopc_sq (e : Nat) : loopc e * loopc e = if e % 2 = 0 then 1 else -1 := by
  unfold loopc; by_cases h : e % 2 = 0 <;> simp [h] <;> decide

/-- At each node, the edges carry `c² = 1` and `c² = -1`. -/
theorem loop_csum_so (k : Nat) (hk : 1 ≤ k) (v : Nat) :
    fsum (2 * k) (fun e => if (loopEdge k e).1 = v then loopc e * loopc e else 0) = 0 := by
  by_cases hv : v % 2 = 0 ∧ v < 2 * k
  · -- the two edges `v` and `v - 1 (mod 2k)`
    have hp' : (v + 2 * k - 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hodd : (v + 2 * k - 1) % (2 * k) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 k)]; omega
    have hne : v ≠ (v + 2 * k - 1) % (2 * k) := by omega
    rw [fsum_two hv.2 hp' hne (fun e he h1 h2 => ?_)]
    · have e1 : (loopEdge k v).1 = v := by simp [loopEdge, hv.1]
      have e2 : (loopEdge k ((v + 2 * k - 1) % (2 * k))).1 = v := by
        simp only [loopEdge, hodd]
        simp only [Nat.one_ne_zero, if_false]
        rw [Nat.mod_add_mod]
        have : v + 2 * k - 1 + 1 = v + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv.2]
      rw [if_pos e1, if_pos e2, loopc_sq, loopc_sq, if_pos hv.1]
      simp [hodd]; decide
    · by_cases hc : (loopEdge k e).1 = v
      · exfalso
        simp only [loopEdge] at hc
        by_cases he2 : e % 2 = 0
        · simp [he2] at hc; exact h1 hc
        · simp [he2] at hc
          apply h2
          -- `(e+1) % 2k = v` with `e < 2k` odd
          have : e = (v + 2 * k - 1) % (2 * k) := by
            rcases Nat.lt_or_ge (e + 1) (2 * k) with hlt | hge
            · rw [Nat.mod_eq_of_lt hlt] at hc
              rw [← hc]; have : e + 1 + 2 * k - 1 = e + 2 * k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt he]
            · have he1 : e + 1 = 2 * k := by omega
              rw [he1, Nat.mod_self] at hc
              rw [← hc]; simp; omega
          exact this
      · simp [hc]
  · apply fsum_eq_zero
    intro e he
    have : (loopEdge k e).1 ≠ v := by
      simp only [loopEdge]
      by_cases he2 : e % 2 = 0
      · simp [he2]; omega
      · simp only [he2, if_false]
        have h1 : (e + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
        have h2 : (e + 1) % (2 * k) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 k)]; omega
        omega
    simp [this]

theorem loop_csum_sp (k : Nat) (v : Nat) :
    fsum (2 * k) (fun e => if (loopEdge k e).2 = v then loopc e * loopc e else 0) = 0 := by
  by_cases hv : v % 2 = 1 ∧ v < 2 * k
  · have hp : v - 1 < 2 * k := by omega
    have hne : v - 1 ≠ v := by omega
    rw [fsum_two hp hv.2 hne (fun e he h1 h2 => ?_)]
    · have e1 : (loopEdge k (v - 1)).2 = v := by
        simp [loopEdge, show (v - 1) % 2 = 0 by omega]; omega
      have e2 : (loopEdge k v).2 = v := by simp [loopEdge, show ¬ v % 2 = 0 by omega]
      rw [if_pos e1, if_pos e2, loopc_sq, loopc_sq, if_pos (show (v - 1) % 2 = 0 by omega),
        if_neg (show ¬ v % 2 = 0 by omega)]
      decide
    · have : (loopEdge k e).2 ≠ v := by
        simp only [loopEdge]; by_cases he2 : e % 2 = 0 <;> simp [he2] <;> omega
      simp [this]
  · apply fsum_eq_zero
    intro e he
    have : (loopEdge k e).2 ≠ v := by
      simp only [loopEdge]; by_cases he2 : e % 2 = 0 <;> simp [he2] <;> omega
    simp [this]

/-- `2 × 2` unit. -/
def I2 : Mat GI := fun a b => if a = b then 1 else 0

theorem loopC_eq (e : Nat) : loopC e = msmul (loopc e) I2 := rfl

theorem loopQ_dim (k v : Nat) : (loopQ k 2 2).dim v = 2 := by
  simp [loopQ]

theorem loop_emom (k : Nat) {e : Nat} (he : e < 2 * k) (v a b : Nat) :
    emom (loopQ k 2 2) loopC v e a b =
      (if (loopEdge k e).1 = v then loopc e * loopc e * mmul 2 (mmul 2 I2 Jm) (tp I2) a b else 0) +
      (if (loopEdge k e).2 = v then loopc e * loopc e * mmul 2 (tp I2) I2 a b else 0) := by
  unfold emom
  rw [loopQ_eso k 2 2 he, loopQ_esp k 2 2 he, loopQ_dim, loopQ_dim, loopC_eq]
  have htp : tp (msmul (loopc e) I2) = msmul (loopc e) (tp I2) := rfl
  simp only [htp, mmul_smul_left, mmul_smul_right, msmul_msmul]
  rfl

theorem loop_fflat (k : Nat) (hk : 1 ≤ k) : FFlat (loopQ k 2 2) loopC := by
  intro v a _ b _
  unfold mom
  rw [loopQ_ne, fsum_congr _ (fun e he => loop_emom k he v a b)]
  rw [fsum_add]
  have h1 : fsum (2 * k) (fun e => if (loopEdge k e).1 = v then
        loopc e * loopc e * mmul 2 (mmul 2 I2 Jm) (tp I2) a b else 0)
      = fsum (2 * k) (fun e => if (loopEdge k e).1 = v then loopc e * loopc e else 0) *
        mmul 2 (mmul 2 I2 Jm) (tp I2) a b := by
    rw [← fsum_mul_right]; exact fsum_congr _ (fun e _ => by split <;> grind)
  have h2 : fsum (2 * k) (fun e => if (loopEdge k e).2 = v then
        loopc e * loopc e * mmul 2 (tp I2) I2 a b else 0)
      = fsum (2 * k) (fun e => if (loopEdge k e).2 = v then loopc e * loopc e else 0) *
        mmul 2 (tp I2) I2 a b := by
    rw [← fsum_mul_right]; exact fsum_congr _ (fun e _ => by split <;> grind)
  rw [h1, h2, loop_csum_so k hk v, loop_csum_sp k v]
  grind

/-! ### Walk invariants only see the edges they use -/

theorem Zw_congr {R : Type} [Lean.Grind.CommRing R] (q q' : OSQ) (hso : q.so = q'.so)
    (hdim : q.dim = q'.dim) (Q : Config R) :
    ∀ (s : Step) (ss : List Step), (∀ t ∈ s :: ss, q.eso t.e = q'.eso t.e ∧ q.esp t.e = q'.esp t.e) →
      Zw q Q s ss = Zw q' Q s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro h
    have hs := h s (by simp)
    have e1 : s.tgt q = s.tgt q' := by simp [Step.tgt, hs.1, hs.2]
    rw [Zw, Zw, ih t (fun u hu => h u (List.mem_cons_of_mem _ hu)), pm, pm, Pf, Pf, e1, hso, hdim]

theorem wtrace_congr {R : Type} [Lean.Grind.CommRing R] (q q' : OSQ) (hso : q.so = q'.so)
    (hdim : q.dim = q'.dim) (Q : Config R) (s : Step) (ss : List Step)
    (h : ∀ t ∈ s :: ss, q.eso t.e = q'.eso t.e ∧ q.esp t.e = q'.esp t.e) :
    wtrace q Q s ss = wtrace q' Q s ss := by
  have hs := h s (by simp)
  unfold wtrace
  have e1 : s.src q = s.src q' := by simp [Step.src, hs.1, hs.2]
  rw [Zw_congr q q' hso hdim Q s ss h, pm, pm, Pf, Pf, e1, hso, hdim]

/-- The walk `q₀ q̄₀ q₀ q̄₀` along edge `0`. -/
def loopWalk : List Step := [⟨0, false⟩, ⟨0, true⟩, ⟨0, false⟩]

theorem loop_wtrace (k : Nat) (hk : 1 ≤ k) :
    wtrace (loopQ k 2 2) loopC ⟨0, true⟩ loopWalk = -2 := by
  have h0 : 0 < 2 * k := by omega
  have hall : ∀ t ∈ (⟨0, true⟩ :: loopWalk : List Step), t.e = 0 := by decide
  rw [wtrace_congr (loopQ k 2 2) (loopQ 1 2 2) rfl rfl loopC _ _ (fun t ht => by
    rw [hall t ht, loopQ_eso k 2 2 h0, loopQ_esp k 2 2 h0, loopQ_eso 1 2 2 (by decide : 0 < 2 * 1),
        loopQ_esp 1 2 2 (by decide : 0 < 2 * 1)]; exact ⟨rfl, rfl⟩)]
  decide +kernel

/-- The small witness: the `SO(2) – USp(2)` loop of length `2k`. -/
def loopW (k : Nat) (hk : 1 ≤ k) : Witness GI (loopQ k 2 2) where
  Q := loopC
  s := ⟨0, true⟩
  ss := loopWalk
  flat := loop_fflat k hk
  inΓ := by
    have hall : ∀ t ∈ loopWalk, t.e = 0 := by decide
    rw [loopQ_ne]; exact ⟨by simp; omega, fun t ht => by rw [hall t ht]; omega⟩
  closed := by
    have h0 : 0 < 2 * k := by omega
    refine ⟨?_, ?_⟩ <;>
      simp [loopWalk, Chain, lastTgt, Step.src, Step.tgt, loopQ_eso k 2 2 h0, loopQ_esp k 2 2 h0]
  ne := by rw [loop_wtrace k hk]; decide

/-- Identity embedding of the small loop into the `SO(m) – USp(m−2)` loop. -/
def loopEmb (k m : Nat) (hm : 4 ≤ m) : Emb (loopQ k 2 2) (loopQ k m (m - 2)) where
  φ := id
  ψ := id
  ψ_lt e he := by rw [loopQ_ne] at he ⊢; exact he
  ψ_inj _ _ _ _ h := h
  h_so e he := by
    rw [loopQ_ne] at he; show (loopQ k m (m - 2)).eso e = (loopQ k 2 2).eso e
    rw [loopQ_eso _ _ _ he, loopQ_eso _ _ _ he]
  h_sp e he := by
    rw [loopQ_ne] at he; show (loopQ k m (m - 2)).esp e = (loopQ k 2 2).esp e
    rw [loopQ_esp _ _ _ he, loopQ_esp _ _ _ he]
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by simp [loopQ]; split <;> omega

/-- **Every single-loop theory has a Higgs branch** (all lengths `2k ≥ 2`, all ranks): the
`SO(m) – USp(m−2)` loop, `m ≥ 4` even, carries an F-flat point on which a closed-walk
invariant is non-zero. -/
def loop_witness (k m : Nat) (hk : 1 ≤ k) (hm : 4 ≤ m) (hm2 : m % 2 = 0) :
    Witness GI (loopQ k m (m - 2)) :=
  Witness.ofEmb (loopQ_wf k 2 2 (by decide)) (loopQ_wf k m (m - 2) (by omega))
    (loopEmb k m hm) (loopW k hk)

end N2.HW
