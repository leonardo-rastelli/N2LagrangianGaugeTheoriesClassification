import N2Classification.Higgsless.DTilde.PathZ

/-!
# Path-type mixed `SO(7)`: the structure near the mixed vertex (`dpa_`)

`C : TreeCtx s (dtilde M)`, a flavor-free realisation, and an `SO(7)` vertex `x` acting through
`8_s` on an edge `e` to a **path** vertex `q` and through another irrep on an edge `e'`.

* `dpa_fork`: `M ≥ 2` and `x` is a fork: `x = 0, q = 1` or `x = M, q = M − 1`.
  (The `USp` vertex `q` sees the `8_s` as an `8`, so `Z_q ≥ 6`; at an interior `x` the other
  neighbour has `Z ≤ 4`, and concavity with the fork condition at the far end is violated.)
* `dpa_end0`, `dpa_endM`: the labels are `Z_q = 6`, leaves of `x` `2`, the next vertex `≤ 6`,
  and for `M ≥ 3` the next two are `6, 6` (the `SO(8) – USp(6)` plateau starts).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section DpaStruct
open TreeCtx
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

omit D hfs hff hb hM in
theorem dpa_ends_uniq {e a b b' : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (h' : C.Ends e a b') : b = b' := by
  have := C.ne12 e he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

omit D hfs hff hb hM in
theorem dpa_ends_symm {e a b : Nat} (h : C.Ends e a b) : C.Ends e b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

/-- Costs at a `USp` vertex are `≥ 5`. -/
theorem dpa_c5 {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hT : roleSO (dtRho C a) = false) : 5 ≤ C.Cn e a := by
  have G := dpa_edge C D hfs hff hb hM he h
  have hl := Ends.lt C he h; rw [dt_m] at hl
  have tb : roleSO (dtRho C b) = true := by rw [G.1, hT]; rfl
  have := ((dpa_bud C D hfs hff hb hM hl.2).1 tb).2
  have := (G.2.2 hT).1
  omega

/-- **The `USp` vertex seeing the `8_s`**: label `≥ 6` (`≥ 8` at a fork). -/
theorem dpa_q6 {e q x : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e q x) (hq : q ≤ M)
    (hT : roleSO (dtRho C q) = false) (h8 : 8 ≤ C.Cn e q) :
    6 ≤ dpaZ C q ∧ (q = 0 ∨ q = M → 8 ≤ dpaZ C q) := by
  obtain ⟨hbq, -, hev, -⟩ := (dpa_bud C D hfs hff hb hM (a := q) (by omega)).2 hT
  have hbud := C.load_le_budget hb (a := q) (by rw [dt_m]; omega)
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  by_cases h0 : q = 0
  · subst h0
    have hl := dpa_load0 C D hM
    obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
    have a0 := dpa_c5 C D hfs hff hb hM (L (by omega)) E0 hT
    have a1 := dpa_c5 C D hfs hff hb hM (L (by omega)) E1 hT
    have a4 := dpa_c5 C D hfs hff hb hM (L (by omega)) E4 hT
    rcases dt_inc C he h with ⟨-, h' | h' | h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;>
      (try subst h') <;> first | omega | (constructor <;> intros <;> omega)
  by_cases hMq : q = M
  · subst hMq
    have hl := dpa_loadM C D hM
    obtain ⟨E2, E3, E5⟩ := dt_EM C hM
    have a0 := dpa_c5 C D hfs hff hb hM (L (by omega)) E2 hT
    have a1 := dpa_c5 C D hfs hff hb hM (L (by omega)) E3 hT
    have a4 := dpa_c5 C D hfs hff hb hM (L (by omega)) E5 hT
    rcases dt_inc C he h with ⟨h', -⟩ | ⟨-, h' | h' | h'⟩ | ⟨-, h', -⟩ | ⟨h', -⟩ <;>
      (try subst h') <;> first | omega | (constructor <;> intros <;> omega)
  · have hl := dpa_loadMid C D (a := q) (by omega) (by omega)
    obtain ⟨E1, E2⟩ := dt_EMid C (a := q) (by omega) (by omega)
    have a1 := dpa_c5 C D hfs hff hb hM (L (by omega)) E1 hT
    have a2 := dpa_c5 C D hfs hff hb hM (L (by omega)) E2 hT
    rcases dt_inc C he h with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, h' | h'⟩ | ⟨h', -⟩ <;>
      (try subst h') <;> first | omega | (constructor <;> intros <;> omega)

/-- An `SO(7)` fork at `0`: `Z₁ ≤ 6`, and leaves of label `2` if `Z₁ = 6`. -/
theorem dpa_x0 (hB : C.K 0 = .fac (.B 3)) :
    dpaZ C 1 ≤ 6 ∧ (dpaZ C 1 = 6 → dpaZ C (M + 1) = 2 ∧ dpaZ C (M + 2) = 2) := by
  obtain ⟨T0, Z0⟩ := dpa_B3 C hB
  obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
  have hl := dt_load0 C hM
  have hbud := C.load_le_budget hb (a := 0) (by rw [dt_m]; omega)
  rw [hB] at hbud; simp only [budget] at hbud
  have G0 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 0) (by omega)) E0
  have G1 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 1) (by omega)) E1
  have G4 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 4) (by omega)) E4
  have t1 : roleSO (dtRho C (M + 1)) = false := by rw [G0.1, T0]; rfl
  have t2 : roleSO (dtRho C (M + 2)) = false := by rw [G1.1, T0]; rfl
  have z1 := ((dpa_bud C D hfs hff hb hM (a := M + 1) (by omega)).2 t1).2.1
  have z2 := ((dpa_bud C D hfs hff hb hM (a := M + 2) (by omega)).2 t2).2.1
  have c0 := G0.2.1 T0; have c1 := G1.2.1 T0; have c4 := G4.2.1 T0
  exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- An `SO(7)` fork at `M`. -/
theorem dpa_xM (hB : C.K M = .fac (.B 3)) :
    dpaZ C (M - 1) ≤ 6 ∧ (dpaZ C (M - 1) = 6 → dpaZ C (M + 3) = 2 ∧ dpaZ C (M + 4) = 2) := by
  obtain ⟨T0, Z0⟩ := dpa_B3 C hB
  obtain ⟨E2, E3, E5⟩ := dt_EM C hM
  have hl := dt_loadM C hM
  have hbud := C.load_le_budget hb (a := M) (by rw [dt_m]; omega)
  rw [hB] at hbud; simp only [budget] at hbud
  have G0 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 2) (by omega)) E2
  have G1 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := 3) (by omega)) E3
  have G4 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := M + 3) (by omega)) E5
  have t1 : roleSO (dtRho C (M + 3)) = false := by rw [G0.1, T0]; rfl
  have t2 : roleSO (dtRho C (M + 4)) = false := by rw [G1.1, T0]; rfl
  have z1 := ((dpa_bud C D hfs hff hb hM (a := M + 3) (by omega)).2 t1).2.1
  have z2 := ((dpa_bud C D hfs hff hb hM (a := M + 4) (by omega)).2 t2).2.1
  have c0 := G0.2.1 T0; have c1 := G1.2.1 T0; have c4 := G4.2.1 T0
  exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- **The mixed `SO(7)` is a fork** (and `M ≥ 2`). -/
theorem dpa_fork {x e q e' w : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e x q)
    (hq : q ≤ M) (hB : C.K x = .fac (.B 3)) (hS : C.Rp e x = .S)
    (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' x w) (hS' : C.Rp e' x ≠ .S) :
    2 ≤ M ∧ ((x = 0 ∧ e = 4 ∧ q = 1) ∨ (x = M ∧ e = M + 3 ∧ q = M - 1)) := by
  obtain ⟨Tx, Zx⟩ := dpa_B3 C hB
  have hqx := dpa_ends_symm C h
  have G := dpa_edge C D hfs hff hb hM he hqx
  have Tq : roleSO (dtRho C q) = false := by
    have h1 := G.1; rw [Tx] at h1; revert h1; cases roleSO (dtRho C q) <;> simp
  have h8 : 8 ≤ C.Cn e q := by have := (G.2.2 Tq).2 hB hS; omega
  obtain ⟨q6, qf⟩ := dpa_q6 C D hfs hff hb hM he hqx hq Tq h8
  -- `x` is on the path
  have hxM : x ≤ M := by
    refine Classical.byContradiction fun hx => ?_
    rcases dt_inc C he h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, r1, -⟩
    · omega
    · omega
    · omega
    rcases dt_inc C he' h' with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, r2, -⟩
    · omega
    · omega
    · omega
    have : e = e' := by omega
    subst this; exact hS' hS
  by_cases hx0 : x = 0
  · subst hx0
    have : e = 4 ∧ q = 1 := by
      obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
      rcases dt_inc C he h with ⟨-, h1 | h1 | h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · subst h1; have := dpa_ends_uniq C he h E0; omega
      · subst h1; have := dpa_ends_uniq C he h E1; omega
      · subst h1; exact ⟨rfl, dpa_ends_uniq C he h E4⟩
      · have : M = 0 := by omega
        omega
      · omega
      · omega
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    refine Classical.byContradiction fun h2 => ?_
    have := qf (Or.inr (by omega))
    have := (dpa_x0 C D hfs hff hb hM hB).1
    omega
  by_cases hxM' : x = M
  · subst hxM'
    have : e = x + 3 ∧ q = x - 1 := by
      obtain ⟨E2, E3, E5⟩ := dt_EM C hM
      rcases dt_inc C he h with ⟨h0, -⟩ | ⟨-, h1 | h1 | h1⟩ | ⟨-, h0, -⟩ | ⟨h0, -⟩
      · omega
      · subst h1; have := dpa_ends_uniq C he h E2; omega
      · subst h1; have := dpa_ends_uniq C he h E3; omega
      · subst h1; exact ⟨rfl, dpa_ends_uniq C he h E5⟩
      · omega
      · omega
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
    refine Classical.byContradiction fun h2 => ?_
    have := qf (Or.inl (by omega))
    have := (dpa_xM C D hfs hff hb hM hB).1
    omega
  -- `x` interior: impossible
  exfalso
  obtain ⟨E1, E2⟩ := dt_EMid C (a := x) (by omega) (by omega)
  have hc := (dpa_int C D hfs hff hb hM (a := x) (by omega) (by omega)).1
  have G1 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := x + 3) (by omega)) E1
  have G2 := dpa_edge C D hfs hff hb hM (dt_lt (M := M) (e := x + 4) (by omega)) E2
  have t1 : roleSO (dtRho C (x - 1)) = false := by rw [G1.1, Tx]; rfl
  have t2 : roleSO (dtRho C (x + 1)) = false := by rw [G2.1, Tx]; rfl
  have p1 := dpa_pathUSp C D hfs hff hb hM (a := x - 1) (by omega) t1
  have p2 := dpa_pathUSp C D hfs hff hb hM (a := x + 1) (by omega) t2
  rcases dt_inc C he h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, h1 | h1⟩ | ⟨h0, -⟩
  · omega
  · omega
  · subst h1
    have := dpa_ends_uniq C he h E1
    subst this
    -- `q = x - 1`: reflect
    have hint := dpa_int_refl (dpa_intAll C D hfs hff hb hM)
    have hend := (dpa_fM C D hfs hff hb hM).1
    refine dpa_noInt (fun j => dpaZ C (M - j)) M (M - x) hint ?_ (by omega) (by omega) ?_ ?_
    · show dpaZ C (M - 1) + 4 ≤ 2 * dpaZ C (M - 0); rw [Nat.sub_zero]; exact hend
    · show dpaZ C (M - (M - x)) = 5; rw [show M - (M - x) = x by omega]; exact Zx
    · show dpaZ C (M - (M - x - 1)) ≤ 4; rw [show M - (M - x - 1) = x + 1 by omega]; omega
  · subst h1
    have := dpa_ends_uniq C he h E2
    subst this
    exact dpa_noInt (dpaZ C) M x (dpa_intAll C D hfs hff hb hM) (dpa_f0 C D hfs hff hb hM).1
      (by omega) (by omega) Zx (by omega)
  · omega

theorem dpa_Tnext {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    {t : Bool} (ht : roleSO (dtRho C a) = t) : roleSO (dtRho C b) = !t := by
  rw [(dpa_edge C D hfs hff hb hM he h).1, ht]

theorem dpa_even {a : Nat} (ha : a < M + 5) (ht : roleSO (dtRho C a) = false) :
    dpaZ C a % 2 = 0 :=
  ((dpa_bud C D hfs hff hb hM ha).2 ht).2.2.1

/-- **Labels at an `SO(7)` fork `0` with `8_s` on the path.** -/
theorem dpa_end0 (hM2 : 2 ≤ M) (hB : C.K 0 = .fac (.B 3)) (hS : C.Rp 4 0 = .S) :
    dpaZ C 1 = 6 ∧ dpaZ C (M + 1) = 2 ∧ dpaZ C (M + 2) = 2 ∧
    (3 ≤ M → dpaZ C 2 = 6 ∧ dpaZ C 3 = 6) := by
  obtain ⟨Tx, Zx⟩ := dpa_B3 C hB
  obtain ⟨-, -, E4⟩ := dt_E0 C hM
  have l4 := dt_lt (M := M) (e := 4) (by omega)
  have E4' := dpa_ends_symm C E4
  have G := dpa_edge C D hfs hff hb hM l4 E4'
  have T1 : roleSO (dtRho C 1) = false := dpa_Tnext C D hfs hff hb hM l4 E4 Tx
  have h8 : 8 ≤ C.Cn 4 1 := by have := (G.2.2 T1).2 hB hS; omega
  have q6 := (dpa_q6 C D hfs hff hb hM l4 E4' (by omega) T1 h8).1
  obtain ⟨x1, xl⟩ := dpa_x0 C D hfs hff hb hM hB
  have z1 : dpaZ C 1 = 6 := by omega
  obtain ⟨l1, l2⟩ := xl z1
  refine ⟨z1, l1, l2, fun h3 => ?_⟩
  have st := (dpa_int C D hfs hff hb hM (a := 1) (by omega) (by omega)).2 T1 (Or.inl ⟨hB, hS⟩)
  change dpaZ C 0 + dpaZ C 2 + 1 ≤ 2 * dpaZ C 1 at st
  refine dpa_two (dpaZ C) M (dpa_intAll C D hfs hff hb hM) (dpa_fM C D hfs hff hb hM).1 h3 z1
    (by omega) (fun hM3 _ => ?_)
  subst hM3
  have E5 : C.Ends 5 1 2 := dt_E_fwd C (i := 1) (by omega)
  have E6 : C.Ends 6 2 3 := dt_E_fwd C (i := 2) (by omega)
  have T2 := dpa_Tnext C D hfs hff hb hM (dt_lt (M := 3) (e := 5) (by omega)) E5 T1
  have T3 := dpa_Tnext C D hfs hff hb hM (dt_lt (M := 3) (e := 6) (by omega)) E6 T2
  have := dpa_even C D hfs hff hb hM (a := 3) (by omega) T3
  omega

/-- **Labels at an `SO(7)` fork `M` with `8_s` on the path.** -/
theorem dpa_endM (hM2 : 2 ≤ M) (hB : C.K M = .fac (.B 3)) (hS : C.Rp (M + 3) M = .S) :
    dpaZ C (M - 1) = 6 ∧ dpaZ C (M + 3) = 2 ∧ dpaZ C (M + 4) = 2 ∧
    (3 ≤ M → dpaZ C (M - 2) = 6 ∧ dpaZ C (M - 3) = 6) := by
  obtain ⟨Tx, Zx⟩ := dpa_B3 C hB
  obtain ⟨-, -, E5⟩ := dt_EM C hM
  have l5 := dt_lt (M := M) (e := M + 3) (by omega)
  have E5' := dpa_ends_symm C E5
  have G := dpa_edge C D hfs hff hb hM l5 E5'
  have T1 : roleSO (dtRho C (M - 1)) = false := dpa_Tnext C D hfs hff hb hM l5 E5 Tx
  have h8 : 8 ≤ C.Cn (M + 3) (M - 1) := by have := (G.2.2 T1).2 hB hS; omega
  have q6 := (dpa_q6 C D hfs hff hb hM l5 E5' (by omega) T1 h8).1
  obtain ⟨x1, xl⟩ := dpa_xM C D hfs hff hb hM hB
  have z1 : dpaZ C (M - 1) = 6 := by omega
  obtain ⟨l1, l2⟩ := xl z1
  refine ⟨z1, l1, l2, fun h3 => ?_⟩
  have st := (dpa_int C D hfs hff hb hM (a := M - 1) (by omega) (by omega)).2 T1 (Or.inr (by
    rw [show M - 1 + 1 = M by omega, show M - 1 + 4 = M + 3 by omega]; exact ⟨hB, hS⟩))
  rw [show M - 1 - 1 = M - 2 by omega, show M - 1 + 1 = M by omega] at st
  have hint := dpa_int_refl (dpa_intAll C D hfs hff hb hM)
  have hend : dpaZ C (M - (M - 1)) + 4 ≤ 2 * dpaZ C (M - M) := by
    rw [show M - (M - 1) = 1 by omega, Nat.sub_self]; exact (dpa_f0 C D hfs hff hb hM).1
  have := dpa_two (fun j => dpaZ C (M - j)) M hint hend h3 z1 (by show dpaZ C (M - 2) ≤ 6; omega)
    (fun hM3 _ => ?_)
  · exact this
  subst hM3
  have E4 : C.Ends 4 0 1 := dt_E_fwd C (i := 0) (by omega)
  have E5 : C.Ends 5 1 2 := dt_E_fwd C (i := 1) (by omega)
  have T2' : roleSO (dtRho C 2) = false := T1
  have T1' := dpa_Tnext C D hfs hff hb hM (dt_lt (M := 3) (e := 5) (by omega)) (dpa_ends_symm C E5) T2'
  have T0 := dpa_Tnext C D hfs hff hb hM (dt_lt (M := 3) (e := 4) (by omega)) (dpa_ends_symm C E4) T1'
  have := dpa_even C D hfs hff hb hM (a := 0) (by omega) T0
  show dpaZ C (3 - 3) ≤ 4
  simp only [Nat.sub_self]
  rename_i h5
  change dpaZ C 0 ≤ 5 at h5
  omega

/-- Exact cost of a pattern edge. -/
theorem dpa_cost {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    ∃ σ, roleOf (C.K b) (C.Rp e b) = some σ ∧ C.Cn e a = ell (C.K a) (C.Rp e a) * roleDim σ := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
  obtain ⟨ρ, σ, -, r2, -, -, -, ct, -⟩ :=
    F3 (dt_no_so4 C D hfs hff hb hM hl.1) (dt_no_so4 C D hfs hff hb hM hl.2)
  exact ⟨σ, r2, ct⟩

/-- At a `USp`-type vertex every edge uses the defining irrep. -/
theorem dpa_repF {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hT : roleSO (dtRho C a) = false) : C.Rp e a = .F := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨ρ, r, s1, t, -⟩ := dpa_rso C D hfs hff hb hM he h
  have hna : ¬ (C.K a = .fac (.A 1) ∧ C.Rp e a = .adj) :=
    fun ⟨hA, hr⟩ => dt_no_adj C D hfs hff hb hM he h hA hr
  rw [hT] at t
  exact ((dpa_tab r s1 (dpa_adm C D hfs hl.1) hna).2 t).1

/-- An `SO`-type vertex of label `6` is an `SO(8)` acting through `8_v`. -/
theorem dpa_D4 {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hT : roleSO (dtRho C a) = true) (hZ : dpaZ C a = 6) :
    C.K a = .fac (.D 4) ∧ C.Rp e a = .V := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  have hbud := ((dpa_bud C D hfs hff hb hM hl.1).1 hT).1
  rw [hZ] at hbud
  obtain ⟨ρ, r, s1, t, -⟩ := dpa_rso C D hfs hff hb hM he h
  rw [hT] at t
  have hna : ¬ (C.K a = .fac (.A 1) ∧ C.Rp e a = .adj) :=
    fun ⟨hA, hr⟩ => dt_no_adj C D hfs hff hb hM he h hA hr
  generalize C.K a = k at hbud r hna ⊢
  generalize C.Rp e a = rr at r hna ⊢
  rcases ade_roleOf_inv r with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [budget] at hbud
  · have : n = 5 := by omega
    subst this; simp [ade_SD, cov_roleSD] at s1
  · simp [roleSO, ade_SD, cov_roleSD] at t
  · omega
  · have : n = 4 := by omega
    subst this; exact ⟨rfl, rfl⟩

/-- **The local structure at the mixed fork**, in any orientation. -/
theorem dpa_local {u l1 l2 q z w j1 j2 eq ez ew : Nat}
    (hj1 : j1 < (dtilde M).edges.length) (hj2 : j2 < (dtilde M).edges.length)
    (heq : eq < (dtilde M).edges.length) (hez : ez < (dtilde M).edges.length)
    (hew : ew < (dtilde M).edges.length)
    (E1 : C.Ends j1 u l1) (E2 : C.Ends j2 u l2) (Eq : C.Ends eq u q) (Ez : C.Ends ez q z)
    (Ew : C.Ends ew z w) (hB : C.K u = .fac (.B 3)) (hS : C.Rp eq u = .S)
    (zq : dpaZ C q = 6) (zz : dpaZ C z = 6) (zw : dpaZ C w = 6) (zl1 : dpaZ C l1 = 2)
    (zl2 : dpaZ C l2 = 2)
    (Lu : load s (C.vx u) = C.Cn j1 u + C.Cn j2 u + C.Cn eq u)
    (Lq : load s (C.vx q) = C.Cn eq q + C.Cn ez q)
    (Lz : load s (C.vx z) = C.Cn ez z + C.Cn ew z)
    (Ll1 : load s (C.vx l1) = C.Cn j1 l1) (Ll2 : load s (C.vx l2) = C.Cn j2 l2) :
    C.K l1 = .fac (.A 1) ∧ C.K l2 = .fac (.A 1) ∧ C.K q = .fac (.C 3) ∧ C.K z = .fac (.D 4) ∧
    C.Rp j1 l1 = .F ∧ C.Rp j2 l2 = .F ∧ C.Rp eq q = .F ∧ C.Rp ez q = .F ∧ C.Rp ez z = .V ∧
    (C.Rp j1 u = .S ∨ C.Rp j1 u = .V) ∧ (C.Rp j2 u = .S ∨ C.Rp j2 u = .V) ∧
    (s.nodes.getD (C.vx u) dfltNode).residual = 0 ∧
    (s.nodes.getD (C.vx q) dfltNode).residual = 0 ∧
    (s.nodes.getD (C.vx z) dfltNode).residual = 0 ∧
    (s.nodes.getD (C.vx l1) dfltNode).residual = (if C.Rp j1 u = .S then 0 else 1) ∧
    (s.nodes.getD (C.vx l2) dfltNode).residual = (if C.Rp j2 u = .S then 0 else 1) := by
  have lt := fun {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) =>
    (show a < M + 5 ∧ b < M + 5 by have := Ends.lt C he h; rw [dt_m] at this; exact this)
  obtain ⟨Tu, Zu⟩ := dpa_B3 C hB
  have Tl1 := dpa_Tnext C D hfs hff hb hM hj1 E1 Tu
  have Tl2 := dpa_Tnext C D hfs hff hb hM hj2 E2 Tu
  have Tq := dpa_Tnext C D hfs hff hb hM heq Eq Tu
  have Tz := dpa_Tnext C D hfs hff hb hM hez Ez Tq
  simp only [Bool.not_true, Bool.not_false] at Tl1 Tl2 Tq Tz
  -- kinds
  have kl : ∀ {a}, a < M + 5 → roleSO (dtRho C a) = false → dpaZ C a = 2 → C.K a = .fac (.A 1) :=
    fun ha hT hz => ((dpa_bud C D hfs hff hb hM ha).2 hT).2.2.2.1 hz
  have kl1 := kl (lt hj1 E1).2 Tl1 zl1
  have kl2 := kl (lt hj2 E2).2 Tl2 zl2
  have kq : C.K q = .fac (.C 3) := by
    obtain ⟨-, -, -, -, n, hn, hk⟩ := (dpa_bud C D hfs hff hb hM (lt heq Eq).2).2 Tq
    have : dpaZ C q = roleDim (dtRho C q) := by unfold dpaZ; rw [Tq]; rfl
    rcases hk with hk | ⟨h1, -⟩
    · have : n = 3 := by omega
      subst this; exact hk
    · omega
  obtain ⟨kz, rzz⟩ := dpa_D4 C D hfs hff hb hM hez (dpa_ends_symm C Ez) Tz zz
  -- irreps
  have rl1 := dpa_repF C D hfs hff hb hM hj1 (dpa_ends_symm C E1) Tl1
  have rl2 := dpa_repF C D hfs hff hb hM hj2 (dpa_ends_symm C E2) Tl2
  have rq1 := dpa_repF C D hfs hff hb hM heq (dpa_ends_symm C Eq) Tq
  have rq2 := dpa_repF C D hfs hff hb hM hez Ez Tq
  have ru : ∀ {j l}, j < (dtilde M).edges.length → C.Ends j u l → (C.Rp j u = .S ∨ C.Rp j u = .V) := by
    intro j l hj E
    obtain ⟨ρ, r, -⟩ := dpa_rso C D hfs hff hb hM hj E
    rw [hB] at r
    rcases ade_B3_roles r with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  -- costs
  have cu1 := (dpa_edge C D hfs hff hb hM hj1 E1).2.1 Tu
  have cu2 := (dpa_edge C D hfs hff hb hM hj2 E2).2.1 Tu
  have cuq := (dpa_edge C D hfs hff hb hM heq Eq).2.1 Tu
  have cz1 := (dpa_edge C D hfs hff hb hM hez (dpa_ends_symm C Ez)).2.1 Tz
  have cz2 := (dpa_edge C D hfs hff hb hM hew Ew).2.1 Tz
  have cq1 : C.Cn eq q = 8 := by
    obtain ⟨σ, r, ct⟩ := dpa_cost C D hfs hff hb hM heq (dpa_ends_symm C Eq)
    rw [hB, hS] at r; simp only [roleOf, Option.some.injEq] at r; subst r
    rw [ct, kq, rq1]; rfl
  have cq2 : C.Cn ez q = 8 := by
    obtain ⟨σ, r, ct⟩ := dpa_cost C D hfs hff hb hM hez Ez
    rw [kz, rzz] at r; simp only [roleOf, Option.some.injEq] at r; subst r
    rw [ct, kq, rq2]; rfl
  have cl : ∀ {j l}, j < (dtilde M).edges.length → C.Ends j u l → C.K l = .fac (.A 1) →
      C.Rp j l = .F → C.Cn j l = if C.Rp j u = .S then 8 else 7 := by
    intro j l hj E hk hr
    obtain ⟨σ, r, ct⟩ := dpa_cost C D hfs hff hb hM hj (dpa_ends_symm C E)
    rw [ct, hk, hr]
    rw [hB] at r
    rcases ade_B3_roles r with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> rfl
  have cl1 := cl hj1 E1 kl1 rl1
  have cl2 := cl hj2 E2 kl2 rl2
  -- residuals
  have res := fun {a : Nat} (ha : a < M + 5) => ade_budget_eq hb (C.vx_lt (P := dtilde M) (a := a)
    (by rw [dt_m]; exact ha))
  have ru' := res (lt heq Eq).1
  have rq' := res (lt heq Eq).2
  have rz' := res (lt hez Ez).2
  have rl1' := res (lt hj1 E1).2
  have rl2' := res (lt hj2 E2).2
  change load s (C.vx u) + _ = budget (C.K u) at ru'
  change load s (C.vx q) + _ = budget (C.K q) at rq'
  change load s (C.vx z) + _ = budget (C.K z) at rz'
  change load s (C.vx l1) + _ = budget (C.K l1) at rl1'
  change load s (C.vx l2) + _ = budget (C.K l2) at rl2'
  rw [hB] at ru'; rw [kq] at rq'; rw [kz] at rz'; rw [kl1] at rl1'; rw [kl2] at rl2'
  simp only [budget] at ru' rq' rz' rl1' rl2'
  refine ⟨kl1, kl2, kq, kz, rl1, rl2, rq1, rq2, rzz, ru hj1 E1, ru hj2 E2, by omega, by omega,
    by omega, ?_, ?_⟩
  · by_cases h : C.Rp j1 u = .S
    · rw [if_pos h] at cl1 ⊢; omega
    · rw [if_neg h] at cl1 ⊢; omega
  · by_cases h : C.Rp j2 u = .S
    · rw [if_pos h] at cl2 ⊢; omega
    · rw [if_neg h] at cl2 ⊢; omega

end DpaStruct

end N2.HU
