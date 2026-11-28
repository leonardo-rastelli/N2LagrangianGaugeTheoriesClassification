import N2Classification.Higgsless.Cover.Models
import N2Classification.Higgsless.Upper.ChecksDefs

/-!
# Kernel checks of the exotic local irrep models (`ex_`, branch `ub-exotic`)

**Fock spinors** (`fockM`, `Upper/Irrep.lean`): `32_s`, `32_c` of `SO(12)`, `32` of `SO(11)`.
* (a) `ex_cliff12`, `ex_cliff11`: the monomial operators `exGam n i` (`i < N`) on `Λ(ℂⁿ)` satisfy
  the Clifford relations `γᵢγⱼ + γⱼγᵢ = 2δᵢⱼ` (on every basis state).  As for the `B 4` spinor
  (`Upper/Checks.lean`), this implies that `T_ij ↦ γᵢγⱼ` is a representation of `so(N)` with the
  structure constants of the spanning set `T_ij = 2(e_ij − e_ji)`.
* (b) `ex_basis*`: the 32 basis masks of a model are distinct, of the stated parity (for `N = 12`:
  the even resp. odd masks, which `γᵢγⱼ` preserves), so the model is `γᵢγⱼ` restricted to the
  chiral subspace (`N = 12`) or to all of `Λ(ℂ⁵)` (`N = 11`), in a basis of signed masks.
* (c) `ex_wt*`: the Cartan elements `T_(2k,2k+1)` are diagonal with eigenvalues `i·(±1)`
  (weights `½(±1, …, ±1)`), with an even (`32_s = [0,0,0,0,0,1]`) resp. odd (`32_c`) number of
  minus signs, all 32 weights distinct: the character of the stated irrep.
* (d) `ex_form*`: every spanning element preserves `Jm`; `RoleModel` (`rm_D6_s`, `rm_D6_c`,
  `rm_B5_s`): the form is `Jm`, antisymmetric, preserved.
-/

set_option Elab.async false

namespace N2.HU
open N2.HW Semisimple

/-! ## (a) Clifford relations -/

/-- `γᵢγⱼ + γⱼγᵢ = 2δᵢⱼ` on every basis state of `Λ(ℂⁿ)`. -/
def exCliffB (n N : Nat) : Bool :=
  (List.range N).all fun i => (List.range N).all fun j => (List.range (2 ^ n)).all fun S =>
    let a := exGam n j S
    let b := exGam n i a.1
    let c := exGam n i S
    let d := exGam n j c.1
    if i = j then b.1 == S && a.2 * b.2 == 1
    else b.1 == d.1 && a.2 * b.2 + c.2 * d.2 == 0

theorem ex_cliff12 : exCliffB 6 12 = true := by decide +kernel
theorem ex_cliff11 : exCliffB 5 11 = true := by decide +kernel

/-! ## (b) Bases -/

/-- The masks of the model are distinct and have parity `par` (any parity if `par = none`). -/
def exBasisB (n : Nat) (base : List Nat) (par : Option Nat) : Bool :=
  let ms := (List.range (2 * base.length)).map (fockMask n base)
  ms.Nodup && ms.all (fun S => S < 2 ^ n && match par with
    | some p => exPopBelow S n % 2 == p
    | none => true) && 2 * base.length == (if par.isSome then 2 ^ (n - 1) else 2 ^ n)

theorem ex_basisS12 : exBasisB 6 fockS12Base (some 0) = true := by decide +kernel
theorem ex_basisC12 : exBasisB 6 fockC12Base (some 1) = true := by decide +kernel
theorem ex_basisB11 : exBasisB 5 fockB11Base none = true := by decide +kernel

/-! ## (c) Weights -/

/-- `T_(2k,2k+1)` is diagonal with entries `i·(±1)`; the number of `−` has parity `par`; the
sign vectors are distinct. -/
def exWtB (N n : Nat) (base : List Nat) (cp : List Int) (par : Option Nat) : Bool :=
  let d := 2 * base.length
  let sg := fun r => (List.range n).map fun k => fockGen N n base cp (N * (2 * k) + (2 * k + 1)) r r
  (List.range d).all (fun r => (List.range n).all fun k => (List.range d).all fun s =>
    let v := fockGen N n base cp (N * (2 * k) + (2 * k + 1)) r s
    if r = s then v == GI.I || v == -GI.I else v == 0) &&
  (List.range d).all (fun r => match par with
    | some p => ((sg r).filter (· == -GI.I)).length % 2 == p
    | none => true) &&
  ((List.range d).map sg).Nodup

theorem ex_wtS12 : exWtB 12 6 fockS12Base fockS12Cp (some 0) = true := by decide +kernel
theorem ex_wtC12 : exWtB 12 6 fockC12Base fockC12Cp (some 1) = true := by decide +kernel
theorem ex_wtB11 : exWtB 11 5 fockB11Base fockB11Cp none = true := by decide +kernel

/-! ## (d) The form -/

/-- `Jm`-preservation, entrywise (`cov_pres_J`), for `A` in `[A0, A0 + k)`. -/
def exFormB (M : IrrepModel) (A0 k : Nat) : Bool :=
  (List.range k).all fun a => (List.range M.d).all fun r => (List.range M.d).all fun s =>
    - cov_σ s * M.gen (A0 + a) (cov_p s) r + cov_σ r * M.gen (A0 + a) (cov_p r) s == 0

theorem exFormB_ok {M : IrrepModel} {A0 k : Nat} (h : exFormB M A0 k = true) :
    ∀ a < k, ∀ r < M.d, ∀ s < M.d,
      - cov_σ s * M.gen (A0 + a) (cov_p s) r + cov_σ r * M.gen (A0 + a) (cov_p r) s = 0 := by
  intro a ha r hr s hs
  simp only [exFormB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h a ha r hr s hs

/-- Combining chunks of `4` generators. -/
theorem ex_form_chunks {M : IrrepModel} {n : Nat} (h : ∀ c < n, exFormB M (4 * c) 4 = true) :
    ∀ A < 4 * n, ∀ r < M.d, ∀ s < M.d,
      - cov_σ s * M.gen A (cov_p s) r + cov_σ r * M.gen A (cov_p r) s = 0 := by
  intro A hA
  have := exFormB_ok (h (A / 4) (by omega)) (A % 4) (Nat.mod_lt _ (by omega))
  rwa [show 4 * (A / 4) + A % 4 = A by omega] at this

theorem ex_formS12_0 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 0 4 = true := by decide +kernel
theorem ex_formS12_1 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 4 4 = true := by decide +kernel
theorem ex_formS12_2 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 8 4 = true := by decide +kernel
theorem ex_formS12_3 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 12 4 = true := by decide +kernel
theorem ex_formS12_4 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 16 4 = true := by decide +kernel
theorem ex_formS12_5 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 20 4 = true := by decide +kernel
theorem ex_formS12_6 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 24 4 = true := by decide +kernel
theorem ex_formS12_7 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 28 4 = true := by decide +kernel
theorem ex_formS12_8 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 32 4 = true := by decide +kernel
theorem ex_formS12_9 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 36 4 = true := by decide +kernel
theorem ex_formS12_10 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 40 4 = true := by decide +kernel
theorem ex_formS12_11 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 44 4 = true := by decide +kernel
theorem ex_formS12_12 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 48 4 = true := by decide +kernel
theorem ex_formS12_13 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 52 4 = true := by decide +kernel
theorem ex_formS12_14 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 56 4 = true := by decide +kernel
theorem ex_formS12_15 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 60 4 = true := by decide +kernel
theorem ex_formS12_16 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 64 4 = true := by decide +kernel
theorem ex_formS12_17 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 68 4 = true := by decide +kernel
theorem ex_formS12_18 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 72 4 = true := by decide +kernel
theorem ex_formS12_19 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 76 4 = true := by decide +kernel
theorem ex_formS12_20 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 80 4 = true := by decide +kernel
theorem ex_formS12_21 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 84 4 = true := by decide +kernel
theorem ex_formS12_22 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 88 4 = true := by decide +kernel
theorem ex_formS12_23 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 92 4 = true := by decide +kernel
theorem ex_formS12_24 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 96 4 = true := by decide +kernel
theorem ex_formS12_25 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 100 4 = true := by decide +kernel
theorem ex_formS12_26 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 104 4 = true := by decide +kernel
theorem ex_formS12_27 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 108 4 = true := by decide +kernel
theorem ex_formS12_28 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 112 4 = true := by decide +kernel
theorem ex_formS12_29 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 116 4 = true := by decide +kernel
theorem ex_formS12_30 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 120 4 = true := by decide +kernel
theorem ex_formS12_31 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 124 4 = true := by decide +kernel
theorem ex_formS12_32 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 128 4 = true := by decide +kernel
theorem ex_formS12_33 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 132 4 = true := by decide +kernel
theorem ex_formS12_34 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 136 4 = true := by decide +kernel
theorem ex_formS12_35 : exFormB (fockM 12 6 fockS12Base fockS12Cp) 140 4 = true := by decide +kernel

theorem ex_formS12 : ∀ c < 36, exFormB (fockM 12 6 fockS12Base fockS12Cp) (4 * c) 4 = true := by
  intro c hc
  match c, hc with
  | 0, _ => exact ex_formS12_0
  | 1, _ => exact ex_formS12_1
  | 2, _ => exact ex_formS12_2
  | 3, _ => exact ex_formS12_3
  | 4, _ => exact ex_formS12_4
  | 5, _ => exact ex_formS12_5
  | 6, _ => exact ex_formS12_6
  | 7, _ => exact ex_formS12_7
  | 8, _ => exact ex_formS12_8
  | 9, _ => exact ex_formS12_9
  | 10, _ => exact ex_formS12_10
  | 11, _ => exact ex_formS12_11
  | 12, _ => exact ex_formS12_12
  | 13, _ => exact ex_formS12_13
  | 14, _ => exact ex_formS12_14
  | 15, _ => exact ex_formS12_15
  | 16, _ => exact ex_formS12_16
  | 17, _ => exact ex_formS12_17
  | 18, _ => exact ex_formS12_18
  | 19, _ => exact ex_formS12_19
  | 20, _ => exact ex_formS12_20
  | 21, _ => exact ex_formS12_21
  | 22, _ => exact ex_formS12_22
  | 23, _ => exact ex_formS12_23
  | 24, _ => exact ex_formS12_24
  | 25, _ => exact ex_formS12_25
  | 26, _ => exact ex_formS12_26
  | 27, _ => exact ex_formS12_27
  | 28, _ => exact ex_formS12_28
  | 29, _ => exact ex_formS12_29
  | 30, _ => exact ex_formS12_30
  | 31, _ => exact ex_formS12_31
  | 32, _ => exact ex_formS12_32
  | 33, _ => exact ex_formS12_33
  | 34, _ => exact ex_formS12_34
  | 35, _ => exact ex_formS12_35
  | _ + 36, h => exact absurd h (by omega)

theorem rm_D6_s : RoleModel (.D 6) [0, 0, 0, 0, 0, 1] false 32 :=
  cov_rm (M := fockM 12 6 fockS12Base fockS12Cp) rfl
    ⟨rfl, rfl, fun _ => rfl, fun A hA => cov_pres_J (by decide)
      (ex_form_chunks (n := 36) ex_formS12 A (by simp [ng] at hA; omega))⟩ rfl

theorem ex_formC12_0 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 0 4 = true := by decide +kernel
theorem ex_formC12_1 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 4 4 = true := by decide +kernel
theorem ex_formC12_2 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 8 4 = true := by decide +kernel
theorem ex_formC12_3 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 12 4 = true := by decide +kernel
theorem ex_formC12_4 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 16 4 = true := by decide +kernel
theorem ex_formC12_5 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 20 4 = true := by decide +kernel
theorem ex_formC12_6 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 24 4 = true := by decide +kernel
theorem ex_formC12_7 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 28 4 = true := by decide +kernel
theorem ex_formC12_8 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 32 4 = true := by decide +kernel
theorem ex_formC12_9 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 36 4 = true := by decide +kernel
theorem ex_formC12_10 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 40 4 = true := by decide +kernel
theorem ex_formC12_11 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 44 4 = true := by decide +kernel
theorem ex_formC12_12 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 48 4 = true := by decide +kernel
theorem ex_formC12_13 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 52 4 = true := by decide +kernel
theorem ex_formC12_14 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 56 4 = true := by decide +kernel
theorem ex_formC12_15 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 60 4 = true := by decide +kernel
theorem ex_formC12_16 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 64 4 = true := by decide +kernel
theorem ex_formC12_17 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 68 4 = true := by decide +kernel
theorem ex_formC12_18 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 72 4 = true := by decide +kernel
theorem ex_formC12_19 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 76 4 = true := by decide +kernel
theorem ex_formC12_20 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 80 4 = true := by decide +kernel
theorem ex_formC12_21 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 84 4 = true := by decide +kernel
theorem ex_formC12_22 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 88 4 = true := by decide +kernel
theorem ex_formC12_23 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 92 4 = true := by decide +kernel
theorem ex_formC12_24 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 96 4 = true := by decide +kernel
theorem ex_formC12_25 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 100 4 = true := by decide +kernel
theorem ex_formC12_26 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 104 4 = true := by decide +kernel
theorem ex_formC12_27 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 108 4 = true := by decide +kernel
theorem ex_formC12_28 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 112 4 = true := by decide +kernel
theorem ex_formC12_29 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 116 4 = true := by decide +kernel
theorem ex_formC12_30 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 120 4 = true := by decide +kernel
theorem ex_formC12_31 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 124 4 = true := by decide +kernel
theorem ex_formC12_32 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 128 4 = true := by decide +kernel
theorem ex_formC12_33 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 132 4 = true := by decide +kernel
theorem ex_formC12_34 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 136 4 = true := by decide +kernel
theorem ex_formC12_35 : exFormB (fockM 12 6 fockC12Base fockC12Cp) 140 4 = true := by decide +kernel

theorem ex_formC12 : ∀ c < 36, exFormB (fockM 12 6 fockC12Base fockC12Cp) (4 * c) 4 = true := by
  intro c hc
  match c, hc with
  | 0, _ => exact ex_formC12_0
  | 1, _ => exact ex_formC12_1
  | 2, _ => exact ex_formC12_2
  | 3, _ => exact ex_formC12_3
  | 4, _ => exact ex_formC12_4
  | 5, _ => exact ex_formC12_5
  | 6, _ => exact ex_formC12_6
  | 7, _ => exact ex_formC12_7
  | 8, _ => exact ex_formC12_8
  | 9, _ => exact ex_formC12_9
  | 10, _ => exact ex_formC12_10
  | 11, _ => exact ex_formC12_11
  | 12, _ => exact ex_formC12_12
  | 13, _ => exact ex_formC12_13
  | 14, _ => exact ex_formC12_14
  | 15, _ => exact ex_formC12_15
  | 16, _ => exact ex_formC12_16
  | 17, _ => exact ex_formC12_17
  | 18, _ => exact ex_formC12_18
  | 19, _ => exact ex_formC12_19
  | 20, _ => exact ex_formC12_20
  | 21, _ => exact ex_formC12_21
  | 22, _ => exact ex_formC12_22
  | 23, _ => exact ex_formC12_23
  | 24, _ => exact ex_formC12_24
  | 25, _ => exact ex_formC12_25
  | 26, _ => exact ex_formC12_26
  | 27, _ => exact ex_formC12_27
  | 28, _ => exact ex_formC12_28
  | 29, _ => exact ex_formC12_29
  | 30, _ => exact ex_formC12_30
  | 31, _ => exact ex_formC12_31
  | 32, _ => exact ex_formC12_32
  | 33, _ => exact ex_formC12_33
  | 34, _ => exact ex_formC12_34
  | 35, _ => exact ex_formC12_35
  | _ + 36, h => exact absurd h (by omega)

theorem rm_D6_c : RoleModel (.D 6) [0, 0, 0, 0, 1, 0] false 32 :=
  cov_rm (M := fockM 12 6 fockC12Base fockC12Cp) rfl
    ⟨rfl, rfl, fun _ => rfl, fun A hA => cov_pres_J (by decide)
      (ex_form_chunks (n := 36) ex_formC12 A (by simp [ng] at hA; omega))⟩ rfl

theorem ex_formB11_0 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 0 4 = true := by decide +kernel
theorem ex_formB11_1 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 4 4 = true := by decide +kernel
theorem ex_formB11_2 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 8 4 = true := by decide +kernel
theorem ex_formB11_3 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 12 4 = true := by decide +kernel
theorem ex_formB11_4 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 16 4 = true := by decide +kernel
theorem ex_formB11_5 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 20 4 = true := by decide +kernel
theorem ex_formB11_6 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 24 4 = true := by decide +kernel
theorem ex_formB11_7 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 28 4 = true := by decide +kernel
theorem ex_formB11_8 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 32 4 = true := by decide +kernel
theorem ex_formB11_9 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 36 4 = true := by decide +kernel
theorem ex_formB11_10 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 40 4 = true := by decide +kernel
theorem ex_formB11_11 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 44 4 = true := by decide +kernel
theorem ex_formB11_12 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 48 4 = true := by decide +kernel
theorem ex_formB11_13 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 52 4 = true := by decide +kernel
theorem ex_formB11_14 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 56 4 = true := by decide +kernel
theorem ex_formB11_15 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 60 4 = true := by decide +kernel
theorem ex_formB11_16 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 64 4 = true := by decide +kernel
theorem ex_formB11_17 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 68 4 = true := by decide +kernel
theorem ex_formB11_18 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 72 4 = true := by decide +kernel
theorem ex_formB11_19 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 76 4 = true := by decide +kernel
theorem ex_formB11_20 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 80 4 = true := by decide +kernel
theorem ex_formB11_21 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 84 4 = true := by decide +kernel
theorem ex_formB11_22 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 88 4 = true := by decide +kernel
theorem ex_formB11_23 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 92 4 = true := by decide +kernel
theorem ex_formB11_24 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 96 4 = true := by decide +kernel
theorem ex_formB11_25 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 100 4 = true := by decide +kernel
theorem ex_formB11_26 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 104 4 = true := by decide +kernel
theorem ex_formB11_27 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 108 4 = true := by decide +kernel
theorem ex_formB11_28 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 112 4 = true := by decide +kernel
theorem ex_formB11_29 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 116 4 = true := by decide +kernel
theorem ex_formB11_30 : exFormB (fockM 11 5 fockB11Base fockB11Cp) 120 4 = true := by decide +kernel

theorem ex_formB11 : ∀ c < 31, exFormB (fockM 11 5 fockB11Base fockB11Cp) (4 * c) 4 = true := by
  intro c hc
  match c, hc with
  | 0, _ => exact ex_formB11_0
  | 1, _ => exact ex_formB11_1
  | 2, _ => exact ex_formB11_2
  | 3, _ => exact ex_formB11_3
  | 4, _ => exact ex_formB11_4
  | 5, _ => exact ex_formB11_5
  | 6, _ => exact ex_formB11_6
  | 7, _ => exact ex_formB11_7
  | 8, _ => exact ex_formB11_8
  | 9, _ => exact ex_formB11_9
  | 10, _ => exact ex_formB11_10
  | 11, _ => exact ex_formB11_11
  | 12, _ => exact ex_formB11_12
  | 13, _ => exact ex_formB11_13
  | 14, _ => exact ex_formB11_14
  | 15, _ => exact ex_formB11_15
  | 16, _ => exact ex_formB11_16
  | 17, _ => exact ex_formB11_17
  | 18, _ => exact ex_formB11_18
  | 19, _ => exact ex_formB11_19
  | 20, _ => exact ex_formB11_20
  | 21, _ => exact ex_formB11_21
  | 22, _ => exact ex_formB11_22
  | 23, _ => exact ex_formB11_23
  | 24, _ => exact ex_formB11_24
  | 25, _ => exact ex_formB11_25
  | 26, _ => exact ex_formB11_26
  | 27, _ => exact ex_formB11_27
  | 28, _ => exact ex_formB11_28
  | 29, _ => exact ex_formB11_29
  | 30, _ => exact ex_formB11_30
  | _ + 31, h => exact absurd h (by omega)

theorem rm_B5_s : RoleModel (.B 5) [0, 0, 0, 0, 1] false 32 :=
  cov_rm (M := fockM 11 5 fockB11Base fockB11Cp) rfl
    ⟨rfl, rfl, fun _ => rfl, fun A hA => cov_pres_J (by decide)
      (ex_form_chunks (n := 31) ex_formB11 A (by simp [ng] at hA; omega))⟩ rfl

end N2.HU
