import N2Classification.Semisimple.FinalStrong
import N2Classification.Semisimple.FinalRare
import N2Classification.Semisimple.CleanTable
import N2Classification.Quiver.CleanMain

/-!
# Q7: the full 2-gon component of a large factor is finite or affine ADE

**Clean labels** (`Yc`, budget `2 Yc + cmc`) for every factor of a conformal content:
`SU(N)`: `N` (`SU(2)`: `2`, or `1` if it carries the `SO(3)` vector `½(3,2)`);
`USp(2n)`: `2n`; `SO(N)`: `N − 2`; `G₂`: `4`; `USp(4) = SO(5)`: `4` if it uses its `4` and not
its `5` towards a `USp(2m)`, `m ≥ 2`, else `3`; `cmc = 4` at `USp`-type nodes, `6` at a `USp(4)`
using both, else `0`. With these, every node of the full 2-gon graph `edgeW` satisfies the clean
balance of `Quiver/Clean.lean` (`clean_bal`, via the per-edge table `table_red`), so
`Quiver.Clean.component_clean` applies to the component of any factor of rank `> 100`.
-/

namespace N2
namespace Semisimple

open Quiver (fsum)

/-! ## Roles by factor -/

theorem role_of_suF {f : Factor} {w : List Nat} {N : Nat} (h : Role.suF N ∈ roles f w) :
    ∃ n, f = .A n ∧ N = n + 1 ∧ (w = ω n 0 ∨ w = ω n (n - 1)) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all
  | B n => simp only [roles, List.mem_append] at h
           rcases h with ((h | h) | h) | h <;> split at h <;> simp_all
  | C n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | D n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | G2 => simp only [roles] at h; split at h <;> simp_all
  | _ => simp [roles] at h

theorem role_of_uspF {f : Factor} {w : List Nat} {m : Nat} (h : Role.uspF m ∈ roles f w) :
    (f = .C m ∧ w = ω m 0) ∨ (f = .A 1 ∧ m = 1 ∧ w = [1]) ∨ (f = .B 2 ∧ m = 2 ∧ w = [0, 1]) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all
  | B n => simp only [roles, List.mem_append] at h
           rcases h with ((h | h) | h) | h <;> split at h <;> simp_all
  | C n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | D n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | G2 => simp only [roles] at h; split at h <;> simp_all
  | _ => simp [roles] at h

theorem role_of_soV {f : Factor} {w : List Nat} {N : Nat} (h : Role.soV N ∈ roles f w) :
    (∃ n, f = .B n ∧ N = 2 * n + 1 ∧ w = ω n 0) ∨
    (∃ n, f = .D n ∧ N = 2 * n ∧ (w = ω n 0 ∨ (n = 4 ∧ (w = [0, 0, 1, 0] ∨ w = [0, 0, 0, 1])))) ∨
    (f = .A 1 ∧ N = 3 ∧ w = [2]) ∨ (f = .A 3 ∧ N = 6 ∧ w = [0, 1, 0]) ∨
    (f = .C 2 ∧ N = 5 ∧ w = [0, 1]) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all
  | B n => simp only [roles, List.mem_append] at h
           rcases h with ((h | h) | h) | h <;> split at h <;> simp_all
  | C n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | D n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | G2 => simp only [roles] at h; split at h <;> simp_all
  | _ => simp [roles] at h

theorem role_of_other {f : Factor} {w : List Nat} {r : Role} (h : r ∈ roles f w) :
    (r = .so7S → f = .B 3) ∧ (r = .so9S → f = .B 4) ∧ (r = .g2F → f = .G2) ∧
      (r = .su3Adj → f = .A 2) := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all
  | B n => simp only [roles, List.mem_append] at h
           rcases h with ((h | h) | h) | h <;> split at h <;> simp_all
  | C n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | D n => simp only [roles, List.mem_append] at h
           rcases h with h | h <;> split at h <;> simp_all
  | G2 => simp only [roles] at h; split at h <;> simp_all
  | _ => simp [roles] at h

/-! ## Clean labels -/

/-- `USp(4) = SO(5)` (both labellings). -/
def isU4 (f : Factor) : Prop := f = .B 2 ∨ f = .C 2

instance (f : Factor) : Decidable (isU4 f) := by unfold isU4; infer_instance

/-- The weight of the `5` (vector) and of the `4` (fundamental) of `USp(4) = SO(5)`. -/
def vecW (f : Factor) : List Nat := if f = .B 2 then [1, 0] else [0, 1]
def fundW (f : Factor) : List Nat := if f = .B 2 then [0, 1] else [1, 0]

section labels
variable (fs : List Factor) (c : List SHyper)

open Classical in
/-- `SU(2)` carrying the `SO(3)` vector (its adjoint) in a 2-gon. -/
def O3 (i : Nat) : Prop :=
  fs.getD i .G2 = .A 1 ∧ ∃ h ∈ c, ∃ j, Gon2 (gaugeOf fs) h i j ∧ wAt h i = [2]

/-- `USp(4)` using its `4` in a 2-gon. -/
def HF (i : Nat) : Prop :=
  isU4 (fs.getD i .G2) ∧ ∃ h ∈ c, ∃ j, Gon2 (gaugeOf fs) h i j ∧ wAt h i = fundW (fs.getD i .G2)

/-- `USp(4)` using its `5` towards a `USp(2m)`, `m ≥ 2`. -/
def HB (i : Nat) : Prop :=
  isU4 (fs.getD i .G2) ∧ ∃ h ∈ c, ∃ j, Gon2 (gaugeOf fs) h i j ∧
    wAt h i = vecW (fs.getD i .G2) ∧ ∃ m, 2 ≤ m ∧ Role.uspF m ∈ roles (fs.getD j .G2) (wAt h j)

open Classical in
/-- The clean label. -/
noncomputable def Yc (i : Nat) : Nat :=
  if fs.getD i .G2 = .A 1 then (if O3 fs c i then 1 else 2)
  else if isU4 (fs.getD i .G2) then (if HF fs c i ∧ ¬ HB fs c i then 4 else 3)
  else if fs.getD i .G2 = .G2 then 4
  else max 1 (fs.getD i .G2).ylab

open Classical in
/-- The clean allowance of the budget. -/
noncomputable def cmc (i : Nat) : Nat :=
  if fs.getD i .G2 = .A 1 then (if O3 fs c i then 0 else 4)
  else if isU4 (fs.getD i .G2) then (if HF fs c i then (if HB fs c i then 6 else 4) else 0)
  else (fs.getD i .G2).cmF

open Classical in
/-- The bonus of the hyper `h` at `i` in the clean balance. -/
noncomputable def βc (i : Nat) (h : SHyper) : Nat :=
  if cmc fs c i = 0 then 0
  else if cmc fs c i = 6 ∧ wAt h i = vecW (fs.getD i .G2) ∧ ∃ j m, Gon2 (gaugeOf fs) h i j ∧
      2 ≤ m ∧ Role.uspF m ∈ roles (fs.getD j .G2) (wAt h j) then 4
  else if fs.getD i .G2 = .A 1 ∧ ∃ j, Gon2 (gaugeOf fs) h i j ∧ isU4 (fs.getD j .G2) ∧
      wAt h j = vecW (fs.getD j .G2) ∧ Yc fs c j = 4 then 1
  else 2

open Classical in
/-- The term of `h` in the clean balance at `i`. -/
noncomputable def Eh (i : Nat) (h : SHyper) : Nat :=
  fsum fs.length (fun j => (if Gon2 (gaugeOf fs) h i j then ew (gaugeOf fs) h else 0) *
    (Yc fs c j + βc fs c i h))

open Classical in
/-- Weighted degree of `h` at `i`. -/
noncomputable def dw (i : Nat) (h : SHyper) : Nat :=
  fsum fs.length (fun j => if Gon2 (gaugeOf fs) h i j then ew (gaugeOf fs) h else 0)

open Classical in
/-- Load of `h` at `i` in labels. -/
noncomputable def ay (i : Nat) (h : SHyper) : Nat :=
  fsum fs.length (fun j => (if Gon2 (gaugeOf fs) h i j then ew (gaugeOf fs) h else 0) * Yc fs c j)

end labels

section sums
variable (fs : List Factor) (c : List SHyper)
open Classical

theorem Eh_split (i : Nat) (h : SHyper) : Eh fs c i h = ay fs c i h + dw fs i h * βc fs c i h := by
  unfold Eh ay dw
  rw [Nat.mul_comm (fsum _ _), ← Quiver.fsum_mul_left, ← Quiver.fsum_add]
  apply Quiver.fsum_congr; intro j _; rw [Nat.mul_add, Nat.mul_comm (βc fs c i h)]

theorem edgeW_eq (i j : Nat) : edgeW fs c i j = lsum (c.map fun h =>
    if Gon2 (gaugeOf fs) h i j then ew (gaugeOf fs) h else 0) := by
  unfold edgeW ew; rfl

theorem AY_eq (i : Nat) : fsum fs.length (fun j => edgeW fs c i j * Yc fs c j) =
    lsum (c.map (ay fs c i)) := by
  unfold ay
  rw [← Quiver.fsum_lsum]
  apply Quiver.fsum_congr; intro j _
  rw [edgeW_eq, Quiver.lsum_map_mul_right]

theorem deg_eq (i : Nat) : Quiver.SOUSp.deg fs.length (edgeW fs c) i = lsum (c.map (dw fs i)) := by
  unfold dw Quiver.SOUSp.deg
  rw [← Quiver.fsum_lsum]
  apply Quiver.fsum_congr; intro j _
  rw [edgeW_eq]

/-- Pointwise shape of `dw`, `ay`. -/
theorem dw_ay (i : Nat) (h : SHyper) (hi : i < fs.length) :
    (dw fs i h = 0 ∧ ay fs c i h = 0 ∧ ∀ j, ¬ Gon2 (gaugeOf fs) h i j) ∨
    ∃ j, j < fs.length ∧ Gon2 (gaugeOf fs) h i j ∧ dw fs i h = ew (gaugeOf fs) h ∧
      ay fs c i h = ew (gaugeOf fs) h * Yc fs c j := by
  have hl := len_gaugeOf fs
  by_cases hex : ∃ j, Gon2 (gaugeOf fs) h i j
  · obtain ⟨j, g⟩ := hex
    have hj : j < fs.length := hl ▸ g.2.2.1
    right
    refine ⟨j, hj, g, ?_, ?_⟩
    · unfold dw; rw [fsum_eq_ssum, ssum_single hj]
      · rw [if_pos g]
      · intro b _ hbj; rw [if_neg (fun e' => hbj (Gon2.unique g e'))]
    · unfold ay; rw [fsum_eq_ssum, ssum_single hj]
      · rw [if_pos g]
      · intro b _ hbj; rw [if_neg (fun e' => hbj (Gon2.unique g e'))]; simp
  · left
    have hn : ∀ j, ¬ Gon2 (gaugeOf fs) h i j := fun j g => hex ⟨j, g⟩
    refine ⟨?_, ?_, hn⟩
    · unfold dw; exact Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by rw [if_neg (hn j)])
    · unfold ay; exact Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by rw [if_neg (hn j)]; simp)

end sums

theorem Yc_pos (fs : List Factor) (c : List SHyper) (i : Nat) : 1 ≤ Yc fs c i := by
  unfold Yc; split
  · split <;> omega
  · split
    · split <;> omega
    · split <;> omega

section unfoldL
open Classical
variable (fs : List Factor) (c : List SHyper) (i : Nat)

theorem Yc_A1 (hf : fs.getD i .G2 = .A 1) :
    Yc fs c i = (if O3 fs c i then 1 else 2) ∧ cmc fs c i = (if O3 fs c i then 0 else 4) := by
  unfold Yc cmc; rw [if_pos hf, if_pos hf]; exact ⟨rfl, rfl⟩

theorem Yc_U4 (hf : isU4 (fs.getD i .G2)) :
    Yc fs c i = (if HF fs c i ∧ ¬ HB fs c i then 4 else 3) ∧
      cmc fs c i = (if HF fs c i then (if HB fs c i then 6 else 4) else 0) := by
  have h1 : fs.getD i .G2 ≠ .A 1 := by intro e; rw [e] at hf; simp [isU4] at hf
  unfold Yc cmc; rw [if_neg h1, if_neg h1, if_pos hf, if_pos hf]; exact ⟨rfl, rfl⟩

theorem Yc_G2 (hf : fs.getD i .G2 = .G2) : Yc fs c i = 4 ∧ cmc fs c i = 0 := by
  have h1 : fs.getD i .G2 ≠ .A 1 := by rw [hf]; simp
  have h2 : ¬ isU4 (fs.getD i .G2) := by rw [hf]; simp [isU4]
  unfold Yc cmc; rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_pos hf, hf]
  exact ⟨rfl, rfl⟩

theorem Yc_gen (h1 : fs.getD i .G2 ≠ .A 1) (h2 : ¬ isU4 (fs.getD i .G2))
    (h3 : fs.getD i .G2 ≠ .G2) :
    Yc fs c i = max 1 (fs.getD i .G2).ylab ∧ cmc fs c i = (fs.getD i .G2).cmF := by
  unfold Yc cmc; rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, if_neg h3]; exact ⟨rfl, rfl⟩

end unfoldL

/-! ## List sums -/

theorem lsum_two {l : List SHyper} {x y : SHyper} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) (f : SHyper → Nat) : f x + f y ≤ lsum (l.map f) := by
  have e1 := lsum_erase hx f
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
  have e2 := lsum_erase hy' f
  omega

theorem lsum_ite_split {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (f : α → Nat) :
    lsum (l.map f) = lsum (l.map fun x => if P x then f x else 0) +
      lsum (l.map fun x => if P x then 0 else f x) := by
  rw [← Quiver.lsum_map_add]; congr 1; apply List.map_congr_left; intro x _
  split <;> omega

theorem lsum_le_pt {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    lsum (l.map f) ≤ lsum (l.map g) := lsum_map_le l h

theorem lsum_zero_pt {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = 0 → g x = 0)
    (h0 : lsum (l.map f) = 0) : lsum (l.map g) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, lsum] at h0 ⊢
    have := h x List.mem_cons_self (by omega)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega)
    omega

theorem lsum_ge_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) (f : α → Nat) :
    f x ≤ lsum (l.map f) := lsum_le_of_mem' (List.mem_map_of_mem hx)

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- The roles of a 2-gon. -/
theorem gon2_roles {h : SHyper} (hh : h ∈ c) {i j : Nat} (g : Gon2 (gaugeOf fs) h i j) :
    ∃ ra ∈ roles (fs.getD i .G2) (wAt h i), ∃ rb ∈ roles (fs.getD j .G2) (wAt h j),
      (btHalf ra rb || btHalf rb ra || (!h.half && (btFull ra rb || btFull rb ra))) = true := by
  have hp := gon2_pair hfs hv hc hh g
  simp only [btPairOK, List.any_eq_true] at hp
  obtain ⟨ra, hra, rb, hrb, hcond⟩ := hp
  exact ⟨ra, hra, rb, hrb, hcond⟩

/-- **Saturation of an `SO(3)` node.** -/
theorem sat_O3 {i : Nat} (hi : i < fs.length) (hO : O3 fs c i) :
    ∃ h₀ ∈ c, ∃ j₀, Gon2 (gaugeOf fs) h₀ i j₀ ∧ wAt h₀ i = [2] ∧ h₀.half = true ∧
      ∀ h ∈ c.erase h₀, TrivAt (gaugeOf fs) h i := by
  obtain ⟨hA, h₀, hh₀, j₀, g, hw⟩ := hO
  obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh₀ g
  rw [hA, hw] at hra
  have hra' : ra = .soV 3 := by simpa [roles, ω, single] using hra
  subst hra'
  have hl := len_gaugeOf fs
  have hrb' : rb = .uspF 1 := by
    cases rb with
    | uspF m =>
      have hm1 : 1 ≤ m := by
        have hj := hl ▸ g.2.2.1
        have hadm := hfs _ (getD_mem hj)
        rcases role_of_uspF hrb with ⟨he, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
        · rw [he] at hadm; simp [Factor.Adm] at hadm; omega
        · omega
        · omega
      cases h₀.half <;> simp [btHalf, btFull] at hcond <;> (congr 1; omega)
    | _ => cases h₀.half <;> simp [btHalf, btFull] at hcond <;> omega
  subst hrb'
  have hcr := contrib_role hfs hv hc hh₀ g (ra := .soV 3) (by rw [hA, hw]; simp [roles, ω, single])
    hrb
  have hle := contribAt_le_target hc hh₀ (hl ▸ hi)
  rw [targetAt, fac_gaugeOf fs hi] at hle
  have hT := target_pos (hfs _ (getD_mem hi))
  simp only [Role.κ, Role.dimR] at hcr
  cases e : h₀.half
  · simp only [mulH, e, Bool.false_eq_true, if_false] at hcr
    omega
  · simp only [mulH, e, if_true] at hcr
    have hsat : contribAt (gaugeOf fs) i h₀ = (fs.getD i .G2).data.target := by omega
    exact ⟨h₀, hh₀, j₀, g, hw, e, saturated hfs hv hc hh₀ hi hsat⟩

/-- A 2-gon at an `SU(2)` in its doublet: the node is not `O3`. -/
theorem not_O3 {h : SHyper} (hh : h ∈ c) {i j : Nat} (g : Gon2 (gaugeOf fs) h i j)
    (hw : wAt h i ≠ [2]) : ¬ O3 fs c i := by
  intro hO
  have hl := len_gaugeOf fs
  obtain ⟨h₀, hh₀, j₀, g₀, hw₀, -, htr⟩ := sat_O3 hfs hv hc (hl ▸ g.2.1) hO
  have hne : h ≠ h₀ := fun e => hw (e ▸ hw₀)
  exact g.2.2.2.1 (htr h (List.mem_erase_of_ne hne |>.mpr hh))

theorem fac_adm {i : Nat} (hi : i < fs.length) : (fs.getD i .G2).Adm := hfs _ (getD_mem hi)

set_option maxHeartbeats 1000000 in
/-- **Own data of a 2-gon end.** -/
theorem own_ok {h : SHyper} (hh : h ∈ c) {i j : Nat} (g : Gon2 (gaugeOf fs) h i j)
    {ra rb : Role} (hra : ra ∈ roles (fs.getD i .G2) (wAt h i))
    (hrb : rb ∈ roles (fs.getD j .G2) (wAt h j)) :
    OwnOK ra (Yc fs c i) (cmc fs c i) ∧ ra.ok ∧ (bigV ra rb → cmc fs c i = 4 → False) := by
  have hl := len_gaugeOf fs
  have hi : i < fs.length := hl ▸ g.2.1
  have hadm := fac_adm hfs hv hc hi
  -- the `USp(4)` vector end with a big partner is `HB`
  have hB : ∀ (hf : isU4 (fs.getD i .G2)), wAt h i = vecW (fs.getD i .G2) → bigV ra rb →
      HB fs c i := by
    intro hf hw hbig
    cases ra <;> cases rb <;> simp only [bigV] at hbig
    exact ⟨hf, h, hh, j, g, hw, _, hbig.2, hrb⟩
  cases ra with
  | suF N =>
    obtain ⟨n, hf, rfl, hw⟩ := role_of_suF hra
    refine ⟨?_, by simp only [Role.ok]; rw [hf] at hadm; simp [Factor.Adm] at hadm; omega,
      fun hb => by cases rb <;> simp [bigV] at hb⟩
    rw [hf] at hadm; simp only [Factor.Adm] at hadm
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
    · have hO := not_O3 hfs hv hc hh g (by rcases hw with hw | hw <;> rw [hw] <;> decide)
      obtain ⟨e1, e2⟩ := Yc_A1 fs c i hf
      rw [e1, e2, if_neg hO, if_neg hO]; simp [OwnOK]
    · obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp; omega) (by rw [hf]; simp [isU4])
        (by rw [hf]; simp)
      rw [e1, e2, hf]
      simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]; omega
  | uspF m =>
    rcases role_of_uspF hra with ⟨hf, hw⟩ | ⟨hf, rfl, hw⟩ | ⟨hf, rfl, hw⟩
    · rw [hf] at hadm; simp only [Factor.Adm] at hadm
      refine ⟨?_, by simp only [Role.ok]; omega, fun hb => by cases rb <;> simp [bigV] at hb⟩
      rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm
      · have hU : isU4 (fs.getD i .G2) := by rw [hf]; simp [isU4]
        have hF : HF fs c i := ⟨hU, h, hh, j, g, by rw [hw, hf]; decide⟩
        obtain ⟨e1, e2⟩ := Yc_U4 fs c i hU
        rw [e1, e2, if_pos hF]
        by_cases hb : HB fs c i
        · rw [if_neg (fun x => x.2 hb), if_pos hb]; simp [OwnOK]
        · rw [if_pos ⟨hF, hb⟩, if_neg hb]; simp [OwnOK]
      · obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4]; omega)
          (by rw [hf]; simp)
        rw [e1, e2, hf]
        simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]; omega
    · have hO := not_O3 hfs hv hc hh g (by rw [hw]; decide)
      obtain ⟨e1, e2⟩ := Yc_A1 fs c i hf
      refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
      rw [e1, e2, if_neg hO, if_neg hO]; simp [OwnOK]
    · have hU : isU4 (fs.getD i .G2) := by rw [hf]; simp [isU4]
      have hF : HF fs c i := ⟨hU, h, hh, j, g, by rw [hw, hf]; decide⟩
      refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
      obtain ⟨e1, e2⟩ := Yc_U4 fs c i hU
      rw [e1, e2, if_pos hF]
      by_cases hb : HB fs c i
      · rw [if_neg (fun x => x.2 hb), if_pos hb]; simp [OwnOK]
      · rw [if_pos ⟨hF, hb⟩, if_neg hb]; simp [OwnOK]
  | soV N =>
    rcases role_of_soV hra with ⟨n, hf, rfl, hw⟩ | ⟨n, hf, rfl, hw⟩ | ⟨hf, rfl, hw⟩ |
        ⟨hf, rfl, hw⟩ | ⟨hf, rfl, hw⟩
    · rw [hf] at hadm; simp only [Factor.Adm] at hadm
      rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn
      · have hU : isU4 (fs.getD i .G2) := by rw [hf]; simp [isU4]
        have hwv : wAt h i = vecW (fs.getD i .G2) := by rw [hw, hf]; decide
        obtain ⟨e1, e2⟩ := Yc_U4 fs c i hU
        refine ⟨?_, by simp [Role.ok], fun hb hc4 => ?_⟩
        · rw [e1, e2]
          by_cases hF : HF fs c i <;> by_cases hb : HB fs c i <;> simp [hF, hb, OwnOK]
        · have := hB hU hwv hb
          rw [e2] at hc4; by_cases hF : HF fs c i <;> simp [hF, this] at hc4
      · obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4]; omega)
          (by rw [hf]; simp)
        refine ⟨?_, by simp [Role.ok]; omega, fun hb => ?_⟩
        · rw [e1, e2, hf]
          simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]; omega
        · cases rb <;> simp [bigV] at hb; omega
    · rw [hf] at hadm; simp only [Factor.Adm] at hadm
      obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4])
        (by rw [hf]; simp)
      refine ⟨?_, by simp [Role.ok]; omega, fun hb => ?_⟩
      · rw [e1, e2, hf]
        simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]; omega
      · cases rb <;> simp [bigV] at hb; omega
    · have hO : O3 fs c i := ⟨hf, h, hh, j, g, hw⟩
      obtain ⟨e1, e2⟩ := Yc_A1 fs c i hf
      refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
      rw [e1, e2, if_pos hO, if_pos hO]; simp [OwnOK]
    · obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4])
        (by rw [hf]; simp)
      refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
      rw [e1, e2, hf]
      simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]
    · have hU : isU4 (fs.getD i .G2) := by rw [hf]; simp [isU4]
      have hwv : wAt h i = vecW (fs.getD i .G2) := by rw [hw, hf]; decide
      obtain ⟨e1, e2⟩ := Yc_U4 fs c i hU
      refine ⟨?_, by simp [Role.ok], fun hb hc4 => ?_⟩
      · rw [e1, e2]
        by_cases hF : HF fs c i <;> by_cases hb : HB fs c i <;> simp [hF, hb, OwnOK]
      · have := hB hU hwv hb
        rw [e2] at hc4; by_cases hF : HF fs c i <;> simp [hF, this] at hc4
  | so7S =>
    have hf := (role_of_other hra).1 rfl
    obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4])
      (by rw [hf]; simp)
    refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
    rw [e1, e2, hf]; simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]
  | so9S =>
    have hf := (role_of_other hra).2.1 rfl
    obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4])
      (by rw [hf]; simp)
    refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
    rw [e1, e2, hf]; simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]
  | g2F =>
    have hf := (role_of_other hra).2.2.1 rfl
    obtain ⟨e1, e2⟩ := Yc_G2 fs c i hf
    refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
    rw [e1, e2]; simp [OwnOK]
  | su3Adj =>
    have hf := (role_of_other hra).2.2.2 rfl
    obtain ⟨e1, e2⟩ := Yc_gen fs c i (by rw [hf]; simp) (by rw [hf]; simp [isU4])
      (by rw [hf]; simp)
    refine ⟨?_, by simp [Role.ok], fun hb => by cases rb <;> simp [bigV] at hb⟩
    rw [e1, e2, hf]; simp [OwnOK, Factor.ylab, Factor.vdim, Factor.isSO, Factor.cmF, Factor.isUSp]

omit hv hc in
theorem Yc_U4_le {i : Nat} (hU : isU4 (fs.getD i .G2)) : Yc fs c i ≤ 4 := by
  obtain ⟨e1, -⟩ := Yc_U4 fs c i hU; rw [e1]; split <;> omega

omit hfs hv hc in
theorem Yc_A1_le {i : Nat} (hf : fs.getD i .G2 = .A 1) : Yc fs c i ≤ 2 := by
  obtain ⟨e1, -⟩ := Yc_A1 fs c i hf; rw [e1]; split <;> omega

set_option maxHeartbeats 1000000 in
/-- **Partner bound** of a 2-gon. -/
theorem partner_ok {h : SHyper} (hh : h ∈ c) {i j : Nat} (g : Gon2 (gaugeOf fs) h i j)
    {ra rb : Role} (hra : ra ∈ roles (fs.getD i .G2) (wAt h i))
    (hrb : rb ∈ roles (fs.getD j .G2) (wAt h j)) : PB ra rb (Yc fs c j) := by
  have hl := len_gaugeOf fs
  have hj : j < fs.length := hl ▸ g.2.2.1
  have hadm := fac_adm hfs hv hc hj
  cases rb with
  | suF N =>
    obtain ⟨n, hf, rfl, -⟩ := role_of_suF hrb
    rw [hf] at hadm; simp only [Factor.Adm] at hadm
    simp only [PB]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn
    · exact Yc_A1_le (c := c) hf
    · obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp; omega) (by rw [hf]; simp [isU4])
        (by rw [hf]; simp)
      rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]
  | uspF m =>
    simp only [PB]
    rcases role_of_uspF hrb with ⟨hf, -⟩ | ⟨hf, rfl, -⟩ | ⟨hf, rfl, -⟩
    · rw [hf] at hadm; simp only [Factor.Adm] at hadm
      rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm
      · exact Yc_U4_le hfs (by rw [hf]; simp [isU4])
      · obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4]; omega)
          (by rw [hf]; simp)
        rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]; omega
    · have := Yc_A1_le (c := c) hf; omega
    · exact Yc_U4_le hfs (by rw [hf]; simp [isU4])
  | soV N =>
    simp only [PB]
    have u4 : isU4 (fs.getD j .G2) → wAt h j = vecW (fs.getD j .G2) →
        Yc fs c j + 2 ≤ 5 ∨ (Yc fs c j ≤ 4 ∧ ∀ m, ra = .uspF m → m = 1) := by
      intro hU hwv
      obtain ⟨e1, -⟩ := Yc_U4 fs c j hU
      by_cases hk : HF fs c j ∧ ¬ HB fs c j
      · right
        refine ⟨by rw [e1]; split <;> omega, fun m hm => ?_⟩
        subst hm
        apply Classical.byContradiction; intro hm1
        have hm0 : 1 ≤ m := by
          rcases role_of_uspF hra with ⟨hf, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
          · have := fac_adm hfs hv hc (hl ▸ g.2.1); rw [hf] at this; simp [Factor.Adm] at this
            omega
          · omega
          · omega
        exact hk.2 ⟨hU, h, hh, i, g.symm, hwv, m, by omega, hra⟩
      · left; rw [e1, if_neg hk]; decide
    rcases role_of_soV hrb with ⟨n, hf, rfl, hw⟩ | ⟨n, hf, rfl, hw⟩ | ⟨hf, rfl, hw⟩ |
        ⟨hf, rfl, hw⟩ | ⟨hf, rfl, hw⟩
    · rw [hf] at hadm; simp only [Factor.Adm] at hadm
      rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn
      · rcases u4 (by rw [hf]; simp [isU4]) (by rw [hw, hf]; decide) with h1 | h1
        · left; omega
        · right; exact ⟨rfl, h1⟩
      · obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4]; omega)
          (by rw [hf]; simp)
        left; rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]; omega
    · rw [hf] at hadm; simp only [Factor.Adm] at hadm
      obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4])
        (by rw [hf]; simp)
      left; rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]; omega
    · have hO : O3 fs c j := ⟨hf, h, hh, i, g.symm, hw⟩
      obtain ⟨e1, -⟩ := Yc_A1 fs c j hf
      left; rw [e1, if_pos hO]; decide
    · obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4])
        (by rw [hf]; simp)
      left; rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]
    · rcases u4 (by rw [hf]; simp [isU4]) (by rw [hw, hf]; decide) with h1 | h1
      · left; omega
      · right; exact ⟨rfl, h1⟩
  | so7S =>
    have hf := (role_of_other hrb).1 rfl
    obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4])
      (by rw [hf]; simp)
    simp only [PB]; rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]
  | so9S =>
    have hf := (role_of_other hrb).2.1 rfl
    obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4])
      (by rw [hf]; simp)
    simp only [PB]; rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]
  | g2F =>
    have hf := (role_of_other hrb).2.2.1 rfl
    simp only [PB]; rw [(Yc_G2 fs c j hf).1]; decide
  | su3Adj =>
    have hf := (role_of_other hrb).2.2.2 rfl
    obtain ⟨e1, -⟩ := Yc_gen fs c j (by rw [hf]; simp) (by rw [hf]; simp [isU4])
      (by rw [hf]; simp)
    simp only [PB]; rw [e1, hf]; simp [Factor.ylab, Factor.vdim, Factor.isSO]

omit hfs hv hc in
/-- The roles at the vector weight of `USp(4)`. -/
theorem roles_vec {f : Factor} (hU : isU4 f) {r : Role} (hr : r ∈ roles f (vecW f)) :
    r = .soV 5 := by
  rcases hU with rfl | rfl <;> simp [vecW, roles, ω, single] at hr <;> exact hr

omit hfs hv hc in
/-- A weight carrying `uspF m`, `m ≥ 2`, carries no other role. -/
theorem roles_uspF_uniq {f : Factor} {w : List Nat} {m : Nat} (hm : 2 ≤ m)
    (h : Role.uspF m ∈ roles f w) {r : Role} (hr : r ∈ roles f w) : r = .uspF m := by
  rcases role_of_uspF h with ⟨rfl, rfl⟩ | ⟨-, rfl, -⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [roles, List.mem_append] at hr
    rcases hr with h1 | h1 <;> split at h1 <;> simp_all [ω, single]
    rename_i h2; obtain ⟨rfl, h3⟩ := h2; simp [ω, single] at h3
  · omega
  · simp [roles, ω, single] at hr; exact hr

set_option maxHeartbeats 2000000 in
/-- **Per-hyper clean budget.** -/
theorem eh_le (h : SHyper) (hh : h ∈ c) {i : Nat} (hi : i < fs.length) :
    (fs.getD i .G2).data.target * Eh fs c i h ≤
      (2 * Yc fs c i + cmc fs c i) * contribAt (gaugeOf fs) i h := by
  have hl := len_gaugeOf fs
  by_cases hex : ∃ j, j < fs.length ∧ Gon2 (gaugeOf fs) h i j
  · obtain ⟨j, hj, g⟩ := hex
    have hs : Eh fs c i h = ew (gaugeOf fs) h * (Yc fs c j + βc fs c i h) := by
      unfold Eh
      rw [fsum_eq_ssum, ssum_single hj]
      · rw [if_pos g]
      · intro b _ hbj
        rw [if_neg (fun e' => hbj (Gon2.unique g e'))]; simp
    rw [hs]
    obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh g
    obtain ⟨hown, hok, hP5⟩ := own_ok hfs hv hc hh g hra hrb
    have hPB := partner_ok hfs hv hc hh g hra hrb
    have hokb : rb.ok := (own_ok hfs hv hc hh g.symm hrb hra).2.1
    have hcr := contrib_role hfs hv hc hh g hra hrb
    have hks := kappa_sc hown
    have hew := ew_le_mulH (gaugeOf fs) h
    have hew1 : 1 ≤ ew (gaugeOf fs) h := by unfold ew; split <;> (try split) <;> omega
    obtain ⟨-, -, sdA, prA⟩ := gon2_role_facts hfs hv hc hh g hra
    obtain ⟨-, -, sdB, prB⟩ := gon2_role_facts hfs hv hc hh g.symm hrb
    have hj' : j < (gaugeOf fs).length := hl ▸ hj
    have hi' : i < (gaugeOf fs).length := hl ▸ hi
    rw [← fac_gaugeOf fs hi] at sdA prA
    rw [← fac_gaugeOf fs hj] at sdB prB
    have hcx : (ra.cx || rb.cx || (ra.prR && rb.prR)) = true → ew (gaugeOf fs) h = 1 := by
      intro hx
      unfold ew
      split
      · rfl
      · rw [if_neg]
        intro hp
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
        rcases hx with (hx | hx) | ⟨hx1, hx2⟩
        · cases ra <;> simp [Role.cx] at hx
          rename_i N
          exact not_pr_of_sd hi' (by rw [sdA]; simp [Role.sdR]; omega) hp
        · cases rb <;> simp [Role.cx] at hx
          rename_i N
          exact not_pr_of_sd hj' (by rw [sdB]; simp [Role.sdR]; omega) hp
        · exact not_pr_of_eq g (by rw [prA, prB, hx1, hx2]) hp
    -- the bonus
    have hβ0 : cmc fs c i = 0 → βc fs c i h = 0 := fun e => by unfold βc; rw [if_pos e]
    have hβ4 : cmc fs c i = 4 → 1 ≤ βc fs c i h ∧ βc fs c i h ≤ 2 ∧
        (βc fs c i h = 1 → rb = .soV 5 ∧ Yc fs c j = 4) ∧
        (βc fs c i h = 2 → ¬ (ra = .uspF 1 ∧ rb = .soV 5 ∧ Yc fs c j = 4)) := by
      intro e
      unfold βc
      rw [if_neg (by omega), if_neg (by omega)]
      split
      · rename_i hd
        obtain ⟨-, j', g', hU, hw, hY⟩ := hd
        have := Gon2.unique g g'; subst this
        exact ⟨by omega, by omega, fun _ => ⟨roles_vec hU (hw ▸ hrb), hY⟩, fun h => by omega⟩
      · rename_i hd
        refine ⟨by omega, by omega, fun h => by omega, fun _ ⟨e1, e2, e3⟩ => hd ?_⟩
        subst e1; subst e2
        refine ⟨?_, j, g, ?_, ?_, e3⟩
        · rcases role_of_uspF hra with ⟨hf, -⟩ | ⟨hf, -, -⟩ | ⟨-, h1, -⟩
          · have := fac_adm hfs hv hc hi; rw [hf] at this; simp [Factor.Adm] at this
          · exact hf
          · omega
        · rcases role_of_soV hrb with ⟨n, hf, h1, -⟩ | ⟨n, hf, h1, -⟩ | ⟨-, h1, -⟩ |
            ⟨-, h1, -⟩ | ⟨hf, -, -⟩
          · have : n = 2 := by omega
            subst this; rw [hf]; simp [isU4]
          · omega
          · omega
          · omega
          · rw [hf]; simp [isU4]
        · rcases role_of_soV hrb with ⟨n, hf, h1, hw⟩ | ⟨n, hf, h1, -⟩ | ⟨-, h1, -⟩ |
            ⟨-, h1, -⟩ | ⟨hf, -, hw⟩
          · have : n = 2 := by omega
            subst this; rw [hw, hf]; decide
          · omega
          · omega
          · omega
          · rw [hw, hf]; decide
    have hβ6 : cmc fs c i = 6 → (bigV ra rb → βc fs c i h = 4) ∧
        (¬ bigV ra rb → βc fs c i h = 2) := by
      intro e
      have hU : isU4 (fs.getD i .G2) := by
        apply Classical.byContradiction; intro hU
        have h1 : cmc fs c i ≤ 4 := by
          unfold cmc; split
          · split <;> omega
          · unfold Factor.cmF; split <;> omega
        omega
      constructor
      · intro hb
        unfold βc
        rw [if_neg (by omega)]
        cases ra <;> cases rb <;> simp only [bigV] at hb
        rename_i N m
        obtain ⟨rfl, hm⟩ := hb
        have hwv : wAt h i = vecW (fs.getD i .G2) := by
          rcases role_of_soV hra with ⟨n, hf, h1, hw⟩ | ⟨n, hf, h1, -⟩ | ⟨-, h1, -⟩ |
              ⟨-, h1, -⟩ | ⟨hf, -, hw⟩
          · have : n = 2 := by omega
            subst this; rw [hw, hf]; decide
          · omega
          · omega
          · omega
          · rw [hw, hf]; decide
        rw [if_pos ⟨e, hwv, j, m, g, hm, hrb⟩]
      · intro hb
        unfold βc
        rw [if_neg (by omega), if_neg]
        · rw [if_neg]
          rintro ⟨hf, -⟩; rw [hf] at hU; simp [isU4] at hU
        · rintro ⟨-, hw, j', m, g', hm, hr⟩
          have := Gon2.unique g g'; subst this
          have e1 := roles_vec hU (hw ▸ hra)
          have e2 := roles_uspF_uniq hm hr hrb
          subst e1; subst e2
          exact hb ⟨rfl, hm⟩
    have hT := table_red ra rb hok hokb h.half hcond hown hP5 hPB (mul := mulH h) rfl hew1 hew hcx
      hβ0 hβ4 hβ6
    -- assemble
    have hκ : 0 < ra.κ * scD ra (cmc fs c i) := by
      have := scD_pos ra (cmc fs c i)
      have : 0 < ra.κ := by
        cases ra <;> simp only [Role.κ, Role.ok] at hok ⊢ <;> omega
      exact Nat.mul_pos this (scD_pos ra _)
    apply Nat.le_of_mul_le_mul_left _ hκ
    have hT' := Nat.mul_le_mul_left ((2 * Yc fs c i + cmc fs c i) * (fs.getD i .G2).data.target) hT
    calc ra.κ * scD ra (cmc fs c i) * ((fs.getD i .G2).data.target *
          (ew (gaugeOf fs) h * (Yc fs c j + βc fs c i h)))
        = (ra.κ * scD ra (cmc fs c i)) * (fs.getD i .G2).data.target *
          (ew (gaugeOf fs) h * (Yc fs c j + βc fs c i h)) := by ac_rfl
      _ = (2 * Yc fs c i + cmc fs c i) * (fs.getD i .G2).data.target *
          (scN ra * ew (gaugeOf fs) h * (Yc fs c j + βc fs c i h)) := by rw [hks]; ac_rfl
      _ ≤ (2 * Yc fs c i + cmc fs c i) * (fs.getD i .G2).data.target *
          (scD ra (cmc fs c i) * mulH h * rb.dimR) := hT'
      _ = scD ra (cmc fs c i) * (2 * Yc fs c i + cmc fs c i) *
          (mulH h * (fs.getD i .G2).data.target * rb.dimR) := by ac_rfl
      _ = scD ra (cmc fs c i) * (2 * Yc fs c i + cmc fs c i) *
          (ra.κ * contribAt (gaugeOf fs) i h) := by rw [hcr]
      _ = ra.κ * scD ra (cmc fs c i) *
          ((2 * Yc fs c i + cmc fs c i) * contribAt (gaugeOf fs) i h) := by ac_rfl
  · have hs : Eh fs c i h = 0 := by
      unfold Eh
      exact Quiver.SOUSp.fsum_zero_of_lt _ (fun j hj => by
        rw [if_neg (fun e => hex ⟨j, hj, e⟩)]; simp)
    rw [hs]; simp

/-- **Node budget.** -/
theorem node_sum {i : Nat} (hi : i < fs.length) :
    lsum (c.map (Eh fs c i)) ≤ 2 * Yc fs c i + cmc fs c i := by
  have hl := len_gaugeOf fs
  have hT := target_pos (hfs _ (getD_mem hi))
  have hconf := hc i (hl ▸ hi)
  rw [targetAt, fac_gaugeOf fs hi] at hconf
  have key : (fs.getD i .G2).data.target * lsum (c.map (Eh fs c i)) ≤
      (fs.getD i .G2).data.target * (2 * Yc fs c i + cmc fs c i) := by
    rw [lsum_map_mul_left']
    calc _ ≤ lsum (c.map fun h => (2 * Yc fs c i + cmc fs c i) * contribAt (gaugeOf fs) i h) :=
          lsum_map_le c (fun h hh => eh_le hfs hv hc h hh hi)
      _ = (2 * Yc fs c i + cmc fs c i) * (fs.getD i .G2).data.target := by
          rw [← lsum_map_mul_left', hconf]
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left key hT

omit hfs hv hc in
theorem cmc_cases (i : Nat) : cmc fs c i = 0 ∨ cmc fs c i = 4 ∨ cmc fs c i = 6 := by
  unfold cmc; split
  · split <;> omega
  · split
    · split
      · split <;> omega
      · omega
    · unfold Factor.cmF; split <;> omega

omit hv hc in
theorem Yc_of_cmc4 {i : Nat} (hi : i < fs.length) (h4 : cmc fs c i = 4) : 2 ≤ Yc fs c i := by
  have hadm := hfs _ (getD_mem hi)
  unfold cmc at h4; unfold Yc
  split
  · split at h4 <;> simp_all
  · rename_i hA
    rw [if_neg hA] at h4
    split
    · split <;> omega
    · rename_i hU
      rw [if_neg hU] at h4
      split
      · omega
      · rename_i hG
        revert h4 hadm
        unfold Factor.cmF Factor.ylab Factor.isUSp Factor.isSO Factor.vdim
        cases fs.getD i .G2 <;> simp [Factor.Adm] <;> omega

omit hfs hv hc in
theorem beta_cases (i : Nat) (h : SHyper) :
    (cmc fs c i = 0 → βc fs c i h = 0) ∧ (cmc fs c i = 4 → βc fs c i h = 1 ∨ βc fs c i h = 2) ∧
    (cmc fs c i = 6 → βc fs c i h = 2 ∨ βc fs c i h = 4) := by
  unfold βc
  refine ⟨fun e => by rw [if_pos e], fun e => ?_, fun e => ?_⟩
  · rw [if_neg (by omega), if_neg (by omega)]; split <;> simp
  · rw [if_neg (by omega)]; split
    · simp
    · split
      · rename_i h1 h2
        exfalso
        obtain ⟨hA, -⟩ := h2
        unfold cmc at e; rw [if_pos hA] at e; split at e <;> omega
      · simp

omit hfs hv hc in
theorem beta_one {i : Nat} {h : SHyper} (hb : βc fs c i h = 1) :
    fs.getD i .G2 = .A 1 ∧ ∃ j, Gon2 (gaugeOf fs) h i j ∧ Yc fs c j = 4 := by
  unfold βc at hb
  split at hb
  · omega
  · split at hb
    · omega
    · split at hb
      · rename_i h1 h2 h3
        obtain ⟨hA, j, g, -, -, hY⟩ := h3
        exact ⟨hA, j, g, hY⟩
      · omega

omit hfs hv hc in
theorem vec_ne_fund (f : Factor) : vecW f ≠ fundW f := by
  unfold vecW fundW; split <;> decide

omit hfs hv hc in
theorem ew_pos (h : SHyper) : 1 ≤ ew (gaugeOf fs) h := by
  unfold ew; split <;> (try split) <;> omega

open Classical in
set_option maxHeartbeats 2000000 in
/-- **The clean balance** at every node of the full 2-gon graph. -/
theorem clean_bal {i : Nat} (hi : i < fs.length) :
    fsum fs.length (fun j => edgeW fs c i j * Yc fs c j) ≤
      2 * Yc fs c i + Quiver.Clean.cl fs.length (edgeW fs c) (Yc fs c) i +
        Quiver.Clean.df fs.length (edgeW fs c) (Yc fs c) i := by
  rw [AY_eq]
  have hS := node_sum hfs hv hc hi
  have hsplit : lsum (c.map (Eh fs c i)) = lsum (c.map (ay fs c i)) +
      lsum (c.map fun h => dw fs i h * βc fs c i h) := by
    rw [← Quiver.lsum_map_add]; congr 1; apply List.map_congr_left; intro h _; exact Eh_split ..
  have hdeg := deg_eq fs c i
  have hcl0 := Quiver.Clean.cl_le fs.length (edgeW fs c) (Yc fs c) i
  rcases cmc_cases (fs := fs) (c := c) i with h0 | h4 | h6
  · omega
  · -- `USp`-type node
    have hβ : ∀ h, βc fs c i h = 1 ∨ βc fs c i h = 2 := fun h => (beta_cases i h).2.1 h4
    have hB : lsum (c.map fun h => dw fs i h * βc fs c i h) +
        lsum (c.map fun h => if βc fs c i h = 1 then dw fs i h else 0) =
        2 * lsum (c.map (dw fs i)) := by
      rw [← Quiver.lsum_map_add, lsum_map_mul_left']; congr 1; apply List.map_congr_left
      intro h _; rcases hβ h with e | e <;> simp [e] <;> omega
    have hY2 := Yc_of_cmc4 hfs hi h4
    by_cases hD : lsum (c.map fun h => if βc fs c i h = 1 then dw fs i h else 0) = 0
    · rw [hD] at hB
      unfold Quiver.Clean.cl
      rw [hdeg]
      by_cases hd0 : lsum (c.map (dw fs i)) = 0
      · have : lsum (c.map (ay fs c i)) = 0 := lsum_zero_pt (fun h _ e => by
          rcases dw_ay fs c i h hi with ⟨-, e2, -⟩ | ⟨j, -, -, e1, e2⟩
          · exact e2
          · have := ew_pos (fs := fs) h; omega) hd0
        omega
      · split <;> omega
    · -- the defect: an `SU(2)` next to a `USp(4)` using both
      obtain ⟨h₁, hm₁, hpos⟩ := lsum_pos_exists (f := fun h => if βc fs c i h = 1 then dw fs i h
        else 0) (l := c) (by omega)
      have hb1 : βc fs c i h₁ = 1 := by
        split at hpos
        · assumption
        · omega
      obtain ⟨hA, -⟩ := beta_one hb1
      have hYi : Yc fs c i = 2 := by
        obtain ⟨e1, e2⟩ := Yc_A1 fs c i hA
        rw [e2] at h4; rw [e1]; split at h4 <;> simp_all
      have hsp := lsum_ite_split c (fun h => βc fs c i h = 1) (ay fs c i)
      have hsp2 := lsum_ite_split c (fun h => βc fs c i h = 1) (dw fs i)
      have hd1 : lsum (c.map fun h => if βc fs c i h = 1 then ay fs c i h else 0) =
          4 * lsum (c.map fun h => if βc fs c i h = 1 then dw fs i h else 0) := by
        rw [lsum_map_mul_left']; congr 1; apply List.map_congr_left; intro h _
        split
        · rename_i e
          obtain ⟨-, j', g', hY⟩ := beta_one e
          rcases dw_ay fs c i h hi with ⟨-, -, hn⟩ | ⟨j, -, g, e1, e2⟩
          · exact absurd g' (hn j')
          · have := Gon2.unique g g'; subst this; rw [e1, e2, hY]; ac_rfl
        · rfl
      have hn1 : lsum (c.map fun h => if βc fs c i h = 1 then 0 else dw fs i h) ≤
          lsum (c.map fun h => if βc fs c i h = 1 then 0 else ay fs c i h) := by
        apply lsum_le_pt; intro h _
        split
        · exact Nat.le_refl 0
        · rcases dw_ay fs c i h hi with ⟨e1, e2, -⟩ | ⟨j, hj, -, e1, e2⟩
          · omega
          · have := Yc_pos fs c j; rw [e1, e2]; exact Nat.le_mul_of_pos_right _ this
      have hn0 : lsum (c.map fun h => if βc fs c i h = 1 then 0 else dw fs i h) = 0 →
          lsum (c.map fun h => if βc fs c i h = 1 then 0 else ay fs c i h) = 0 := by
        intro e
        refine lsum_zero_pt (fun h _ e' => ?_) e
        try simp only at e' ⊢
        split
        · rfl
        · rw [if_neg (by assumption)] at e'
          rcases dw_ay fs c i h hi with ⟨-, e2, -⟩ | ⟨j, -, -, e1, e2⟩
          · exact e2
          · have := ew_pos (fs := fs) h; omega
      unfold Quiver.Clean.cl Quiver.Clean.df
      rw [hdeg, hYi]
      by_cases hDn : lsum (c.map fun h => if βc fs c i h = 1 then 0 else dw fs i h) = 0
      · have := hn0 hDn
        split <;> (try split) <;> omega
      · -- one more neighbour, of label `1`
        obtain ⟨h₂, hm₂, hpos₂⟩ := lsum_pos_exists (f := fun h => if βc fs c i h = 1 then 0
          else dw fs i h) (l := c) (by omega)
        have hb2 : βc fs c i h₂ ≠ 1 := by
          split at hpos₂
          · omega
          · assumption
        have hle := lsum_ge_mem hm₂ (fun h => if βc fs c i h = 1 then 0 else ay fs c i h)
        simp only [if_neg hb2] at hle hpos₂
        rcases dw_ay fs c i h₂ hi with ⟨e1, -, -⟩ | ⟨j, hj, g, e1, e2⟩
        · omega
        · have hYj := Yc_pos fs c j
          have hew := ew_pos (fs := fs) h₂
          have hj1 : Yc fs c j = 1 := by
            have : ew (gaugeOf fs) h₂ * Yc fs c j ≤ 1 := by omega
            have : Yc fs c j ≤ ew (gaugeOf fs) h₂ * Yc fs c j := Nat.le_mul_of_pos_left _ hew
            omega
          have hEW : 0 < edgeW fs c i j := by
            rw [edgeW_eq]
            have := lsum_ge_mem hm₂ (fun h => if Gon2 (gaugeOf fs) h i j then
              ew (gaugeOf fs) h else 0)
            simp only [if_pos g] at this; omega
          have hdf : (if lsum (c.map (dw fs i)) = 2 ∧ 2 = 2 ∧ ∃ j < fs.length,
              0 < edgeW fs c i j ∧ Yc fs c j = 1 then 1 else 0) = 1 := by
            rw [if_pos]
            refine ⟨by omega, rfl, j, hj, hEW, hj1⟩
          split <;> omega
  · -- `USp(4)` using both its `4` and a big `5`
    have hU : isU4 (fs.getD i .G2) ∧ HF fs c i ∧ HB fs c i := by
      unfold cmc at h6
      split at h6
      · split at h6 <;> omega
      · split at h6
        · rename_i hU
          split at h6
          · split at h6
            · rename_i hF hB; exact ⟨hU, hF, hB⟩
            · omega
          · omega
        · unfold Factor.cmF at h6; split at h6 <;> omega
    obtain ⟨hU, ⟨-, h₂, hm₂, j₂, g₂, hw₂⟩, ⟨-, h₁, hm₁, j₁, g₁, hw₁, m, hm, hr⟩⟩ := hU
    have hYi : Yc fs c i = 3 := by
      obtain ⟨e1, -⟩ := Yc_U4 fs c i hU
      rw [e1]; split
      · rename_i h; exact absurd (⟨hU, h₁, hm₁, j₁, g₁, hw₁, m, hm, hr⟩ : HB fs c i) h.2
      · rfl
    have hb1 : βc fs c i h₁ = 4 := by
      unfold βc; rw [if_neg (by omega), if_pos ⟨h6, hw₁, j₁, m, g₁, hm, hr⟩]
    have hb2 : βc fs c i h₂ = 2 := by
      rcases (beta_cases i h₂).2.2 h6 with e | e
      · exact e
      · exfalso
        unfold βc at e
        rw [if_neg (by omega)] at e
        split at e
        · rename_i hc; exact vec_ne_fund _ (hc.2.1.symm.trans hw₂)
        · split at e <;> omega
    have hne : h₁ ≠ h₂ := fun e => vec_ne_fund (fs.getD i .G2) (hw₁.symm.trans (e ▸ hw₂))
    have h2 := lsum_two hm₁ hm₂ hne (fun h => dw fs i h * βc fs c i h)
    rcases dw_ay fs c i h₁ hi with ⟨-, -, hn⟩ | ⟨_, -, -, d1, -⟩
    · exact absurd g₁ (hn j₁)
    rcases dw_ay fs c i h₂ hi with ⟨-, -, hn⟩ | ⟨_, -, -, d2, -⟩
    · exact absurd g₂ (hn j₂)
    have := ew_pos (fs := fs) h₁; have := ew_pos (fs := fs) h₂
    simp only [hb1, hb2] at h2
    rw [d1, d2] at h2
    omega

omit hfs hv hc in
theorem dw_zero_of {i : Nat} (hi : i < fs.length) {h : SHyper}
    (hn : ∀ j, ¬ Gon2 (gaugeOf fs) h i j) : dw fs i h = 0 := by
  rcases dw_ay fs [] i h hi with ⟨e, -, -⟩ | ⟨j, -, g, -, -⟩
  · exact e
  · exact absurd g (hn j)

open Classical in
/-- Label `1` only at leaves. -/
theorem deg_le_one {i : Nat} (hi : i < fs.length) (hy : Yc fs c i = 1) :
    Quiver.SOUSp.deg fs.length (edgeW fs c) i ≤ 1 := by
  rw [deg_eq]
  by_cases hA : fs.getD i .G2 = .A 1
  · obtain ⟨e1, -⟩ := Yc_A1 fs c i hA
    rw [e1] at hy
    by_cases hO : O3 fs c i
    · obtain ⟨h₀, hh₀, j₀, g₀, -, hhalf, htr⟩ := sat_O3 hfs hv hc hi hO
      rw [lsum_erase hh₀]
      have hz : lsum ((c.erase h₀).map (dw fs i)) = 0 := by
        refine lsum_zero_pt (f := fun _ => 0) (fun h hm _ => ?_) (Quiver.lsum_map_zero _)
        exact dw_zero_of hi (fun j g => g.2.2.2.1 (htr h hm))
      rcases dw_ay fs c i h₀ hi with ⟨-, -, hn⟩ | ⟨j, -, -, e, -⟩
      · exact absurd g₀ (hn j₀)
      · rw [e, hz]; unfold ew; rw [if_pos hhalf]; decide
    · rw [if_neg hO] at hy; omega
  · have : lsum (c.map (dw fs i)) = 0 := by
      refine lsum_zero_pt (f := fun _ => 0) (fun h hm _ => ?_) (Quiver.lsum_map_zero _)
      refine dw_zero_of hi (fun j g => ?_)
      obtain ⟨ra, hra, rb, hrb, -⟩ := gon2_roles hfs hv hc hm g
      obtain ⟨hown, -, -⟩ := own_ok hfs hv hc hm g hra hrb
      rw [hy] at hown
      cases ra <;> simp only [OwnOK] at hown <;> (try omega)
      rename_i N
      have hN : N = 3 := by omega
      subst hN
      rcases role_of_soV hra with ⟨n, hf, h1, -⟩ | ⟨n, hf, h1, -⟩ | ⟨hf, -, -⟩ | ⟨-, h1, -⟩ |
          ⟨-, h1, -⟩
      · have := fac_adm hfs hv hc hi; rw [hf] at this; simp [Factor.Adm] at this; omega
      · omega
      · exact hA hf
      · omega
      · omega
    omega

end Model

/-! ## The full component -/

theorem edgeW_symm' (fs : List Factor) (c : List SHyper) (i j : Nat) :
    edgeW fs c i j = edgeW fs c j i := by
  rw [edgeW_eq, edgeW_eq]; congr 1; apply List.map_congr_left; intro h _
  by_cases g : Gon2 (gaugeOf fs) h i j
  · rw [if_pos g, if_pos g.symm]
  · rw [if_neg g, if_neg (fun g' => g g'.symm)]

theorem edgeW_supp (fs : List Factor) (c : List SHyper) :
    Quiver.Supported fs.length (edgeW fs c) := by
  intro i j hp
  obtain ⟨h, -, g⟩ := edgeW_pos hp
  have hl := len_gaugeOf fs
  exact ⟨hl ▸ g.2.1, hl ▸ g.2.2.1⟩

theorem edgeW_loop (fs : List Factor) (c : List SHyper) (i : Nat) : edgeW fs c i i = 0 :=
  Nat.eq_zero_of_not_pos fun hp => by obtain ⟨h, -, g⟩ := edgeW_pos hp; exact g.1 rfl

/-- **The full 2-gon component of a factor of rank `> 100`** is a finite or affine ADE diagram
(item 5'' of `bt_classification`). -/
theorem full_component (fs : List Factor) (c : List SHyper) (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
    (a₀ : Nat) (ha₀ : a₀ < fs.length) (hr : 100 < (fs.getD a₀ .G2).data.rank) :
    ∃ (P : Quiver.Pattern) (vs : List Nat), (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧
      vs.length = P.m ∧ vs.Nodup ∧ (∀ v, v ∈ vs ↔ Quiver.Reach (edgeW fs c) a₀ v) ∧
      ∀ i j, i < P.m → j < P.m → edgeW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j := by
  have hbig : 100 < Yc fs c a₀ := by
    have h12 : 12 < (fs.getD a₀ .G2).data.rank := by omega
    obtain ⟨n, hn, hf⟩ := large_factor h12
    have hle := rank_le_ylab h12
    obtain ⟨e1, -⟩ := Yc_gen fs c a₀ (by rcases hf with e | e | e | e <;> rw [e] <;> simp <;> omega)
      (by rcases hf with e | e | e | e <;> rw [e] <;> simp [isU4] <;> omega)
      (by rcases hf with e | e | e | e <;> rw [e] <;> simp)
    rw [e1]; omega
  exact Quiver.Clean.component_clean ha₀ (edgeW_symm' fs c) (edgeW_supp fs c) (edgeW_loop fs c)
    (fun i _ _ => Yc_pos fs c i) (fun i hi _ e => deg_le_one hfs hv hc hi e)
    (fun i hi _ => clean_bal hfs hv hc hi) hbig

/-- **Full shape** (item 5''): for every factor `a₀` of rank `> C`, its component in the full
2-gon graph `edgeW` (on all factors) is a finite or affine ADE diagram `P`, listed by `vs`. -/
def FullShape (C : Nat) (fs : List Factor) (c : List SHyper) : Prop :=
  ∀ a₀ < fs.length, C < (fs.getD a₀ .G2).data.rank →
    ∃ (P : Quiver.Pattern) (vs : List Nat), (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧
      vs.length = P.m ∧ vs.Nodup ∧ (∀ v, v ∈ vs ↔ Quiver.Reach (edgeW fs c) a₀ v) ∧
      ∀ i j, i < P.m → j < P.m → edgeW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j

theorem full_shape (fs : List Factor) (c : List SHyper) (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) : FullShape 100 fs c :=
  fun a₀ ha₀ hr => full_component fs c hfs hv hc a₀ ha₀ hr

end Semisimple
end N2
