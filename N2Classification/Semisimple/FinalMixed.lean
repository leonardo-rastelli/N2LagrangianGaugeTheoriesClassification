import N2Classification.Semisimple.FinalSOUSp
import N2Classification.Quiver.Mixed

/-!
# Q7: the large-rank 2-gon graph is finite or affine ADE (`bt_dynkin_or_bounded`)

[BT] §4.2–4.4 ("only Dynkin-type graphs allow unbounded labels"), in the strong form: on the
factors of rank `> 12`, every component of the 2-gon graph is a finite or affine ADE diagram.
No separate input from the all-`SU` or the pure SO–USp analysis is needed.

**Unified shifted balance.** A factor of rank `> 12` is `SU(x)`, `USp(x)` or `SO(x)`, `x` the
dimension of its defining representation (`Factor.vdim`), and its only [BT] role is that
representation (`large_cases`), with `κ = 4x`, `2x + 4`, `2x − 4`. By `contrib_role`, a 2-gon
`h` between large `i` and `j` uses `mulH(h) · xⱼ` of the budget `κᵢ` at `i`; the edge weight of
`h` in the 2-gon graph is `ew h ≤ mulH h` (half: `1`; full pseudoreal: `2`; other full: `1`).
In **reduced labels** `y = x − 2` (`SO`), `y = x` (`SU`, `USp`) this gives at every large node
(`large_balance`)
  `(A y)ᵢ + cpᵢ ≤ 2 yᵢ + cmᵢ`,  `cm = 4·[USp]`,  `cpᵢ = ∑ⱼ Aᵢⱼ · (2 if i is USp or j is SO)`,
because: at `SU(x)` every 2-gon is a full, non-pseudoreal hyper (`□` is complex), so
`mulH = 2 ew`; at `USp(x)` a neighbour that is not `SO` is `SU` (complex) or `USp` (real
bifundamental), so `mulH = 2 = 2 ew` and `mulH·xⱼ ≥ ew·(xⱼ + 2)`; at `SO(x)`,
`κ = 2y`. Hence the negative part of the shift is local: `cm ≤ cp`, or (USp)
`cm + 2 deg = cp + 4`. Then `Quiver.Large.component_large` applies (labels `≥ 13`).

All other matter (node-local, 2-gons to small factors, 3-gons) only uses budget.
-/

namespace N2
namespace Semisimple

open Quiver (fsum)

/-! ## The 2-gon graph -/

open Classical in
/-- Number of 2-gon edges between `a ≠ b`: a half-hyper counts once, a full hyper in a
pseudoreal representation twice (it is two half-hypers), any other full hyper once. -/
noncomputable def edgeW (fs : List Factor) (c : List SHyper) (a b : Nat) : Nat :=
  lsum (c.map fun h => if Gon2 (gaugeOf fs) h a b then
    (if h.half then 1 else if Pseudoreal (gaugeOf fs) h then 2 else 1) else 0)

open Classical in
/-- The 2-gon graph restricted to the factors of rank `> C`. -/
noncomputable def bigA (C : Nat) (fs : List Factor) (c : List SHyper) (a b : Nat) : Nat :=
  if C < (fs.getD a .G2).data.rank ∧ C < (fs.getD b .G2).data.rank then edgeW fs c a b else 0

/-- Every component of the large-rank 2-gon graph is a finite or affine ADE diagram. -/
def DynkinOrBounded (C : Nat) (fs : List Factor) (c : List SHyper) : Prop :=
  ∀ a₀ < fs.length, C < (fs.getD a₀ .G2).data.rank →
    ∃ (P : Quiver.Pattern) (vs : List Nat), (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧
      vs.length = P.m ∧ vs.Nodup ∧
      (∀ v, v ∈ vs ↔ Quiver.Reach (bigA C fs c) a₀ v) ∧
      ∀ i j, i < P.m → j < P.m → bigA C fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j

/-! ## Large factors -/

namespace Factor

/-- Dimension of the defining representation. -/
def vdim : Factor → Nat
  | A n => n + 1 | B n => 2 * n + 1 | C n => 2 * n | D n => 2 * n | _ => 0

def isSO : Factor → Bool
  | B _ => true | D _ => true | _ => false

def isUSp : Factor → Bool
  | C _ => true | _ => false

/-- Reduced label: `SO(x) ↦ x − 2`, `SU(x), USp(x) ↦ x`. -/
def ylab (f : Factor) : Nat := if f.isSO then f.vdim - 2 else f.vdim

/-- Scale of the budget: `κ = sc · (2 y + cm)`. -/
def sc (f : Factor) : Nat := if f.isSO || f.isUSp then 1 else 2

def cmF (f : Factor) : Nat := if f.isUSp then 4 else 0

end Factor

theorem roleA {n : Nat} (hn : 13 ≤ n) {w : List Nat} {r : Role} (h : r ∈ roles (.A n) w) :
    r = .suF (n + 1) := by
  simp only [roles, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all <;> omega

theorem roleB {n : Nat} (hn : 13 ≤ n) {w : List Nat} {r : Role} (h : r ∈ roles (.B n) w) :
    r = .soV (2 * n + 1) := by
  simp only [roles, List.mem_append] at h
  rcases h with ((h | h) | h) | h <;> split at h <;> simp_all <;> omega

theorem roleC {n : Nat} (hn : 13 ≤ n) {w : List Nat} {r : Role} (h : r ∈ roles (.C n) w) :
    r = .uspF n := by
  simp only [roles, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp_all <;> omega

theorem roleD {n : Nat} (hn : 13 ≤ n) {w : List Nat} {r : Role} (h : r ∈ roles (.D n) w) :
    r = .soV (2 * n) := by
  simp only [roles, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp_all <;> omega

/-- A factor of rank `> 12` is classical of rank `≥ 13`. -/
theorem large_factor {f : Factor} (hr : 12 < f.data.rank) :
    ∃ n, 13 ≤ n ∧ (f = .A n ∨ f = .B n ∨ f = .C n ∨ f = .D n) := by
  cases f with
  | A n => rw [Factor.data, rank_A] at hr; exact ⟨n, hr, .inl rfl⟩
  | B n => rw [Factor.data, rank_B] at hr; exact ⟨n, hr, .inr (.inl rfl)⟩
  | C n => rw [Factor.data, rank_C] at hr; exact ⟨n, hr, .inr (.inr (.inl rfl))⟩
  | D n => rw [Factor.data, rank_D] at hr; exact ⟨n, hr, .inr (.inr (.inr rfl))⟩
  | G2 => exact absurd hr (by decide)
  | F4 => exact absurd hr (by decide)
  | E6 => exact absurd hr (by decide)
  | E7 => exact absurd hr (by decide)
  | E8 => exact absurd hr (by decide)

theorem ylab_ge {f : Factor} (hr : 12 < f.data.rank) : 13 ≤ f.ylab := by
  obtain ⟨n, hn, rfl | rfl | rfl | rfl⟩ := large_factor hr <;>
    simp [Factor.ylab, Factor.isSO, Factor.vdim] <;> omega

/-- **The role of a large factor** is its defining representation. -/
theorem large_cases {f : Factor} (hr : 12 < f.data.rank) {w : List Nat} {r : Role}
    (hm : r ∈ roles f w) : r.dimR = f.vdim ∧ r.κ = f.sc * (2 * f.ylab + f.cmF) ∧
      ((f.isSO = false ∧ f.isUSp = false ∧ r.sdR = false ∧ 14 ≤ f.vdim) ∨
       (f.isSO = false ∧ f.isUSp = true ∧ r.prR = true ∧ 26 ≤ f.vdim) ∨
       (f.isSO = true ∧ f.isUSp = false ∧ 25 ≤ f.vdim)) := by
  obtain ⟨n, hn, rfl | rfl | rfl | rfl⟩ := large_factor hr
  · rw [roleA hn hm]
    simp [Role.dimR, Role.κ, Role.sdR, Factor.vdim, Factor.sc, Factor.ylab, Factor.cmF,
      Factor.isSO, Factor.isUSp]; omega
  · rw [roleB hn hm]
    simp [Role.dimR, Role.κ, Factor.vdim, Factor.sc, Factor.ylab, Factor.cmF,
      Factor.isSO, Factor.isUSp]; omega
  · rw [roleC hn hm]
    simp [Role.dimR, Role.κ, Role.prR, Factor.vdim, Factor.sc, Factor.ylab, Factor.cmF,
      Factor.isSO, Factor.isUSp]; omega
  · rw [roleD hn hm]
    simp [Role.dimR, Role.κ, Factor.vdim, Factor.sc, Factor.ylab, Factor.cmF,
      Factor.isSO, Factor.isUSp]; omega

/-! ## Reality of 2-gons -/

theorem not_pr_of_sd {gs : List SimpleData} {h : SHyper} {a : Nat} (ha : a < gs.length)
    (hsd : (fac gs a).selfDual (wAt h a) = false) : ¬ Pseudoreal gs h := fun hp => by
  have := hp.1 a ha; rw [hsd] at this; exact absurd this (by decide)

theorem not_pr_of_eq {gs : List SimpleData} {h : SHyper} {a b : Nat} (g : Gon2 gs h a b)
    (he : (fac gs a).pseudoreal (wAt h a) = (fac gs b).pseudoreal (wAt h b)) :
    ¬ Pseudoreal gs h := fun hp => by
  have hodd := hp.2
  unfold numPseudo at hodd
  rw [ssum_two g.2.1 g.2.2.1 g.1 (fun d hd h1 h2 => by
    have := g.2.2.2.2.2 d hd h1 h2; unfold TrivAt at this
    rw [this, pseudoreal_zeroW]; rfl), he] at hodd
  revert hodd
  cases (fac gs b).pseudoreal (wAt h b) <;> simp

open Classical in
/-- Edge weight of a hyper. -/
noncomputable def ew (gs : List SimpleData) (h : SHyper) : Nat :=
  if h.half then 1 else if Pseudoreal gs h then 2 else 1

theorem ew_le_mulH (gs : List SimpleData) (h : SHyper) : ew gs h ≤ mulH h := by
  unfold ew mulH; split <;> (try split) <;> omega

theorem ew_full {gs : List SimpleData} {h : SHyper} (hv : Valid gs h) (hn : ¬ Pseudoreal gs h) :
    ew gs h = 1 ∧ mulH h = 2 := by
  have hh : h.half = false := by
    cases e : h.half
    · rfl
    · exact absurd (hv.2.2.2 e) hn
  unfold ew mulH; simp [hh, hn]

/-! ## The unified shifted balance -/

/-- Reduced label of node `i`. -/
def yN (fs : List Factor) (i : Nat) : Nat := (fs.getD i .G2).ylab

/-- Extra weight of the edge `i — j` in the balance at `i`. -/
def bonus (fs : List Factor) (i j : Nat) : Nat :=
  if (fs.getD i .G2).isUSp = true ∨ (fs.getD j .G2).isSO = true then 2 else 0

noncomputable def cpN (C : Nat) (fs : List Factor) (c : List SHyper) (i : Nat) : Nat :=
  fsum fs.length (fun j => bigA C fs c i j * bonus fs i j)

def cmN (fs : List Factor) (i : Nat) : Nat := (fs.getD i .G2).cmF

theorem lsum_map_zero {α : Type} : ∀ (l : List α), lsum (l.map fun _ => 0) = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, lsum, lsum_map_zero l]

open Classical in
theorem bigA_eq (C : Nat) (fs : List Factor) (c : List SHyper) (i j : Nat) :
    bigA C fs c i j = lsum (c.map fun h =>
      if (C < (fs.getD i .G2).data.rank ∧ C < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j
      then ew (gaugeOf fs) h else 0) := by
  unfold bigA edgeW
  by_cases hL : C < (fs.getD i .G2).data.rank ∧ C < (fs.getD j .G2).data.rank
  · rw [if_pos hL]
    congr 1; apply List.map_congr_left; intro h _
    simp only [hL, true_and]; rfl
  · rw [if_neg hL]
    have : (c.map fun h => if (C < (fs.getD i .G2).data.rank ∧ C < (fs.getD j .G2).data.rank) ∧
        Gon2 (gaugeOf fs) h i j then ew (gaugeOf fs) h else 0) = c.map fun _ => 0 := by
      apply List.map_congr_left; intro h _; rw [if_neg (fun e => hL e.1)]
    rw [this, lsum_map_zero]

theorem bigA_symm (C : Nat) (fs : List Factor) (c : List SHyper) (i j : Nat) :
    bigA C fs c i j = bigA C fs c j i := by
  rw [bigA_eq, bigA_eq]
  congr 1; apply List.map_congr_left; intro h _
  by_cases e : Gon2 (gaugeOf fs) h i j
  · have e' := e.symm
    by_cases hL : C < (fs.getD i .G2).data.rank ∧ C < (fs.getD j .G2).data.rank
    · rw [if_pos ⟨hL, e⟩, if_pos ⟨⟨hL.2, hL.1⟩, e'⟩]
    · rw [if_neg (fun x => hL x.1), if_neg (fun x => hL ⟨x.1.2, x.1.1⟩)]
  · rw [if_neg (fun x => e x.2), if_neg (fun x => e x.2.symm)]

theorem bigA_pos {C : Nat} {fs : List Factor} {c : List SHyper} {i j : Nat}
    (hp : 0 < bigA C fs c i j) :
    C < (fs.getD i .G2).data.rank ∧ C < (fs.getD j .G2).data.rank ∧
      ∃ h ∈ c, Gon2 (gaugeOf fs) h i j := by
  rw [bigA_eq] at hp
  obtain ⟨h, hh, hpos⟩ := lsum_pos_exists hp
  split at hpos
  · rename_i e; exact ⟨e.1.1, e.1.2, h, hh, e.2⟩
  · omega

theorem bigA_supported (C : Nat) (fs : List Factor) (c : List SHyper) :
    Quiver.Supported fs.length (bigA C fs c) := by
  intro i j hp
  obtain ⟨-, -, h, -, g⟩ := bigA_pos hp
  have hl := len_gaugeOf fs
  exact ⟨hl ▸ g.2.1, hl ▸ g.2.2.1⟩

theorem bigA_loop (C : Nat) (fs : List Factor) (c : List SHyper) (i : Nat) :
    bigA C fs c i i = 0 :=
  Nat.eq_zero_of_not_pos fun hp => by
    obtain ⟨-, -, h, -, g⟩ := bigA_pos hp; exact g.1 rfl

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- A 2-gon is in [BT] Table 3. -/
theorem gon2_pair {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) :
    btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true := by
  have hl := len_gaugeOf fs
  have ha : a < fs.length := hl ▸ g.2.1
  have hb : b < fs.length := hl ▸ g.2.2.1
  rcases hyper_cases hfs hv hc hh ha g.2.2.2.1 with H | ⟨b', hb', hba, hntb', H2, hp⟩ |
      ⟨b', hb', d, hd, hba', hda, hbd, hntb', hntd, H3, ht⟩
  · exact absurd (H b hb (Ne.symm g.1)) g.2.2.2.2.1
  · have : b' = b := Gon2.unique g ⟨Ne.symm hba, hl ▸ ha, hl ▸ hb', g.2.2.2.1, hntb',
      fun e he h1 h2 => H2 e (hl ▸ he) h1 h2⟩
    subst this; exact hp
  · have e1 : b' = b := Classical.byContradiction fun hne =>
      hntb' (g.2.2.2.2.2 b' (hl ▸ hb') hba' hne)
    have e2 : d = b := Classical.byContradiction fun hne =>
      hntd (g.2.2.2.2.2 d (hl ▸ hd) hda hne)
    exact absurd (e1.trans e2.symm) hbd

set_option linter.unusedSimpArgs false in
open Classical in
/-- **Per-hyper budget.** -/
theorem share_le {C : Nat} (hC : 12 ≤ C) {i : Nat} (hi : i < fs.length)
    (hri : C < (fs.getD i .G2).data.rank) {h : SHyper} (hh : h ∈ c) :
    (fs.getD i .G2).sc * (fs.getD i .G2).data.target *
        fsum fs.length (fun j => (if (C < (fs.getD i .G2).data.rank ∧
          C < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j
          then ew (gaugeOf fs) h else 0) * (yN fs j + bonus fs i j)) ≤
      ((fs.getD i .G2).sc * (2 * yN fs i + cmN fs i)) * contribAt (gaugeOf fs) i h := by
  have hl := len_gaugeOf fs
  by_cases hex : ∃ j, j < fs.length ∧ ((C < (fs.getD i .G2).data.rank ∧
      C < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j)
  · obtain ⟨j, hj, hL, g⟩ := hex
    have hs : fsum fs.length (fun j => (if (C < (fs.getD i .G2).data.rank ∧
          C < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j
          then ew (gaugeOf fs) h else 0) * (yN fs j + bonus fs i j)) =
        ew (gaugeOf fs) h * (yN fs j + bonus fs i j) := by
      rw [fsum_eq_ssum, ssum_single hj]
      · rw [if_pos ⟨hL, g⟩]
      · intro b _ hbj
        rw [if_neg (fun e' => hbj (Gon2.unique g e'.2))]; simp
    rw [hs]
    have hp := gon2_pair hfs hv hc hh g
    simp only [btPairOK, List.any_eq_true] at hp
    obtain ⟨ra, hra, rb, hrb, -⟩ := hp
    have hcr := contrib_role hfs hv hc hh g hra hrb
    obtain ⟨-, kA, tA⟩ := large_cases (by omega) hra
    obtain ⟨dB, -, tB⟩ := large_cases (by omega : 12 < (fs.getD j .G2).data.rank) hrb
    obtain ⟨-, -, sdA, prA⟩ := gon2_role_facts hfs hv hc hh g hra
    obtain ⟨-, -, sdB, prB⟩ := gon2_role_facts hfs hv hc hh g.symm hrb
    rw [← fac_gaugeOf fs hi] at sdA prA
    rw [← fac_gaugeOf fs hj] at sdB prB
    have hi' : i < (gaugeOf fs).length := hl ▸ hi
    have hj' : j < (gaugeOf fs).length := hl ▸ hj
    have hyi : yN fs i = (fs.getD i .G2).ylab := rfl
    have hci : cmN fs i = (fs.getD i .G2).cmF := rfl
    rw [hyi, hci, ← kA, hcr, dB]
    have hew := ew_le_mulH (gaugeOf fs) h
    have hfull := ew_full (hv h hh)
    suffices key : (fs.getD i .G2).sc * (ew (gaugeOf fs) h * (yN fs j + bonus fs i j)) ≤
        mulH h * (fs.getD j .G2).vdim by
      have := Nat.mul_le_mul_left (fs.getD i .G2).data.target key
      calc (fs.getD i .G2).sc * (fs.getD i .G2).data.target *
            (ew (gaugeOf fs) h * (yN fs j + bonus fs i j))
          = (fs.getD i .G2).data.target * ((fs.getD i .G2).sc *
            (ew (gaugeOf fs) h * (yN fs j + bonus fs i j))) := by ac_rfl
        _ ≤ (fs.getD i .G2).data.target * (mulH h * (fs.getD j .G2).vdim) := this
        _ = mulH h * (fs.getD i .G2).data.target * (fs.getD j .G2).vdim := by ac_rfl
    unfold yN bonus Factor.ylab Factor.sc
    rcases tA with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ <;>
      rcases tB with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩ <;>
      simp only [a1, a2, b1, b2, Bool.false_eq_true, Bool.or_false, Bool.or_true, Bool.false_or,
        or_false, or_true, false_or, if_true, if_false]
    -- SU at `i`: the hyper is complex
    · obtain ⟨e1, e2⟩ := hfull (not_pr_of_sd hi' (by rw [sdA, a3])); rw [e1, e2]; omega
    · obtain ⟨e1, e2⟩ := hfull (not_pr_of_sd hi' (by rw [sdA, a3])); rw [e1, e2]; omega
    · obtain ⟨e1, e2⟩ := hfull (not_pr_of_sd hi' (by rw [sdA, a3])); rw [e1, e2]; omega
    -- USp at `i`
    · obtain ⟨e1, e2⟩ := hfull (not_pr_of_sd hj' (by rw [sdB, b3])); rw [e1, e2]; omega
    · obtain ⟨e1, e2⟩ := hfull (not_pr_of_eq g (by rw [prA, prB, a3, b3]))
      rw [e1, e2]; omega
    · have : (fs.getD j .G2).vdim - 2 + 2 = (fs.getD j .G2).vdim := by omega
      rw [this, Nat.one_mul]; exact Nat.mul_le_mul_right _ hew
    -- SO at `i`
    · rw [Nat.add_zero, Nat.one_mul]; exact Nat.mul_le_mul_right _ hew
    · rw [Nat.add_zero, Nat.one_mul]; exact Nat.mul_le_mul_right _ hew
    · have : (fs.getD j .G2).vdim - 2 + 2 = (fs.getD j .G2).vdim := by omega
      rw [this, Nat.one_mul]; exact Nat.mul_le_mul_right _ hew
  · have hs : fsum fs.length (fun j => (if (C < (fs.getD i .G2).data.rank ∧
          C < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j
          then ew (gaugeOf fs) h else 0) * (yN fs j + bonus fs i j)) = 0 :=
      Quiver.SOUSp.fsum_zero_of_lt _ (fun j hj => by
        rw [if_neg (fun e => hex ⟨j, hj, e⟩)]; simp)
    rw [hs]; simp

open Classical in
/-- **The unified shifted balance** at a node of rank `> C ≥ 12`, in reduced labels. -/
theorem large_balance {C : Nat} (hC : 12 ≤ C) {i : Nat} (hi : i < fs.length)
    (hri : C < (fs.getD i .G2).data.rank) :
    fsum fs.length (fun j => bigA C fs c i j * yN fs j) + cpN C fs c i ≤
      2 * yN fs i + cmN fs i := by
  have hl := len_gaugeOf fs
  have hT := target_pos (hfs _ (getD_mem hi))
  have hconf := hc i (hl ▸ hi)
  rw [targetAt, fac_gaugeOf fs hi] at hconf
  have hrow : fsum fs.length (fun j => bigA C fs c i j * yN fs j) + cpN C fs c i =
      lsum (c.map fun h => fsum fs.length fun j => (if (C < (fs.getD i .G2).data.rank ∧
          C < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j
          then ew (gaugeOf fs) h else 0) * (yN fs j + bonus fs i j)) := by
    unfold cpN
    rw [← Quiver.fsum_add, ← Quiver.fsum_lsum]
    apply Quiver.fsum_congr; intro j _
    rw [← Nat.mul_add, bigA_eq, Quiver.lsum_map_mul_right]
  have hsc : 0 < (fs.getD i .G2).sc := by unfold Factor.sc; split <;> omega
  have key : (fs.getD i .G2).sc * (fs.getD i .G2).data.target *
      (fsum fs.length (fun j => bigA C fs c i j * yN fs j) + cpN C fs c i) ≤
      (fs.getD i .G2).sc * (fs.getD i .G2).data.target * (2 * yN fs i + cmN fs i) := by
    rw [hrow, lsum_map_mul_left']
    calc _ ≤ lsum (c.map fun h => ((fs.getD i .G2).sc * (2 * yN fs i + cmN fs i)) *
            contribAt (gaugeOf fs) i h) :=
          lsum_map_le c (fun h hh => share_le hfs hv hc hC hi hri hh)
      _ = (fs.getD i .G2).sc * (2 * yN fs i + cmN fs i) * (fs.getD i .G2).data.target := by
          rw [← lsum_map_mul_left', hconf]
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left key (Nat.mul_pos hsc hT)

omit hfs hv hc in
/-- The negative part of the shift is local. -/
theorem large_shift (C : Nat) (i : Nat) :
    cmN fs i ≤ cpN C fs c i ∨
      cmN fs i + 2 * Quiver.SOUSp.deg fs.length (bigA C fs c) i ≤ cpN C fs c i + 4 := by
  unfold cmN Factor.cmF
  cases hu : (fs.getD i .G2).isUSp
  · exact .inl (by simp)
  · refine .inr ?_
    have : cpN C fs c i = 2 * Quiver.SOUSp.deg fs.length (bigA C fs c) i := by
      unfold cpN Quiver.SOUSp.deg bonus
      rw [← Quiver.fsum_mul_left]
      apply Quiver.fsum_congr; intro j _
      rw [if_pos (.inl hu), Nat.mul_comm]
    rw [this]; simp; omega

end Model

/-- **[BT] §4.2–4.4 at large rank.** For every conformal content of admissible factors, each
component of the 2-gon graph on the factors of rank `> 12` is a finite or affine ADE
diagram. -/
theorem dynkin_large (fs : List Factor) (c : List SHyper) (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) :
    DynkinOrBounded 12 fs c := by
  intro a₀ ha₀ hr
  have hreach : ∀ i, Quiver.Reach (bigA 12 fs c) a₀ i → 12 < (fs.getD i .G2).data.rank := by
    intro i h
    cases h with
    | refl => exact hr
    | step _ hA => exact (bigA_pos hA).2.1
  exact Quiver.Large.component_large (y := yN fs) (cp := cpN 12 fs c) (cm := cmN fs) ha₀
    (bigA_symm 12 fs c) (bigA_supported 12 fs c) (bigA_loop 12 fs c)
    (fun i _ h => ylab_ge (hreach i h))
    (fun i hi h => large_balance hfs hv hc (Nat.le_refl _) hi (hreach i h))
    (fun i _ _ => large_shift 12 i)

/-- **Target `bt_dynkin_or_bounded`**, with `C = 12`. -/
theorem bt_dynkin_or_bounded' : ∃ C, ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    DynkinOrBounded C fs c :=
  ⟨12, dynkin_large⟩

end Semisimple
end N2
