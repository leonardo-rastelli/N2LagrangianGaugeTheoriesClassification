import N2Classification.Higgsless.Defs
import N2Classification.Classical
import N2Classification.Exceptional
import N2Classification.Families.SU
import N2Classification.Families.USp
import N2Classification.Families.SOodd
import N2Classification.Families.SOeven
import N2Classification.Catalogue.Defs
import N2Classification.Semisimple.SUFinal

/-!
# Flavor-free theories with one simple gauge factor

A flavor-free one-factor content has distinct half-hypers, so the multiplicity of every
canonical irrep `u` is `≤ 1`, and `0` unless `u` is pseudoreal (`mult_ff`). Filtering the
solution lists of the Phase 1 certificates (`ffSols`) and the Phase 2 families leaves exactly
`USp(4)` (`C 2`, or `B 2 = SO(5)`) with `½ 16` (`ff_single`).

Generated in part by hand from the list of certificates (`Classical/`, `Exceptional.lean`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

theorem canon_self {g : SimpleData} {w : List Nat} (h : g.pseudoreal w = true) : g.canon w = w := by
  apply canon_of_selfDual
  simp only [SimpleData.pseudoreal, Bool.and_eq_true] at h
  simpa [SimpleData.selfDual] using h.1

/-- **Multiplicities in a flavor-free one-factor content.** -/
theorem mult_ff (g : SimpleData) {c : List Hyper} (hv : ∀ h ∈ c, g.HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (u : List Nat) :
    g.mult c u ≤ (if g.pseudoreal u then 1 else 0) := by
  unfold SimpleData.mult
  have term : ∀ h ∈ c, (if g.canon h.w = u then g.units h else 0) = if h.w = u then 1 else 0 := by
    intro h hm
    have hp := (hv h hm).2.2 (hh h hm)
    rw [canon_self hp]
    unfold SimpleData.units; rw [hh h hm]; rfl
  rw [lsum_map_congr term]
  clear term
  induction c with
  | nil => simp [lsum]
  | cons x xs ih =>
    simp only [List.map_cons, lsum]
    have ih' := ih (fun h hm => hv h (List.mem_cons_of_mem _ hm))
      (fun h hm => hh h (List.mem_cons_of_mem _ hm)) (List.nodup_cons.mp hnd).2
    by_cases hx : x.w = u
    · subst hx
      have hp := (hv x (List.mem_cons_self ..)).2.2 (hh x (List.mem_cons_self ..))
      rw [if_pos rfl, if_pos hp]
      have : lsum (xs.map fun h => if h.w = x.w then 1 else 0) = 0 := by
        apply lsum_zero_of
        intro y hy
        rw [if_neg]
        intro hyx
        apply (List.nodup_cons.mp hnd).1
        have : y = x := by
          obtain ⟨yw, yh⟩ := y; obtain ⟨xw, xh⟩ := x
          simp only at hyx
          have e1 := hh ⟨yw, yh⟩ (List.mem_cons_of_mem _ hy)
          have e2 := hh ⟨xw, xh⟩ (List.mem_cons_self ..)
          simp only at e1 e2; subst hyx; rw [e1, e2]
        rw [← this]; exact hy
      rw [this]; omega
    · rw [if_neg hx, Nat.zero_add]; exact ih'

/-- The solutions of a certificate compatible with a flavor-free content. -/
def ffSols (g : SimpleData) (C : Certificate) : List (List Nat) :=
  C.sols.filter fun m =>
    (List.zipWith (fun k u => decide (k ≤ if g.pseudoreal u then 1 else 0)) m C.adm).all id

theorem zip_ok (g : SimpleData) (f : List Nat → Nat)
    (hb : ∀ u, f u ≤ if g.pseudoreal u then 1 else 0) :
    ∀ l : List (List Nat),
      (List.zipWith (fun k u => decide (k ≤ if g.pseudoreal u then 1 else 0)) (l.map f) l).all id
        = true
  | [] => rfl
  | u :: l => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.all_cons, id, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hb u, zip_ok g f hb l⟩

theorem ff_mem {g : SimpleData} {C : Certificate} {c : List Hyper}
    (hv : ∀ h ∈ c, g.HyperValid h) (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup)
    (hm : C.adm.map (g.mult c) ∈ C.sols) : C.adm.map (g.mult c) ∈ ffSols g C :=
  List.mem_filter.mpr ⟨hm, zip_ok g _ (mult_ff g hv hh hnd) C.adm⟩

/-- A certificate with no flavor-free solution excludes flavor-free contents. -/
theorem ff_none {g : SimpleData} {C : Certificate}
    (hcls : ∀ c : List Hyper, (∀ h ∈ c, g.HyperValid h) →
      (g.Conformal c ↔ (∀ h ∈ c, h.w ∈ C.irreps) ∧ C.adm.map (g.mult c) ∈ C.sols))
    (h0 : ffSols g C = []) {c : List Hyper} (hv : ∀ h ∈ c, g.HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : g.Conformal c) : False := by
  have := ff_mem hv hh hnd ((hcls c hv).mp hc).2
  rw [h0] at this; simp at this

theorem ffSols_A1 : ffSols (A 1) certA1 = [] := by decide +kernel
theorem ffSols_A2 : ffSols (A 2) certA2 = [] := by decide +kernel
theorem ffSols_A3 : ffSols (A 3) certA3 = [] := by decide +kernel
theorem ffSols_A4 : ffSols (A 4) certA4 = [] := by decide +kernel
theorem ffSols_A5 : ffSols (A 5) certA5 = [] := by decide +kernel
theorem ffSols_A6 : ffSols (A 6) certA6 = [] := by decide +kernel
theorem ffSols_A7 : ffSols (A 7) certA7 = [] := by decide +kernel
theorem ffSols_A8 : ffSols (A 8) certA8 = [] := by decide +kernel
theorem ffSols_A9 : ffSols (A 9) certA9 = [] := by decide +kernel
theorem ffSols_A10 : ffSols (A 10) certA10 = [] := by decide +kernel
theorem ffSols_A11 : ffSols (A 11) certA11 = [] := by decide +kernel
theorem ffSols_A12 : ffSols (A 12) certA12 = [] := by decide +kernel
theorem ffSols_B3 : ffSols (B 3) certB3 = [] := by decide +kernel
theorem ffSols_B4 : ffSols (B 4) certB4 = [] := by decide +kernel
theorem ffSols_B5 : ffSols (B 5) certB5 = [] := by decide +kernel
theorem ffSols_B6 : ffSols (B 6) certB6 = [] := by decide +kernel
theorem ffSols_B7 : ffSols (B 7) certB7 = [] := by decide +kernel
theorem ffSols_B8 : ffSols (B 8) certB8 = [] := by decide +kernel
theorem ffSols_B9 : ffSols (B 9) certB9 = [] := by decide +kernel
theorem ffSols_B10 : ffSols (B 10) certB10 = [] := by decide +kernel
theorem ffSols_C3 : ffSols (C 3) certC3 = [] := by decide +kernel
theorem ffSols_C4 : ffSols (C 4) certC4 = [] := by decide +kernel
theorem ffSols_C5 : ffSols (C 5) certC5 = [] := by decide +kernel
theorem ffSols_C6 : ffSols (C 6) certC6 = [] := by decide +kernel
theorem ffSols_C7 : ffSols (C 7) certC7 = [] := by decide +kernel
theorem ffSols_C8 : ffSols (C 8) certC8 = [] := by decide +kernel
theorem ffSols_C9 : ffSols (C 9) certC9 = [] := by decide +kernel
theorem ffSols_C10 : ffSols (C 10) certC10 = [] := by decide +kernel
theorem ffSols_D4 : ffSols (D 4) certD4 = [] := by decide +kernel
theorem ffSols_D5 : ffSols (D 5) certD5 = [] := by decide +kernel
theorem ffSols_D6 : ffSols (D 6) certD6 = [] := by decide +kernel
theorem ffSols_D7 : ffSols (D 7) certD7 = [] := by decide +kernel
theorem ffSols_D8 : ffSols (D 8) certD8 = [] := by decide +kernel
theorem ffSols_D9 : ffSols (D 9) certD9 = [] := by decide +kernel
theorem ffSols_D10 : ffSols (D 10) certD10 = [] := by decide +kernel
theorem ffSols_G2 : ffSols G2 certG2 = [] := by decide +kernel
theorem ffSols_F4 : ffSols F4 certF4 = [] := by decide +kernel
theorem ffSols_E6 : ffSols E6 certE6 = [] := by decide +kernel
theorem ffSols_E7 : ffSols E7 certE7 = [] := by decide +kernel
theorem ffSols_E8 : ffSols E8 certE8 = [] := by decide +kernel
theorem ffSols_C2 : ffSols (C 2) certC2 = [[0, 0, 1, 0]] := by decide +kernel
theorem ffSols_B2 : ffSols (B 2) certB2 = [[0, 0, 0, 1]] := by decide +kernel

theorem le_mult {g : SimpleData} {c : List Hyper} {x : Hyper} (hx : x ∈ c) (hh : x.half = true)
    (hp : g.pseudoreal x.w = true) : 1 ≤ g.mult c x.w := by
  unfold SimpleData.mult
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
  rw [List.map_append, lsum_append, List.map_cons]
  simp only [lsum, canon_self hp, if_true, SimpleData.units, hh]; omega

theorem eq_singleton {α : Type} {l : List α} {a : α} (hnd : l.Nodup) (hall : ∀ x ∈ l, x = a)
    (hne : l ≠ []) : l = [a] := by
  match l, hnd, hall, hne with
  | [x], _, hall, _ => rw [hall x (by simp)]
  | x :: y :: l, hnd, hall, _ =>
    rw [hall x (by simp), hall y (by simp)] at hnd; simp at hnd

/-- The `½ 16` of `USp(4)`. -/
def h16 : Hyper := ⟨[1, 1], true⟩

theorem single_of_mults {g : SimpleData} {c : List Hyper} {adm : List (List Nat)}
    (hv : ∀ h ∈ c, g.HyperValid h) (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup)
    (hw : ∀ h ∈ c, h.w ∈ adm) (h0 : ∀ u ∈ adm, u ≠ [1, 1] → g.mult c u = 0)
    (h1 : g.mult c [1, 1] = 1) : c = [h16] := by
  have hall : ∀ x ∈ c, x = h16 := by
    intro x hx
    have hp := (hv x hx).2.2 (hh x hx)
    have hm := le_mult hx (hh x hx) hp
    by_cases e : x.w = [1, 1]
    · obtain ⟨w, b⟩ := x; simp only at e hh; subst e
      have := hh _ hx; simp only at this; subst this; rfl
    · rw [h0 _ (hw x hx) e] at hm; omega
  refine eq_singleton hnd hall ?_
  intro hc; rw [hc] at h1; simp [SimpleData.mult, lsum] at h1

theorem single_C2 {c : List Hyper} (hv : ∀ h ∈ c, (C 2).HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : (C 2).Conformal c) :
    c.map ofHyper = [⟨[[1, 1]], true⟩] := by
  obtain ⟨hirr, hm⟩ := (classification_C2 c hv).mp hc
  have := ff_mem hv hh hnd hm
  rw [ffSols_C2] at this
  simp only [List.mem_singleton] at this
  have ha : certC2.adm = [[0, 1], [1, 0], [1, 1], [2, 0]] := rfl
  rw [ha] at this
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
  obtain ⟨e1, e2, e3, e4, -⟩ := this
  have hc1 := single_of_mults (adm := [[0, 1], [1, 0], [1, 1], [2, 0]]) hv hh hnd
    (fun h hm => by have := hirr h hm; exact this)
    (fun u hu hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact absurd rfl hne
      · exact e4) e3
  rw [hc1]; rfl

theorem single_B2 {c : List Hyper} (hv : ∀ h ∈ c, (B 2).HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : (B 2).Conformal c) :
    c.map ofHyper = [⟨[[1, 1]], true⟩] := by
  obtain ⟨hirr, hm⟩ := (classification_B2 c hv).mp hc
  have := ff_mem hv hh hnd hm
  rw [ffSols_B2] at this
  simp only [List.mem_singleton] at this
  have ha : certB2.adm = [[0, 1], [0, 2], [1, 0], [1, 1]] := rfl
  rw [ha] at this
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
  obtain ⟨e1, e2, e3, e4, -⟩ := this
  have hc1 := single_of_mults (adm := [[0, 1], [0, 2], [1, 0], [1, 1]]) hv hh hnd
    (fun h hm => by have := hirr h hm; exact this)
    (fun u hu hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
      · exact absurd rfl hne) e4
  rw [hc1]; rfl

theorem mult_zero {g : SimpleData} {c : List Hyper} (hv : ∀ h ∈ c, g.HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) {u : List Nat} (hu : g.pseudoreal u = false) :
    g.mult c u = 0 := by
  have := mult_ff g hv hh hnd u; rw [hu] at this; simpa using this

theorem w1_single (n p x : Nat) : single n p x = w1 n p x := by rw [single_eq_wv]; rfl

theorem ff_large_A (n : Nat) {c : List Hyper} (hv : ∀ h ∈ c, (A (n + 13)).HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : (A (n + 13)).Conformal c) : False := by
  obtain ⟨_, hm⟩ := (classification_SU_of (n + 13) (by omega) c hv).mp hc
  have hm' : [suFund (n + 9 + 4), suAsym (n + 9 + 4), suSym (n + 9 + 4), suAdj (n + 9 + 4)].map
      ((A (n + 9 + 4)).mult c) ∈ [[2 * (n + 13 + 1), 0, 0, 0], [n + 13 + 3, 1, 0, 0], [4, 2, 0, 0],
        [n + 13 - 1, 0, 1, 0], [0, 1, 1, 0], [0, 0, 0, 1]] := hm
  have hv' : ∀ h ∈ c, (A (n + 9 + 4)).HyperValid h := hv
  rw [suAdm_eq] at hm'
  simp only [List.map_cons, List.map_nil,
    mult_zero hv' hh hnd (pseudoreal_last (n + 9) 1 (by omega)),
    mult_zero hv' hh hnd (pseudoreal_penult (n + 9)),
    mult_zero hv' hh hnd (pseudoreal_last (n + 9) 2 (by omega)),
    mult_zero hv' hh hnd (pseudoreal_adj (n + 9))] at hm'
  simp at hm' <;> omega

theorem ff_large_C (n : Nat) {c : List Hyper} (hv : ∀ h ∈ c, (C (n + 11)).HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : (C (n + 11)).Conformal c) : False := by
  obtain ⟨_, hm⟩ := (classification_USp_of (n + 11) (by omega) c hv).mp hc
  have hm' : [w1 (n + 8 + 3) 0 1, w1 (n + 8 + 3) 1 1, w1 (n + 8 + 3) 0 2].map
      ((C (n + 8 + 3)).mult c) ∈ [[4 * (n + 11) + 4, 0, 0], [8, 1, 0], [0, 0, 1]] := by
    rw [← ω_eq_w1, ← ω_eq_w1, ← w1_single]; exact hm
  have hv' : ∀ h ∈ c, (C (n + 8 + 3)).HyperValid h := hv
  have b0 := mult_ff _ hv' hh hnd (w1 (n + 8 + 3) 0 1)
  simp only [List.map_cons, List.map_nil,
    mult_zero hv' hh hnd (pseudoreal_asymC (n + 8)),
    mult_zero hv' hh hnd (pseudoreal_adjC (n + 8))] at hm'
  split at b0 <;> simp at hm' <;> omega

theorem ff_large_B (n : Nat) {c : List Hyper} (hv : ∀ h ∈ c, (B (n + 11)).HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : (B (n + 11)).Conformal c) : False := by
  obtain ⟨_, hm⟩ := (classification_SOodd_of (n + 11) (by omega) c hv).mp hc
  have hm' : [w1 (n + 7 + 4) 0 1, w1 (n + 7 + 4) 1 1].map ((B (n + 7 + 4)).mult c) ∈
      [[2 * (n + 11) - 1, 0], [0, 1]] := by
    rw [← ω_eq_w1, ← ω_eq_w1]; exact hm
  have hv' : ∀ h ∈ c, (B (n + 7 + 4)).HyperValid h := hv
  simp only [List.map_cons, List.map_nil,
    mult_zero hv' hh hnd (pseudoreal_B (n + 7) 0 1 (by omega) (by omega)),
    mult_zero hv' hh hnd (pseudoreal_B (n + 7) 1 1 (by omega) (by omega))] at hm'
  simp at hm' <;> omega

theorem ff_large_D (n : Nat) {c : List Hyper} (hv : ∀ h ∈ c, (D (n + 11)).HyperValid h)
    (hh : ∀ h ∈ c, h.half = true) (hnd : c.Nodup) (hc : (D (n + 11)).Conformal c) : False := by
  obtain ⟨_, hm⟩ := (classification_SOeven_of (n + 11) (by omega) c hv).mp hc
  have hm' : [w1 (n + 6 + 5) 0 1, w1 (n + 6 + 5) 1 1].map ((D (n + 6 + 5)).mult c) ∈
      [[2 * (n + 11) - 2, 0], [0, 1]] := by
    rw [← ω_eq_w1, ← ω_eq_w1]; exact hm
  have hv' : ∀ h ∈ c, (D (n + 6 + 5)).HyperValid h := hv
  simp only [List.map_cons, List.map_nil,
    mult_zero hv' hh hnd (pseudoreal_D (n + 6) 0 1 (by omega) (by omega)),
    mult_zero hv' hh hnd (pseudoreal_D (n + 6) 1 1 (by omega) (by omega))] at hm'
  simp at hm' <;> omega

/-- **The flavor-free one-factor theories**: `USp(4) = SO(5)` with `½ 16`. -/
def FFSingle (fs : List Factor) (c : List SHyper) : Prop :=
  (fs = [.C 2] ∨ fs = [.B 2]) ∧ c = [⟨[[1, 1]], true⟩]

theorem FFSingle.inSingle {fs : List Factor} {c : List SHyper} (h : FFSingle fs c) :
    InSingle fs c := by
  obtain ⟨hf | hf, rfl⟩ := h <;> subst hf
  · refine ⟨.C 2, [h16], rfl, rfl, ?_, ?_⟩
    · unfold SimpleData.Conformal; decide +kernel
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      unfold SimpleData.HyperValid; decide +kernel
  · refine ⟨.B 2, [h16], rfl, rfl, ?_, ?_⟩
    · unfold SimpleData.Conformal; decide +kernel
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      unfold SimpleData.HyperValid; decide +kernel

theorem ff_single_A (n : Nat) (hA : (Factor.A n).Adm) {cs : List Hyper}
    (hv : ∀ x ∈ cs, (Factor.A n).data.HyperValid x) (hh : ∀ x ∈ cs, x.half = true)
    (hnd : cs.Nodup) (hc : (Factor.A n).data.Conformal cs) :
    FFSingle [Factor.A n] (cs.map ofHyper) := by
  by_cases e0 : n = 0
  · subst e0; exact absurd hA (by simp [Factor.Adm])
  by_cases e1 : n = 1
  · subst e1; exact (ff_none classification_A1 ffSols_A1 hv hh hnd hc).elim
  by_cases e2 : n = 2
  · subst e2; exact (ff_none classification_A2 ffSols_A2 hv hh hnd hc).elim
  by_cases e3 : n = 3
  · subst e3; exact (ff_none classification_A3 ffSols_A3 hv hh hnd hc).elim
  by_cases e4 : n = 4
  · subst e4; exact (ff_none classification_A4 ffSols_A4 hv hh hnd hc).elim
  by_cases e5 : n = 5
  · subst e5; exact (ff_none classification_A5 ffSols_A5 hv hh hnd hc).elim
  by_cases e6 : n = 6
  · subst e6; exact (ff_none classification_A6 ffSols_A6 hv hh hnd hc).elim
  by_cases e7 : n = 7
  · subst e7; exact (ff_none classification_A7 ffSols_A7 hv hh hnd hc).elim
  by_cases e8 : n = 8
  · subst e8; exact (ff_none classification_A8 ffSols_A8 hv hh hnd hc).elim
  by_cases e9 : n = 9
  · subst e9; exact (ff_none classification_A9 ffSols_A9 hv hh hnd hc).elim
  by_cases e10 : n = 10
  · subst e10; exact (ff_none classification_A10 ffSols_A10 hv hh hnd hc).elim
  by_cases e11 : n = 11
  · subst e11; exact (ff_none classification_A11 ffSols_A11 hv hh hnd hc).elim
  by_cases e12 : n = 12
  · subst e12; exact (ff_none classification_A12 ffSols_A12 hv hh hnd hc).elim
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  exact (ff_large_A n hv hh hnd hc).elim

theorem ff_single_B (n : Nat) (hA : (Factor.B n).Adm) {cs : List Hyper}
    (hv : ∀ x ∈ cs, (Factor.B n).data.HyperValid x) (hh : ∀ x ∈ cs, x.half = true)
    (hnd : cs.Nodup) (hc : (Factor.B n).data.Conformal cs) :
    FFSingle [Factor.B n] (cs.map ofHyper) := by
  by_cases e0 : n = 0
  · subst e0; exact absurd hA (by simp [Factor.Adm])
  by_cases e1 : n = 1
  · subst e1; exact absurd hA (by simp [Factor.Adm])
  by_cases e2 : n = 2
  · subst e2; exact ⟨Or.inr rfl, single_B2 hv hh hnd hc⟩
  by_cases e3 : n = 3
  · subst e3; exact (ff_none classification_B3 ffSols_B3 hv hh hnd hc).elim
  by_cases e4 : n = 4
  · subst e4; exact (ff_none classification_B4 ffSols_B4 hv hh hnd hc).elim
  by_cases e5 : n = 5
  · subst e5; exact (ff_none classification_B5 ffSols_B5 hv hh hnd hc).elim
  by_cases e6 : n = 6
  · subst e6; exact (ff_none classification_B6 ffSols_B6 hv hh hnd hc).elim
  by_cases e7 : n = 7
  · subst e7; exact (ff_none classification_B7 ffSols_B7 hv hh hnd hc).elim
  by_cases e8 : n = 8
  · subst e8; exact (ff_none classification_B8 ffSols_B8 hv hh hnd hc).elim
  by_cases e9 : n = 9
  · subst e9; exact (ff_none classification_B9 ffSols_B9 hv hh hnd hc).elim
  by_cases e10 : n = 10
  · subst e10; exact (ff_none classification_B10 ffSols_B10 hv hh hnd hc).elim
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  exact (ff_large_B n hv hh hnd hc).elim

theorem ff_single_C (n : Nat) (hA : (Factor.C n).Adm) {cs : List Hyper}
    (hv : ∀ x ∈ cs, (Factor.C n).data.HyperValid x) (hh : ∀ x ∈ cs, x.half = true)
    (hnd : cs.Nodup) (hc : (Factor.C n).data.Conformal cs) :
    FFSingle [Factor.C n] (cs.map ofHyper) := by
  by_cases e0 : n = 0
  · subst e0; exact absurd hA (by simp [Factor.Adm])
  by_cases e1 : n = 1
  · subst e1; exact absurd hA (by simp [Factor.Adm])
  by_cases e2 : n = 2
  · subst e2; exact ⟨Or.inl rfl, single_C2 hv hh hnd hc⟩
  by_cases e3 : n = 3
  · subst e3; exact (ff_none classification_C3 ffSols_C3 hv hh hnd hc).elim
  by_cases e4 : n = 4
  · subst e4; exact (ff_none classification_C4 ffSols_C4 hv hh hnd hc).elim
  by_cases e5 : n = 5
  · subst e5; exact (ff_none classification_C5 ffSols_C5 hv hh hnd hc).elim
  by_cases e6 : n = 6
  · subst e6; exact (ff_none classification_C6 ffSols_C6 hv hh hnd hc).elim
  by_cases e7 : n = 7
  · subst e7; exact (ff_none classification_C7 ffSols_C7 hv hh hnd hc).elim
  by_cases e8 : n = 8
  · subst e8; exact (ff_none classification_C8 ffSols_C8 hv hh hnd hc).elim
  by_cases e9 : n = 9
  · subst e9; exact (ff_none classification_C9 ffSols_C9 hv hh hnd hc).elim
  by_cases e10 : n = 10
  · subst e10; exact (ff_none classification_C10 ffSols_C10 hv hh hnd hc).elim
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  exact (ff_large_C n hv hh hnd hc).elim

theorem ff_single_D (n : Nat) (hA : (Factor.D n).Adm) {cs : List Hyper}
    (hv : ∀ x ∈ cs, (Factor.D n).data.HyperValid x) (hh : ∀ x ∈ cs, x.half = true)
    (hnd : cs.Nodup) (hc : (Factor.D n).data.Conformal cs) :
    FFSingle [Factor.D n] (cs.map ofHyper) := by
  by_cases e0 : n = 0
  · subst e0; exact absurd hA (by simp [Factor.Adm])
  by_cases e1 : n = 1
  · subst e1; exact absurd hA (by simp [Factor.Adm])
  by_cases e2 : n = 2
  · subst e2; exact absurd hA (by simp [Factor.Adm])
  by_cases e3 : n = 3
  · subst e3; exact absurd hA (by simp [Factor.Adm])
  by_cases e4 : n = 4
  · subst e4; exact (ff_none classification_D4 ffSols_D4 hv hh hnd hc).elim
  by_cases e5 : n = 5
  · subst e5; exact (ff_none classification_D5 ffSols_D5 hv hh hnd hc).elim
  by_cases e6 : n = 6
  · subst e6; exact (ff_none classification_D6 ffSols_D6 hv hh hnd hc).elim
  by_cases e7 : n = 7
  · subst e7; exact (ff_none classification_D7 ffSols_D7 hv hh hnd hc).elim
  by_cases e8 : n = 8
  · subst e8; exact (ff_none classification_D8 ffSols_D8 hv hh hnd hc).elim
  by_cases e9 : n = 9
  · subst e9; exact (ff_none classification_D9 ffSols_D9 hv hh hnd hc).elim
  by_cases e10 : n = 10
  · subst e10; exact (ff_none classification_D10 ffSols_D10 hv hh hnd hc).elim
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  exact (ff_large_D n hv hh hnd hc).elim

theorem ff_single_exc (f : Factor) (hf : f = .G2 ∨ f = .F4 ∨ f = .E6 ∨ f = .E7 ∨ f = .E8)
    {cs : List Hyper} (hv : ∀ x ∈ cs, f.data.HyperValid x) (hh : ∀ x ∈ cs, x.half = true)
    (hnd : cs.Nodup) (hc : f.data.Conformal cs) : False := by
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (ff_none classification_G2 ffSols_G2 hv hh hnd hc).elim
  · exact (ff_none classification_F4 ffSols_F4 hv hh hnd hc).elim
  · exact (ff_none classification_E6 ffSols_E6 hv hh hnd hc).elim
  · exact (ff_none classification_E7 ffSols_E7 hv hh hnd hc).elim
  · exact (ff_none classification_E8 ffSols_E8 hv hh hnd hc).elim

/-- **Classification of flavor-free one-factor theories.** -/
theorem ff_single {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (h : InSingle fs c) (hff : FlavorFree fs c) : FFSingle fs c := by
  obtain ⟨f, cs, rfl, rfl, hc, hv⟩ := h
  have hh : ∀ x ∈ cs, x.half = true := fun x hx => by
    have := hff.1 (ofHyper x) (List.mem_map_of_mem hx); simpa [ofHyper] using this
  have hnd : cs.Nodup := by
    have := hff.2; unfold List.Nodup at this ⊢; rw [List.pairwise_map] at this
    exact this.imp fun hne e => hne (congrArg ofHyper e)
  have hA := hfs f (List.mem_singleton_self _)
  cases f with
  | A n => exact ff_single_A n hA hv hh hnd hc
  | B n => exact ff_single_B n hA hv hh hnd hc
  | C n => exact ff_single_C n hA hv hh hnd hc
  | D n => exact ff_single_D n hA hv hh hnd hc
  | G2 => exact (ff_single_exc _ (Or.inl rfl) hv hh hnd hc).elim
  | F4 => exact (ff_single_exc _ (Or.inr (Or.inl rfl)) hv hh hnd hc).elim
  | E6 => exact (ff_single_exc _ (Or.inr (Or.inr (Or.inl rfl))) hv hh hnd hc).elim
  | E7 => exact (ff_single_exc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hv hh hnd hc).elim
  | E8 => exact (ff_single_exc _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hv hh hnd hc).elim

end Higgsless
end N2
