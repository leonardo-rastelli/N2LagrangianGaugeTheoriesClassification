import N2Classification.Catalogue.SU2
import N2Classification.Semisimple.CatEff

/-!
# Completeness of the catalogue: the reduction to the plateau and sporadic pieces

**`catalogue_complete_of`**: every charge-connected conformal content of admissible factors is
in the catalogue (`InCatalogue`), *given* the two pieces that are proved elsewhere (census C7
and P6, `Targets/Catalog.lean`):

* `C7Stmt` (plateau ⇒ trunk or cycle): a generic content (`Generic`: at least two factors, no
  `F₄…E₈`, no trifundamental, no rare 2-gon) that is not in `InADE` and has a plateau of the
  effective graph is in `InCycle` or `InTrunk`;
* `P6Stmt` (the sporadic enumeration): a generic content that is not in `InADE` and has no
  plateau is in `InCycle`, `InTrunk` (the `L = 0` members) or `InSporadic`.

Proved here, from existing theorems:
* one factor ⇒ `InSingle` (`conformal_single`, `valid_single`);
* an `F₄, E₆, E₇, E₈` factor ⇒ one factor (`exceptional_connected`);
* a rare 2-gon end `(8)` of `SU(3)` or `(16)` of `SO(9)` ⇒ `Rare` (`su3_su2_connected`,
  `so9_usp6_connected`; `G₂ × SU(4)` is also an `A₂` member of `InADE`);
* a trifundamental ⇒ `InSU2World` (census C3, `su2_world`, and the local rule `su2_complete`);
* otherwise the content is in `InADE` or it is not (the tree families are defined by their
  effective graph and node equations, so this split is the whole ADE reduction).
-/

namespace N2
namespace Catalogue

open Semisimple

/-! ## The case distinctions -/

/-- Some hyper is a trifundamental `SU(2)³`. -/
def Tri (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ h ∈ c, ∃ a b d, Charged3 (gaugeOf fs) h a b d ∧ fs.getD a .G2 = .A 1 ∧
    fs.getD b .G2 = .A 1 ∧ fs.getD d .G2 = .A 1

/-- Some multi-charged hyper has the rare end `(8)` of `SU(3)` or `(16)` of `SO(9)`. -/
def RareEnd (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ h ∈ c, ∃ a < fs.length, ∃ b < fs.length, b ≠ a ∧ ¬ TrivAt (gaugeOf fs) h b ∧
    ((fs.getD a .G2 = .A 2 ∧ wAt h a = [1, 1]) ∨ (fs.getD a .G2 = .B 4 ∧ wAt h a = [0, 0, 0, 1]))

/-- A plateau of the effective graph (`CatEff.effW`): a node with two distinct neighbours of its
own clean label (CENSUS §1.2). -/
def HasPlateau (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ i < fs.length, ∃ j < fs.length, ∃ k < fs.length, j ≠ k ∧ 0 < effW fs c i j ∧
    0 < effW fs c i k ∧ Yc fs c j = Yc fs c i ∧ Yc fs c k = Yc fs c i

/-- The hypotheses of the classification. -/
structure Hyps (fs : List Factor) (c : List SHyper) : Prop where
  adm : ∀ f ∈ fs, f.Adm
  valid : ∀ h ∈ c, Valid (gaugeOf fs) h
  conf : Conformal (gaugeOf fs) c
  conn : ChargeConnected fs c

/-- The generic case left after the reductions of this file. -/
structure Generic (fs : List Factor) (c : List SHyper) : Prop extends Hyps fs c where
  two : 2 ≤ fs.length
  noExc : ∀ a < fs.length, fs.getD a .G2 ∉ [Factor.F4, .E6, .E7, .E8]
  noTri : ¬ Tri fs c
  noRare : ¬ RareEnd fs c

/-- **Census C7** (plateau ⇒ trunk; the label-`c` vertices of a plateau form a trunk path or a
cycle). -/
def C7Stmt : Prop :=
  ∀ fs c, Generic fs c → ¬ InADE fs c → HasPlateau fs c → InCycle fs c ∨ InTrunk fs c

/-- **Census P6** (the sporadic enumeration: no plateau, not Dynkin/affine-tree). -/
def P6Stmt : Prop :=
  ∀ fs c, Generic fs c → ¬ InADE fs c → ¬ HasPlateau fs c →
    InCycle fs c ∨ InTrunk fs c ∨ InSporadic fs c

/-! ## Two factors and one factor -/

theorem list_two {α : Type} {l : List α} (d : α) (h : l.length = 2) :
    l = [l.getD 0 d, l.getD 1 d] := by
  match l, h with
  | [x, y], _ => rfl

theorem hyper_two {gs : List SimpleData} {h : SHyper} (hv : Valid gs h) (hl : gs.length = 2) :
    h = ⟨[wAt h 0, wAt h 1], h.half⟩ := by
  obtain ⟨ws, half⟩ := h
  have : ws.length = 2 := hv.1.trans hl
  match ws, this with
  | [x, y], _ => rfl

theorem hyper_one {gs : List SimpleData} {h : SHyper} (hv : Valid gs h) (hl : gs.length = 1) :
    h = ofHyper ⟨wAt h 0, h.half⟩ := by
  obtain ⟨ws, half⟩ := h
  have : ws.length = 1 := hv.1.trans hl
  match ws, this with
  | [x], _ => rfl

theorem single_of {fs : List Factor} {c : List SHyper} (H : Hyps fs c) (h1 : fs.length = 1) :
    InSingle fs c := by
  have hfs : fs = [fs.getD 0 .G2] := by
    match fs, h1 with
    | [f], _ => rfl
  have hl : (gaugeOf fs).length = 1 := by rw [len_gaugeOf]; exact h1
  refine ⟨fs.getD 0 .G2, c.map fun h => ⟨wAt h 0, h.half⟩, hfs, ?_, ?_, ?_⟩
  · rw [List.map_map]
    conv => lhs; rw [← List.map_id c]
    exact List.map_congr_left fun h hh => hyper_one (H.valid h hh) hl
  · have hc := H.conf
    have e : c = (c.map fun h => (⟨wAt h 0, h.half⟩ : Hyper)).map ofHyper := by
      rw [List.map_map]
      conv => lhs; rw [← List.map_id c]
      exact List.map_congr_left fun h hh => hyper_one (H.valid h hh) hl
    rw [e, hfs] at hc
    exact (conformal_single _ _).mp hc
  · intro x hx
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
    have := H.valid h hh
    rw [hyper_one this hl, hfs] at this
    exact (valid_single _ _).mp this

/-! ## The rare theories -/

theorem rare_of {fs : List Factor} {c : List SHyper} (H : Hyps fs c) (hR : RareEnd fs c) :
    Rare fs c := by
  obtain ⟨h₀, hh, a, ha, b, hb, hab, hnt, hr⟩ := hR
  have hl := len_gaugeOf fs
  rcases hr with ⟨hA, hw⟩ | ⟨hB, hw⟩
  · obtain ⟨h2, hfb, hwb, hhalf, hp⟩ :=
      su3_su2_connected H.adm H.valid H.conf H.conn hh ha hb hab hA hw hnt
    have hfs := list_two Factor.G2 h2
    have e := hyper_two (H.valid h₀ hh) (hl.trans h2)
    have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨([.A 2, .A 1], [⟨[[1, 1], [1]], true⟩]), by simp [rareList], ?_, ?_⟩
      · rw [hfs, hA, hfb]
      · rw [e, hw, hwb, hhalf] at hp; exact hp
    · refine ⟨([.A 1, .A 2], [⟨[[1], [1, 1]], true⟩]), by simp [rareList], ?_, ?_⟩
      · rw [hfs, hA, hfb]
      · rw [e, hw, hwb, hhalf] at hp; exact hp
  · obtain ⟨h2, hfb, hhalf, hwb, h₁, hp, hh₁, hw₁, ht₁⟩ :=
      so9_usp6_connected H.adm H.valid H.conf H.conn hh ha hb hab hB hw hnt
    have hfs := list_two Factor.G2 h2
    have e := hyper_two (H.valid h₀ hh) (hl.trans h2)
    have e₁ := hyper_two (H.valid h₁ (hp.mem_iff.mpr (by simp))) (hl.trans h2)
    have hz : wAt h₁ b = [0, 0, 0] := by
      unfold TrivAt at ht₁; rw [ht₁, fac_gaugeOf fs hb, hfb]; decide
    have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨([.B 4, .C 3], [⟨[[0, 0, 0, 1], [1, 0, 0]], true⟩,
        ⟨[[1, 0, 0, 0], [0, 0, 0]], false⟩]), by simp [rareList], ?_, ?_⟩
      · rw [hfs, hB, hfb]
      · rw [e, e₁, hw, hwb, hhalf, hw₁, hz, hh₁] at hp; exact hp
    · refine ⟨([.C 3, .B 4], [⟨[[1, 0, 0], [0, 0, 0, 1]], true⟩,
        ⟨[[0, 0, 0], [1, 0, 0, 0]], false⟩]), by simp [rareList], ?_, ?_⟩
      · rw [hfs, hB, hfb]
      · rw [e, e₁, hw, hwb, hhalf, hw₁, hz, hh₁] at hp; exact hp

/-! ## The assembly -/

/-- **Completeness of the catalogue, given census C7 and P6.** -/
theorem catalogue_complete_of (hC7 : C7Stmt) (hP6 : P6Stmt) {fs : List Factor}
    {c : List SHyper} (H : Hyps fs c) (hpos : 0 < fs.length) : InCatalogue fs c := by
  by_cases h1 : fs.length = 1
  · exact .inl (single_of H h1)
  by_cases hE : ∃ a < fs.length, fs.getD a .G2 ∈ [Factor.F4, .E6, .E7, .E8]
  · obtain ⟨a, ha, hE⟩ := hE
    exact absurd (exceptional_connected H.adm H.valid H.conf H.conn ha hE) h1
  by_cases hR : RareEnd fs c
  · exact .inr (.inl (rare_of H hR))
  by_cases hT : Tri fs c
  · obtain ⟨h₀, hh, a, b, d, g, hA, hB, hD⟩ := hT
    exact .inr (.inr (.inl (tri_su2World H.adm H.valid H.conf H.conn hh g hA hB hD)))
  by_cases hA : InADE fs c
  · exact .inr (.inr (.inr (.inr (.inl hA))))
  have G : Generic fs c := ⟨H, by omega, fun a ha hm => hE ⟨a, ha, hm⟩, hT, hR⟩
  by_cases hP : HasPlateau fs c
  · rcases hC7 fs c G hA hP with h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · rcases hP6 fs c G hA hP with h | h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

end Catalogue
end N2
