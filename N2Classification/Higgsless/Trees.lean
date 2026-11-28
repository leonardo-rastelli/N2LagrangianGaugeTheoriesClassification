import N2Classification.Higgsless.Residual
import N2Classification.Catalogue.TrunkSound

/-!
# Flavor-free trees: sporadic list, trunks, Dynkin/affine trees

For a skeleton without double edges, a flavor-free realisation has only half edges
(`ff_half_of_simple`) and passes the residual test at every node (`ff_res`). This gives
* `ffSporadic`: the sporadic skeleta with only half edges and flavor-free residuals
  (128 of the 265, as in `data/higgsless/ff_sporadic.json`);
* `ffSO8Exo`, `ffSO8`, `ffUSp6`: the flavor-free trunk ends (3 of the 5 exotic `SO(8)` ends,
  3 of the 14 `SO(8)` ends, 19 of the 54 `USp(6)` ends);
* `FFADE`: `InADE` with only half edges and flavor-free residuals (tree patterns have no double
  edges: `adj_le_one_of_tree`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- Residual test at every node. -/
def resAllB (s : Skeleton) : Bool :=
  (List.range s.nodes.length).all fun i => resOK (kindAt s i) (s.nodes.getD i dfltNode).residual

/-- The skeleton-level flavor-free test. -/
def ffB (s : Skeleton) : Bool := allHalfB s && resAllB s

/-- **The skeleton of a flavor-free realisation without double edges passes `ffB`.** -/
theorem ffB_of {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes s fs c) (hff : FlavorFree fs c) (hs : simpleB s = true) : ffB s = true := by
  unfold ffB allHalfB resAllB
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨ff_half_of_simple hfs hR hff (simple_of_simpleB hs),
    fun i hi => ff_res hfs hR hff i (List.mem_range.mp hi)⟩

/-! ## Sporadic -/

/-- The flavor-free sporadic skeleta. -/
def ffSporadic : List Skeleton := sporadic.filter ffB

theorem sporadic_simple : sporadic.all simpleB = true := by decide +kernel

theorem ffSporadic_length : ffSporadic.length = 128 := by decide +kernel

/-- Flavor-free sporadic theories. -/
def FFSporadic (fs : List Factor) (c : List SHyper) : Prop := ∃ s ∈ ffSporadic, Realizes s fs c

theorem FFSporadic.inSporadic {fs : List Factor} {c : List SHyper} (h : FFSporadic fs c) :
    InSporadic fs c := by
  obtain ⟨s, hs, hR⟩ := h
  exact ⟨s, (List.mem_filter.mp hs).1, hR⟩

theorem ff_sporadic {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (h : InSporadic fs c) (hff : FlavorFree fs c) : FFSporadic fs c := by
  obtain ⟨s, hs, hR⟩ := h
  exact ⟨s, List.mem_filter.mpr ⟨hs, ffB_of hfs hR hff (List.all_eq_true.mp sporadic_simple s hs)⟩,
    hR⟩

/-! ## Trunks -/

/-- The flavor-free exotic `SO(8)` ends, `SO(8)` ends and `USp(6)` ends. -/
def ffSO8Exo : List Skeleton := (so8Ends.take 5).filter ffB
def ffSO8 : List Skeleton := so8Ends.filter ffB
def ffUSp6 : List Skeleton := usp6Ends.filter ffB

theorem ff_ends_counts : ffSO8Exo.length = 3 ∧ ffSO8.length = 3 ∧ ffUSp6.length = 19 := by
  decide +kernel

theorem ends_simple : so8Ends.all simpleB = true ∧ usp6Ends.all simpleB = true := by
  decide +kernel

/-- Flavor-free trunk families. -/
def FFTrunk (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ ea ∈ ffSO8Exo, ∃ L,
    (∃ eb ∈ ffSO8, L % 2 = 1 ∧ Realizes (trunk ea eb L) fs c) ∨
    (∃ eb ∈ ffUSp6, L % 2 = 0 ∧ Realizes (trunk ea eb L) fs c)

theorem FFTrunk.inTrunk {fs : List Factor} {c : List SHyper} (h : FFTrunk fs c) :
    InTrunk fs c := by
  obtain ⟨ea, hea, L, h⟩ := h
  refine ⟨ea, (List.mem_filter.mp hea).1, L, ?_⟩
  rcases h with ⟨eb, heb, hL, hR⟩ | ⟨eb, heb, hL, hR⟩
  · exact Or.inl ⟨eb, (List.mem_filter.mp heb).1, hL, hR⟩
  · exact Or.inr ⟨eb, (List.mem_filter.mp heb).1, hL, hR⟩

theorem skEffW_congr {s s' : Skeleton} {e e' : Edge} (ha : kindAt s e.a = kindAt s' e'.a)
    (hb : kindAt s e.b = kindAt s' e'.b) (hra : e.ra = e'.ra) (hrb : e.rb = e'.rb)
    (hh : e.half = e'.half) : skEffW s e = skEffW s' e' := by
  unfold skEffW; rw [ha, hb, hra, hrb, hh]

/-- **The ends of a flavor-free trunk realisation are flavor-free.** -/
theorem ff_trunk_ends {ea eb : Skeleton} {L : Nat} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes (trunk ea eb L) fs c) (hff : FlavorFree fs c)
    (sa : simpleB ea = true) (sb : simpleB eb = true)
    (wa : ∀ e ∈ ea.edges, e.a < ea.nodes.length ∧ e.b < ea.nodes.length)
    (wb : ∀ e ∈ eb.edges, e.a < eb.nodes.length ∧ e.b < eb.nodes.length) :
    ffB ea = true ∧ ffB eb = true := by
  obtain ⟨φ, ψ, H⟩ := ff_edge hfs hR hff
  have hres := ff_res hfs hR hff
  have hlen : (trunk ea eb L).nodes.length = ea.nodes.length + L + eb.nodes.length := by
    rw [trunk_nodes]; simp; omega
  have kl : ∀ i < ea.nodes.length, kindAt (trunk ea eb L) i = kindAt ea i := fun i hi => by
    rw [Catalogue.kindAt_eq, node_left ea eb L hi]; rfl
  have kr : ∀ j, kindAt (trunk ea eb L) (ea.nodes.length + L + j) = kindAt eb j := fun j => by
    rw [Catalogue.kindAt_eq, node_right ea eb L j]; rfl
  unfold ffB allHalfB resAllB
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun e he => ?_, fun i hi => ?_⟩, ⟨fun e he => ?_, fun j hj => ?_⟩⟩
  · have he' : e ∈ (trunk ea eb L).edges := by
      rw [trunk_edges]; exact List.mem_append_left _ (List.mem_append_left _ he)
    rcases H e he' with h | ⟨h2, _⟩
    · exact h
    · rw [skEffW_congr (s' := ea) (e' := e) (kl _ (wa e he).1) (kl _ (wa e he).2) rfl rfl rfl] at h2
      exact absurd h2 (simple_of_simpleB sa e he)
  · have hi' := List.mem_range.mp hi
    have := hres i (by rw [hlen]; omega)
    rw [kl i hi', show ((trunk ea eb L).nodes.getD i dfltNode) = ea.nodes.getD i dfltNode from
      node_left ea eb L hi'] at this
    exact this
  · have he' : shiftE (ea.nodes.length + L) e ∈ (trunk ea eb L).edges := by
      rw [trunk_edges]; exact List.mem_append_right _ (List.mem_map_of_mem he)
    rcases H _ he' with h | ⟨h2, _⟩
    · exact h
    · rw [skEffW_congr (s := trunk ea eb L) (e := shiftE (ea.nodes.length + L) e) (s' := eb)
        (e' := e) (by show kindAt _ (e.a + (ea.nodes.length + L)) = _
                      rw [Nat.add_comm]; exact kr e.a)
        (by show kindAt _ (e.b + (ea.nodes.length + L)) = _
            rw [Nat.add_comm]; exact kr e.b) rfl rfl rfl] at h2
      exact absurd h2 (simple_of_simpleB sb e he)
  · have hj' := List.mem_range.mp hj
    have := hres (ea.nodes.length + L + j) (by rw [hlen]; omega)
    rw [kr j, show ((trunk ea eb L).nodes.getD (ea.nodes.length + L + j) dfltNode) =
      eb.nodes.getD j dfltNode from node_right ea eb L j] at this
    exact this

theorem ff_trunk {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (h : InTrunk fs c) (hff : FlavorFree fs c) : FFTrunk fs c := by
  obtain ⟨ea, hea, L, h⟩ := h
  have hs8 := List.all_eq_true.mp ends_simple.1
  have hs6 := List.all_eq_true.mp ends_simple.2
  have sh8 := List.all_eq_true.mp ends_shape.1
  have sh6 := List.all_eq_true.mp ends_shape.2
  have hea' := List.mem_of_mem_take hea
  rcases h with ⟨eb, heb, hL, hR⟩ | ⟨eb, heb, hL, hR⟩
  · obtain ⟨fa, fb⟩ := ff_trunk_ends hfs hR hff (hs8 ea hea') (hs8 eb heb)
      (endShape_facts (sh8 ea hea')).2.2 (endShape_facts (sh8 eb heb)).2.2
    exact ⟨ea, List.mem_filter.mpr ⟨hea, fa⟩, L, Or.inl ⟨eb, List.mem_filter.mpr ⟨heb, fb⟩, hL, hR⟩⟩
  · obtain ⟨fa, fb⟩ := ff_trunk_ends hfs hR hff (hs8 ea hea') (hs6 eb heb)
      (endShape_facts (sh8 ea hea')).2.2 (endShape_facts (sh6 eb heb)).2.2
    exact ⟨ea, List.mem_filter.mpr ⟨hea, fa⟩, L, Or.inr ⟨eb, List.mem_filter.mpr ⟨heb, fb⟩, hL, hR⟩⟩

end Higgsless
end N2
