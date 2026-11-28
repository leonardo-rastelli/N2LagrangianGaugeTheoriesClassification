import N2Classification.Higgsless.Defs
import N2Classification.Catalogue.Roles
import N2Classification.Catalogue.C7ADE

/-!
# Edges of a flavor-free realisation

In a realisation (`Realizes s fs c`) of a skeleton, an edge is realised by one hyper with the
edge's half flag, or (full edge) by two half-hypers. If `c` is flavor-free:

* a full edge cannot be realised by one (full) hyper;
* a full edge realised by two half-hypers needs a pseudoreal 2-gon, i.e. the edge has weight
  `skEffW s e = 2` (a double edge of the effective graph: `SO/G₂/Spin(7)` × `USp`), and the two
  half-hypers are different (`SO(8)` triality is the only way out, see `Cycles.lean`).

So in a skeleton without double edges (every tree skeleton: sporadic, trunks, `InADE`), every
edge of a flavor-free realisation is a half edge (`ff_half_of_simple`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

theorem getD_mem_of_lt {fs : List Factor} {a : Nat} (ha : a < fs.length) :
    fs.getD a .G2 ∈ fs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; exact List.getElem_mem ha

/-- Role data of a role weight carried by a valid hyper at a factor. -/
theorem role_sd_pr {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {h : SHyper} {a : Nat}
    (ha : a < fs.length) (hv : Valid (gaugeOf fs) h) {k : Kind} {r : Rep} {ρ : Role}
    (hk : roleOf k r = some ρ) (hρ : ρ ∈ roles (fs.getD a .G2) (wAt h a)) :
    (fac (gaugeOf fs) a).selfDual (wAt h a) = repSd k r ∧
      (fac (gaugeOf fs) a).pseudoreal (wAt h a) = repPr k r := by
  have hlen : (wAt h a).length = (fs.getD a .G2).data.rank := by
    have := hv.2.1 a (by rw [len_gaugeOf]; exact ha)
    rwa [fac_gaugeOf fs ha] at this
  obtain ⟨_, _, hsd, hpr⟩ := role_facts_any (hfs _ (getD_mem_of_lt ha)) hρ hlen
  obtain ⟨e1, e2⟩ := c7b_role_sd hk
  rw [fac_gaugeOf fs ha, hsd, hpr, e1, e2]; exact ⟨rfl, rfl⟩

/-- A half-hyper realising a (non-`so4`) edge is a pseudoreal 2-gon: the edge has effective
weight `2` unless it is a half edge. -/
theorem edgeHyp_half {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {φ ψ : Nat → Nat}
    {s : Skeleton} {e : Edge} {h : SHyper} (hE : EdgeHyp fs φ ψ s e h) (hh : h.half = true)
    (hfull : e.half = false) : skEffW s e = 2 := by
  unfold EdgeHyp at hE
  obtain ⟨hv, hE⟩ := hE
  split at hE
  · rw [hE.2.2.2.1] at hfull; exact absurd hfull (by decide)
  obtain ⟨g, ⟨ρa, hka, hra⟩, ⟨ρb, hkb, hrb⟩⟩ := hE
  have hl := len_gaugeOf fs
  have hpr := (c7b_pseudoreal_gon2 g).mp (hv.2.2.2 hh)
  obtain ⟨sa, pa⟩ := role_sd_pr hfs (hl ▸ g.2.1) hv hka hra
  obtain ⟨sb, pb⟩ := role_sd_pr hfs (hl ▸ g.2.2.1) hv hkb hrb
  rw [sa, sb, pa, pb] at hpr
  have := (c7b_bool_pr _ _ _ _).mpr hpr
  unfold skEffW; rw [hfull, this]; rfl

/-- The hypers realising an edge are in the content. -/
theorem edge_hypers_mem {s : Skeleton} {fs : List Factor} {c : List SHyper}
    {R : List (Edge × List SHyper)} {Lc : List SHyper}
    (hc : c.Perm ((R.flatMap Prod.snd) ++ Lc)) {p : Edge × List SHyper} (hp : p ∈ R) :
    ∀ h ∈ p.2, h ∈ c := fun h hh =>
  (hc.mem_iff).mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hh⟩))

/-- The hypers realising one edge have no repetition, if `c` has none. -/
theorem edge_hypers_nodup {c : List SHyper}
    {R : List (Edge × List SHyper)} {Lc : List SHyper}
    (hc : c.Perm ((R.flatMap Prod.snd) ++ Lc)) (hnd : c.Nodup) {p : Edge × List SHyper}
    (hp : p ∈ R) : p.2.Nodup := by
  have h1 := (hc.nodup_iff).mp hnd
  have h2 : (R.flatMap Prod.snd).Nodup := List.Nodup.sublist (List.sublist_append_left _ _) h1
  rw [List.flatMap_def] at h2
  exact List.Nodup.sublist (List.sublist_flatten_of_mem (List.mem_map_of_mem hp)) h2

/-- **Edges of a flavor-free realisation.** Every edge is a half edge, or a double edge of
the effective graph realised by two different half-hypers. -/
theorem ff_edge {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes s fs c) (hff : FlavorFree fs c) :
    ∃ φ ψ : Nat → Nat, ∀ e ∈ s.edges, e.half = true ∨
      (skEffW s e = 2 ∧ ∃ h₁ h₂, h₁ ≠ h₂ ∧ h₁ ∈ c ∧ h₂ ∈ c ∧ h₁.half = true ∧ h₂.half = true ∧
        EdgeHyp fs φ ψ s e h₁ ∧ EdgeHyp fs φ ψ s e h₂) := by
  obtain ⟨φ, ψ, _, _, _, R, Lc, hRe, hRr, hc, _, _⟩ := hR
  refine ⟨φ, ψ, fun e he => ?_⟩
  rw [← hRe] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have hmem := edge_hypers_mem (fs := fs) (s := s) hc hp
  rcases hRr p hp with ⟨h, hs, hh, _⟩ | ⟨h₁, h₂, hs, hfull, hh₁, hh₂, hE₁, hE₂⟩
  · left; rw [← hh]; exact hff.1 h (hmem h (by rw [hs]; exact List.mem_singleton_self _))
  · right
    have m1 : h₁ ∈ p.2 := by rw [hs]; simp
    have m2 : h₂ ∈ p.2 := by rw [hs]; simp
    have hnd := edge_hypers_nodup hc hff.2 hp
    rw [hs] at hnd
    refine ⟨edgeHyp_half hfs hE₁ hh₁ hfull, h₁, h₂, ?_, hmem _ m1, hmem _ m2, hh₁, hh₂, hE₁, hE₂⟩
    intro e; subst e; simp at hnd

/-- **In a skeleton without double edges, a flavor-free realisation has only half edges.** -/
theorem ff_half_of_simple {s : Skeleton} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes s fs c) (hff : FlavorFree fs c)
    (hs : ∀ e ∈ s.edges, skEffW s e ≠ 2) : ∀ e ∈ s.edges, e.half = true := by
  obtain ⟨φ, ψ, H⟩ := ff_edge hfs hR hff
  intro e he
  rcases H e he with h | ⟨h2, _⟩
  · exact h
  · exact absurd h2 (hs e he)

/-- Boolean form of "no double edge". -/
def simpleB (s : Skeleton) : Bool := s.edges.all fun e => skEffW s e != 2

theorem simple_of_simpleB {s : Skeleton} (h : simpleB s = true) : ∀ e ∈ s.edges, skEffW s e ≠ 2 := by
  intro e he
  have := List.all_eq_true.mp h e he
  simpa using this

/-- All edges half. -/
def allHalfB (s : Skeleton) : Bool := s.edges.all fun e => e.half

end Higgsless
end N2
