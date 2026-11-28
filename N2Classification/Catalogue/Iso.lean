import N2Classification.Catalogue.Defs

/-!
# Realisations are invariant under skeleton isomorphisms

A **skeleton map** `SkMap s s' σ τ fl` is a relabelling of the nodes of `s` by the bijection
`σ` of `[0, n)` (inverse `τ`), preserving kinds and residuals, under which the edge list of
`s'` is a permutation of the images of the edges of `s`; an edge `e` with `fl e = true` is
also reversed (`flipE`: `⟨b, a, rb, ra, half⟩`), which is allowed only for edges with no
virtual `so4` end (the `½(4,2,2)` edges are always written `USp(4) → so4`).

**`realizes_map`**: `SkMap s s' σ τ fl → Realizes s fs c → Realizes s' fs c`.

This is the transport used to pass from the rooted tree produced by the bridge (P6) to the tree
listed by the enumerator (`Search/Skel.lean`: children in another order), and from there to a
member of `sporadic` or `trunk ea eb 0` (`Search/Shape.lean`: kernel-checked isomorphisms).
-/

namespace N2
namespace Catalogue

open Semisimple

/-- The image of an edge under the node map `σ`. -/
def mapE (σ : Nat → Nat) (e : Edge) : Edge := ⟨σ e.a, σ e.b, e.ra, e.rb, e.half⟩

/-- The reversed edge. -/
def flipE (e : Edge) : Edge := ⟨e.b, e.a, e.rb, e.ra, e.half⟩

/-- The image of an edge, reversed if `fl e`. -/
def imgE (σ : Nat → Nat) (fl : Edge → Bool) (e : Edge) : Edge :=
  if fl e then flipE (mapE σ e) else mapE σ e

/-- **Skeleton isomorphism** `s → s'` (see the module docstring). -/
structure SkMap (s s' : Skeleton) (σ τ : Nat → Nat) (fl : Edge → Bool) : Prop where
  len : s'.nodes.length = s.nodes.length
  ltσ : ∀ i < s.nodes.length, σ i < s.nodes.length
  ltτ : ∀ j < s.nodes.length, τ j < s.nodes.length
  inv₁ : ∀ i < s.nodes.length, τ (σ i) = i
  inv₂ : ∀ j < s.nodes.length, σ (τ j) = j
  kind : ∀ i < s.nodes.length, kindAt s' (σ i) = kindAt s i
  res : ∀ i < s.nodes.length,
    (s'.nodes.getD (σ i) dfltNode).residual = (s.nodes.getD i dfltNode).residual
  edges : s'.edges.Perm (s.edges.map (imgE σ fl))
  flip : ∀ e ∈ s.edges, fl e = true → kindAt s e.a ≠ .so4 ∧ kindAt s e.b ≠ .so4

/-! ## List lemmas -/

theorem perm_of_nodup_mem {l m : List Nat} (hl : l.Nodup) (hm : m.Nodup)
    (h : ∀ a, a ∈ l ↔ a ∈ m) : l.Perm m := by
  refine List.perm_iff_count.mpr fun a => ?_
  rw [hl.count, hm.count]
  by_cases ha : a ∈ l
  · rw [if_pos ha, if_pos ((h a).mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha ((h a).mpr hb))]

theorem perm_range_map {n : Nat} {σ τ : Nat → Nat} (hσ : ∀ i < n, σ i < n)
    (hτ : ∀ j < n, τ j < n) (h₁ : ∀ i < n, τ (σ i) = i) (h₂ : ∀ j < n, σ (τ j) = j) :
    ((List.range n).map τ).Perm (List.range n) := by
  refine perm_of_nodup_mem ?_ List.nodup_range fun a => ?_
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb hab e
    apply hab
    have := congrArg σ e
    rwa [h₂ a (List.mem_range.mp ha), h₂ b (List.mem_range.mp hb)] at this
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hτ j hj
    · intro ha; exact ⟨σ a, hσ a ha, h₁ a ha⟩

/-- Lifting a permutation of an image list to the source list. -/
theorem perm_map_lift {α β : Type} (f : α → β) {m₁ m₂ : List β} (p : m₁.Perm m₂) :
    ∀ l : List α, l.map f = m₁ → ∃ l' : List α, l'.Perm l ∧ l'.map f = m₂ := by
  induction p with
  | nil => intro l hl; exact ⟨l, List.Perm.refl _, hl⟩
  | cons x _ ih =>
    intro l hl
    match l, hl with
    | a :: l₀, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨l₀', hp, hm⟩ := ih l₀ hl.2
      exact ⟨a :: l₀', hp.cons a, by simp [hm, hl.1]⟩
  | swap x y _ =>
    intro l hl
    match l, hl with
    | a :: b :: l₀, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      exact ⟨b :: a :: l₀, List.Perm.swap a b l₀, by simp [hl.1, hl.2.1, hl.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    intro l hl
    obtain ⟨l₁, hp₁, hm₁⟩ := ih₁ l hl
    obtain ⟨l₂, hp₂, hm₂⟩ := ih₂ l₁ hm₁
    exact ⟨l₂, hp₂.trans hp₁, hm₂⟩

/-! ## Transport -/

section Transport

variable {s s' : Skeleton} {σ τ : Nat → Nat} {fl : Edge → Bool} {fs : List Factor}
  {c : List SHyper}

theorem SkMap.kindτ (H : SkMap s s' σ τ fl) {j : Nat} (hj : j < s.nodes.length) :
    kindAt s' j = kindAt s (τ j) := by
  rw [← H.kind _ (H.ltτ j hj), H.inv₂ j hj]

theorem SkMap.nodeFacs_eq (H : SkMap s s' σ τ fl) (φ ψ : Nat → Nat) {j : Nat}
    (hj : j < s.nodes.length) :
    nodeFacs s' (fun j => φ (τ j)) (fun j => ψ (τ j)) j = nodeFacs s φ ψ (τ j) := by
  unfold nodeFacs; rw [H.kindτ hj]

theorem SkMap.facList_perm (H : SkMap s s' σ τ fl) (φ ψ : Nat → Nat) :
    (facList s' (fun j => φ (τ j)) (fun j => ψ (τ j))).Perm (facList s φ ψ) := by
  unfold facList
  rw [H.len]
  have e : (List.range s.nodes.length).flatMap
        (nodeFacs s' (fun j => φ (τ j)) (fun j => ψ (τ j))) =
      ((List.range s.nodes.length).map τ).flatMap (nodeFacs s φ ψ) := by
    rw [List.flatMap_map]
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left fun j hj => H.nodeFacs_eq φ ψ (List.mem_range.mp hj)
  rw [e]
  exact List.Perm.flatMap_right _ (perm_range_map H.ltσ H.ltτ H.inv₁ H.inv₂)

theorem SkMap.edgeHyp (H : SkMap s s' σ τ fl) {φ ψ : Nat → Nat} {e : Edge} (hes : e ∈ s.edges)
    (ha : e.a < s.nodes.length) (hb : e.b < s.nodes.length) {h : SHyper}
    (hE : EdgeHyp fs φ ψ s e h) :
    EdgeHyp fs (fun j => φ (τ j)) (fun j => ψ (τ j)) s' (imgE σ fl e) h := by
  have ka := H.kind _ ha
  have kb := H.kind _ hb
  have ia := H.inv₁ _ ha
  have ib := H.inv₁ _ hb
  unfold imgE
  cases hf : fl e
  · simp only [Bool.false_eq_true, if_false]
    unfold EdgeHyp at hE ⊢
    simp only [mapE, ka, kb, ia, ib]
    exact hE
  · simp only [if_true]
    obtain ⟨na, nb⟩ := H.flip e hes hf
    unfold EdgeHyp at hE ⊢
    simp only [mapE, flipE, ka, kb, ia, ib]
    rw [if_neg nb] at hE
    rw [if_neg na]
    obtain ⟨hv, g, r1, r2⟩ := hE
    exact ⟨hv, g.symm, r2, r1⟩

theorem SkMap.edgeReal (H : SkMap s s' σ τ fl) {φ ψ : Nat → Nat} {e : Edge} (hes : e ∈ s.edges)
    (ha : e.a < s.nodes.length) (hb : e.b < s.nodes.length) {hs : List SHyper}
    (hE : EdgeReal fs φ ψ s e hs) :
    EdgeReal fs (fun j => φ (τ j)) (fun j => ψ (τ j)) s' (imgE σ fl e) hs := by
  have hh : (imgE σ fl e).half = e.half := by unfold imgE; split <;> rfl
  rcases hE with ⟨h, rfl, h1, h2⟩ | ⟨h₁, h₂, rfl, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨h, rfl, h1.trans hh.symm, H.edgeHyp hes ha hb h2⟩
  · exact .inr ⟨h₁, h₂, rfl, hh.trans h1, h2, h3, H.edgeHyp hes ha hb h4,
      H.edgeHyp hes ha hb h5⟩

/-- **Realisations are invariant under skeleton isomorphisms.** -/
theorem realizes_map (H : SkMap s s' σ τ fl) (hR : Realizes s fs c) : Realizes s' fs c := by
  obtain ⟨φ, ψ, hp, hk, he, R, Lc, hRm, hRe, hc, hL, hres⟩ := hR
  have hn := H.len
  -- the reordered edge realisations
  let R₁ : List (Edge × List SHyper) := R.map fun p => (imgE σ fl p.1, p.2)
  have hR₁ : R₁.map Prod.fst = s.edges.map (imgE σ fl) := by
    rw [← hRm]; simp [R₁, List.map_map]
  obtain ⟨R', hR'p, hR'm⟩ := perm_map_lift Prod.fst H.edges.symm R₁ hR₁
  refine ⟨fun j => φ (τ j), fun j => ψ (τ j), (H.facList_perm φ ψ).trans hp,
    ?_, ?_, R', Lc, hR'm, ?_, ?_, hL, ?_⟩
  · intro i hi a ha
    rw [hn] at hi
    rw [H.nodeFacs_eq φ ψ hi] at ha
    rw [H.kindτ hi]
    exact hk _ (H.ltτ i hi) a ha
  · intro e' he'
    have := H.edges.mem_iff.mp he'
    obtain ⟨e, hes, rfl⟩ := List.mem_map.mp this
    obtain ⟨ha, hb⟩ := he e hes
    rw [hn]
    unfold imgE; split
    · exact ⟨H.ltσ _ hb, H.ltσ _ ha⟩
    · exact ⟨H.ltσ _ ha, H.ltσ _ hb⟩
  · intro p hp'
    have := hR'p.mem_iff.mp hp'
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp this
    have hes : p₀.1 ∈ s.edges := by rw [← hRm]; exact List.mem_map_of_mem hp₀
    obtain ⟨ha, hb⟩ := he _ hes
    exact H.edgeReal hes ha hb (hRe p₀ hp₀)
  · refine hc.trans (List.Perm.append_right _ ?_)
    have : R₁.flatMap Prod.snd = R.flatMap Prod.snd := by
      simp only [R₁, List.flatMap_map]
    rw [← this]
    exact (List.Perm.flatMap_right _ hR'p).symm
  · intro i hi a ha
    rw [hn] at hi
    rw [H.nodeFacs_eq φ ψ hi] at ha
    rw [H.kindτ hi]
    have := hres _ (H.ltτ i hi) a ha
    rw [← H.res _ (H.ltτ i hi), H.inv₂ i hi] at this
    exact this

end Transport

end Catalogue
end N2
