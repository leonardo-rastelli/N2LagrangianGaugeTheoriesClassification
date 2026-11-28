import N2Classification.Higgsless.Affine.Canon
import N2Classification.Higgsless.Cover.ADEDualV

/-!
# Covering the configurations found by the search (`aff_`)

* `aff_skB s t σl τl fll`: a Boolean check of a skeleton isomorphism `s → t` with node maps given
  by the lists `σl, τl` and the reversed edges `fll`; `aff_skB_sound`.
* `aff_b2c2`: replace every `B₂` node (acting through `5`) by a `C₂` node acting through `Λ²`;
  `aff_realizes_b2c2`: realisations are transported (a `B₂` factor realises a `C₂` node).
* `aff_cov`: a canonical skeleton has `n_h > n_v` (`mecGT`) or is isomorphic (after `aff_b2c2`)
  to one of the targets `affTgt = etIrrSk ++ etOpenSk ++ [skDual1 3]`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## Boolean skeleton isomorphisms -/

def aff_skB (s t : Skeleton) (σl τl : List Nat) (fll : List Edge) : Bool :=
  let n := s.nodes.length
  let σ := fun i => σl.getD i 0
  let τ := fun j => τl.getD j 0
  let fl := fun e => fll.contains e
  t.nodes.length == n &&
  (List.range n).all (fun i => decide (σ i < n) && decide (τ i < n) && τ (σ i) == i && σ (τ i) == i &&
    kindAt t (σ i) == kindAt s i &&
    (t.nodes.getD (σ i) dfltNode).residual == (s.nodes.getD i dfltNode).residual) &&
  t.edges.isPerm (s.edges.map (imgE σ fl)) &&
  s.edges.all (fun e => !fl e || (kindAt s e.a != .so4 && kindAt s e.b != .so4))

theorem aff_skB_sound {s t : Skeleton} {σl τl : List Nat} {fll : List Edge}
    (h : aff_skB s t σl τl fll = true) :
    N2.Catalogue.SkMap s t (fun i => σl.getD i 0) (fun j => τl.getD j 0) (fun e => fll.contains e) := by
  unfold aff_skB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hlen, hall⟩, hperm⟩, hfl⟩ := h
  refine ⟨hlen, fun i hi => (hall i hi).1.1.1.1.1, fun j hj => (hall j hj).1.1.1.1.2,
    fun i hi => (hall i hi).1.1.1.2, fun j hj => (hall j hj).1.1.2,
    fun i hi => (hall i hi).1.2, fun i hi => (hall i hi).2, List.isPerm_iff.mp hperm, ?_⟩
  intro e he hf
  rcases hfl e he with h | h
  · rw [h] at hf; cases hf
  · exact h

/-! ## `B₂` nodes as `C₂` nodes -/

def aff_b2k : Kind → Kind
  | .fac (.B 2) => .fac (.C 2)
  | k => k

def aff_b2r : Kind → Rep → Rep
  | .fac (.B 2), .V => .L2
  | _, r => r

def aff_b2E (t : Skeleton) (e : Edge) : Edge :=
  { e with ra := aff_b2r (kindAt t e.a) e.ra, rb := aff_b2r (kindAt t e.b) e.rb }

def aff_b2c2 (t : Skeleton) : Skeleton :=
  ⟨t.nodes.map (fun n => { n with k := aff_b2k n.k }), t.edges.map (aff_b2E t)⟩

theorem aff_b2k_so4 {k : Kind} : aff_b2k k = .so4 ↔ k = .so4 := by
  unfold aff_b2k; split <;> simp_all

theorem aff_b2k_C2 {k : Kind} (h : k = .fac (.C 2)) : aff_b2k k = .fac (.C 2) := by subst h; rfl

theorem aff_b2_role {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ) :
    roleOf (aff_b2k k) (aff_b2r k r) = some ρ := by
  by_cases hk : k = .fac (.B 2)
  · subst hk
    cases r <;> simp_all [roleOf, aff_b2k, aff_b2r]
  · have e1 : aff_b2k k = k := by unfold aff_b2k; split <;> simp_all
    have e2 : aff_b2r k r = r := by unfold aff_b2r; split <;> simp_all
    rw [e1, e2]; exact h

theorem aff_b2_budget (k : Kind) : budget (aff_b2k k) = budget k := by
  unfold aff_b2k; split <;> simp_all [budget]

theorem aff_b2_kindOK {k : Kind} {f : Factor} (h : KindOK k f) : KindOK (aff_b2k k) f := by
  by_cases hk : k = .fac (.B 2)
  · subst hk; obtain ⟨-, h | ⟨h, -⟩⟩ := h
    · subst h; exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩
    · cases h
  · have e1 : aff_b2k k = k := by unfold aff_b2k; split <;> simp_all
    rw [e1]; exact h

theorem aff_b2_kindAt (t : Skeleton) (i : Nat) : kindAt (aff_b2c2 t) i = aff_b2k (kindAt t i) := by
  unfold kindAt aff_b2c2
  by_cases hi : i < t.nodes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem aff_b2_res (t : Skeleton) (i : Nat) :
    ((aff_b2c2 t).nodes.getD i dfltNode).residual = (t.nodes.getD i dfltNode).residual := by
  unfold aff_b2c2
  by_cases hi : i < t.nodes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

theorem aff_b2_nodeFacs (t : Skeleton) (φ ψ : Nat → Nat) (i : Nat) :
    nodeFacs (aff_b2c2 t) φ ψ i = nodeFacs t φ ψ i := by
  unfold nodeFacs; rw [aff_b2_kindAt]
  by_cases h : kindAt t i = .so4
  · rw [if_pos (aff_b2k_so4.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (aff_b2k_so4.mp h')), if_neg h]

theorem aff_b2_edgeHyp {t : Skeleton} {fs : List Factor} {φ ψ : Nat → Nat} {e : Edge} {h : SHyper}
    (H : EdgeHyp fs φ ψ t e h) : EdgeHyp fs φ ψ (aff_b2c2 t) (aff_b2E t e) h := by
  obtain ⟨hv, H⟩ := H
  refine ⟨hv, ?_⟩
  unfold aff_b2E; dsimp only
  rw [aff_b2_kindAt, aff_b2_kindAt]
  by_cases hb : kindAt t e.b = .so4
  · rw [if_pos hb] at H; rw [if_pos (aff_b2k_so4.mpr hb)]
    obtain ⟨ka, ra, rb, rest⟩ := H
    refine ⟨aff_b2k_C2 ka, ?_, ?_, rest⟩
    · rw [ka, ra]; rfl
    · rw [hb, rb]; rfl
  · rw [if_neg hb] at H; rw [if_neg (fun h' => hb (aff_b2k_so4.mp h'))]
    obtain ⟨g, ⟨ρ, h1, m1⟩, ⟨σ, h2, m2⟩⟩ := H
    exact ⟨g, ⟨ρ, aff_b2_role h1, m1⟩, ⟨σ, aff_b2_role h2, m2⟩⟩

/-- **`B₂` nodes are `C₂` nodes**: realisations are transported. -/
theorem aff_realizes_b2c2 {t : Skeleton} {fs : List Factor} {c : List SHyper}
    (h : Realizes t fs c) : Realizes (aff_b2c2 t) fs c := by
  obtain ⟨φ, ψ, hp, hk, he, R, Lc, hR, hreal, hc, hloc, hres⟩ := h
  have hlen : (aff_b2c2 t).nodes.length = t.nodes.length := by simp [aff_b2c2]
  have hfl : facList (aff_b2c2 t) φ ψ = facList t φ ψ := by
    unfold facList; rw [hlen]
    have : nodeFacs (aff_b2c2 t) φ ψ = nodeFacs t φ ψ := funext (aff_b2_nodeFacs t φ ψ)
    rw [this]
  refine ⟨φ, ψ, hfl ▸ hp, fun i hi a ha => ?_, fun e he' => ?_,
    R.map (fun p => (aff_b2E t p.1, p.2)), Lc, ?_, fun p hp' => ?_, ?_, hloc, fun i hi a ha => ?_⟩
  · rw [hlen] at hi; rw [aff_b2_nodeFacs] at ha
    rw [aff_b2_kindAt]; exact aff_b2_kindOK (hk i hi a ha)
  · simp only [aff_b2c2, List.mem_map] at he'
    obtain ⟨e, he2, rfl⟩ := he'
    rw [hlen]; exact he e he2
  · rw [List.map_map]; unfold aff_b2c2; rw [← hR, List.map_map]; rfl
  · obtain ⟨⟨e, hs⟩, hm, rfl⟩ := List.mem_map.mp hp'
    rcases hreal _ hm with ⟨h1, rfl, hh, H⟩ | ⟨h1, h2, rfl, hh, a1, a2, H1, H2⟩
    · exact Or.inl ⟨h1, rfl, hh, aff_b2_edgeHyp H⟩
    · exact Or.inr ⟨h1, h2, rfl, hh, a1, a2, aff_b2_edgeHyp H1, aff_b2_edgeHyp H2⟩
  · rw [List.flatMap_map]; exact hc
  · rw [hlen] at hi; rw [aff_b2_nodeFacs] at ha
    rw [aff_b2_kindAt, aff_b2_budget, aff_b2_res]; exact hres i hi a ha

/-! ## The final test -/

/-- The targets: witnessed irregular members, open members, the dual frame. -/
def affTgt : List Skeleton := etIrrSk ++ etOpenSk ++ [skDual1 3]

/-- A certificate: target index, node maps, reversed edges. -/
abbrev AffCert := Nat × List Nat × List Nat × List Edge

def aff_cov (certs : List AffCert) (T : Skeleton) : Bool :=
  mecGT T || certs.any (fun c => decide (c.1 < affTgt.length) &&
    aff_skB (aff_b2c2 T) (affTgt.getD c.1 ⟨[], []⟩) c.2.1 c.2.2.1 c.2.2.2)

def aff_resAll (sp : AffSpec) (st : AffSt) : Bool :=
  (List.range sp.m).all (fun a => resOK (aff_K st a) (budget (aff_K st a) - aff_pl sp st a))

/-- **The test on every configuration found**: regular, or not flavor-free, or covered. -/
def aff_fin (sp : AffSpec) (dl : List Nat) (certs : List AffCert) (st : AffSt) : Bool :=
  !aff_irr sp dl st || !aff_resAll sp st || aff_cov certs (aff_tsk sp st)

theorem aff_cov_sound {certs : List AffCert} {T : Skeleton} {fs : List Factor} {c : List SHyper}
    (h : aff_cov certs T = true) (hR : Realizes T fs c) :
    mecGT T = true ∨ (∃ t ∈ etIrrSk, Realizes t fs c) ∨ (∃ t ∈ etOpenSk, Realizes t fs c) ∨
      Realizes (skDual1 3) fs c := by
  unfold aff_cov at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨cc, -, hlt, hsk⟩
  · exact Or.inl h
  · have hR' := N2.Catalogue.realizes_map (aff_skB_sound hsk) (aff_realizes_b2c2 hR)
    have hmem : affTgt.getD cc.1 ⟨[], []⟩ ∈ affTgt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem _
    generalize affTgt.getD cc.1 ⟨[], []⟩ = t at hR' hmem
    unfold affTgt at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (hm | hm) | rfl
    · exact Or.inr (Or.inl ⟨t, hm, hR'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, hm, hR'⟩))
    · exact Or.inr (Or.inr (Or.inr hR'))

end N2.HU
