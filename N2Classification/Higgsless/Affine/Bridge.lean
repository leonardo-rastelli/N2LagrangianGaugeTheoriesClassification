import N2Classification.Higgsless.Affine.Enum
import N2Classification.Catalogue.Iso

/-!
# From a realised affine tree skeleton to a configuration (`aff_`)

`C : TreeCtx s P` (a flavor-free skeleton whose effective graph is the tree pattern `P`), with a
realisation `D`.  The **true configuration** is `affXK C a = C.K a` (the kind at pattern vertex
`a`) and `affXR C e = (C.Rp e (pE P e).1, C.Rp e (pE P e).2)` (the irreps of pattern edge `e`).

* `aff_sedge`: facts on a half edge of a realisation (the `so4` end is `b`; valid roles);
* `aff_eok_true`: every pattern edge is valid (`aff_eok`);
* `aff_onto`: every skeleton edge is the image of a pattern edge;
* `aff_fc_eq`, `aff_load_exact`: costs and exact loads in terms of the configuration.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem aff_role_symm (ku : Kind) (ru : Rep) (kv : Kind) (rv : Rep) :
    aff_role ku ru kv rv = aff_role kv rv ku ru := by
  unfold aff_role
  generalize roleOf ku ru = x; generalize roleOf kv rv = y
  cases x <;> cases y <;> simp only
  rename_i a b
  cases (ade_SD a).isSome <;> cases (ade_SD b).isSome <;> cases roleSO a <;> cases roleSO b <;> rfl

theorem aff_eok_symm (ku : Kind) (ru : Rep) (kv : Kind) (rv : Rep) :
    aff_eok ku ru kv rv = aff_eok kv rv ku ru := by
  unfold aff_eok
  rw [aff_role_symm]
  cases aff_s4 ku ru kv rv <;> cases aff_s4 kv rv ku ru <;> rfl

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- **A half edge of a realisation**: valid (`aff_eok`), and its `a` end is not `so4`. -/
theorem aff_sedge {k : Nat} (hk : k < s.edges.length) (hh : (s.edges.getD k dE).half = true) :
    aff_eok (kindAt s (s.edges.getD k dE).a) (s.edges.getD k dE).ra
      (kindAt s (s.edges.getD k dE).b) (s.edges.getD k dE).rb = true ∧
    kindAt s (s.edges.getD k dE).a ≠ .so4 := by
  obtain ⟨_, hE⟩ := D.half_edge hk hh
  obtain ⟨_, hE⟩ := hE
  by_cases hb : kindAt s (s.edges.getD k dE).b = .so4
  · rw [if_pos hb] at hE
    obtain ⟨ka, ra, rb, _⟩ := hE
    refine ⟨?_, by rw [ka]; decide⟩
    unfold aff_eok aff_s4; rw [ka, ra, hb, rb]; rfl
  · obtain ⟨_, ⟨ρa, ha, _⟩, ⟨ρb, hb', _⟩⟩ := cov_edge_roles D hk hh hb
    obtain ⟨s1, s2, so⟩ := ade_edge_types D hfs hff hk hh hb ha hb'
    refine ⟨?_, fun h4 => by rw [h4] at ha; simp [roleOf] at ha⟩
    unfold aff_eok aff_role
    rw [ha, hb']
    simp only [s1, s2, so, Bool.true_and, Bool.or_eq_true]
    right; cases roleSO ρb <;> rfl

end

/-- Decidable facts on a simple tree pattern. -/
def affPatOK (P : Pattern) : Bool :=
  (List.range P.m).all (fun a => (List.range P.m).all (fun b =>
    decide (P.adj a b ≤ 1) && (a != b || P.adj a b == 0) &&
    (P.adj a b == 0 || (List.range P.edges.length).any (fun e => pE P e == (a, b) || pE P e == (b, a))))) &&
  (List.range P.edges.length).all (fun e => decide ((pE P e).1 < (pE P e).2) && decide ((pE P e).2 < P.m))

theorem affPatOK_e6t : affPatOK e6t = true := by decide
theorem affPatOK_e7t : affPatOK e7t = true := by decide
theorem affPatOK_e8t : affPatOK e8t = true := by decide

theorem affPatOK.facts {P : Pattern} (h : affPatOK P = true) :
    (∀ a < P.m, ∀ b < P.m, P.adj a b ≤ 1) ∧ (∀ a < P.m, P.adj a a = 0) ∧
    (∀ a < P.m, ∀ b < P.m, 1 ≤ P.adj a b → ∃ e < P.edges.length, pE P e = (a, b) ∨ pE P e = (b, a)) ∧
    (∀ e < P.edges.length, (pE P e).1 < (pE P e).2 ∧ (pE P e).2 < P.m) := by
  unfold affPatOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a ha b hb => (h1 a ha b hb).1.1, fun a ha => ?_, fun a ha b hb hab => ?_, h2⟩
  · rcases (h1 a ha a ha).1.2 with h | h
    · exact absurd rfl h
    · exact h
  · rcases (h1 a ha b hb).2 with h | ⟨e, he, h⟩
    · omega
    · exact ⟨e, he, h⟩

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

theorem aff_vx_surj {j : Nat} (hj : j < s.nodes.length) : ∃ a < P.m, C.vx a = j := by
  have hm : j ∈ C.vs := C.iso.2.2.2.1 j hj
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hm
  refine ⟨a, by rw [← C.iso.1]; exact ha, ?_⟩
  unfold vx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl

include C in
theorem aff_nlen : s.nodes.length = P.m := by
  have hp : List.Perm C.vs (List.range s.nodes.length) :=
    N2.Catalogue.perm_of_nodup_mem C.iso.2.1 List.nodup_range (fun j => by
      simp only [List.mem_range]
      exact ⟨C.iso.2.2.1 j, C.iso.2.2.2.1 j⟩)
  rw [← C.iso.1, hp.length_eq, List.length_range]

/-- **Every skeleton edge is the image of a pattern edge.** -/
theorem aff_onto (hP : affPatOK P = true) (hends : ∀ k < s.edges.length,
    (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length) :
    ∀ k < s.edges.length, ∃ e < P.edges.length, C.ks e = k := by
  obtain ⟨h1, h0, hex, -⟩ := affPatOK.facts hP
  intro k hk
  obtain ⟨a, ha, hxa⟩ := C.aff_vx_surj (hends k hk).1
  obtain ⟨b, hb, hxb⟩ := C.aff_vx_surj (hends k hk).2
  have hj : ade_joins s k (C.vx a) (C.vx b) := Or.inl ⟨hxa.symm, hxb.symm⟩
  have hadj : effAdj s (C.vx a) (C.vx b) = P.adj a b := C.iso.2.2.2.2 a b ha hb
  have h1' := ade_effAdj_one hk hj
  rw [hadj] at h1'
  obtain ⟨e, he, hpe⟩ := hex a ha b hb h1'
  refine ⟨e, he, Classical.byContradiction fun hne => ?_⟩
  have hj' : ade_joins s (C.ks e) (C.vx a) (C.vx b) := by
    have := C.ks_j e he
    unfold vx at *
    rcases hpe with h | h <;> rw [h] at this
    · exact this
    · rcases this with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inr ⟨x, y⟩
      · exact Or.inl ⟨x, y⟩
  have := ade_effAdj_two (C.ks_lt e he) hk hne hj' hj
  have := h1 a ha b hb
  omega

end TreeCtx

/-- Further decidable facts on a specification. -/
def AffSpec.ok2 (sp : AffSpec) : Bool :=
  (List.range sp.m).all (fun a => (List.range sp.E.length).all (fun e =>
    !((sp.eE e).1 == a || (sp.eE e).2 == a) || (sp.adj.getD a []).contains e)) &&
  (List.range sp.m).all (fun a => (sp.adj.getD a []).all (· < sp.E.length)) &&
  (List.range sp.E.length).all (fun e => ((sp.pe.take sp.m).drop 1).contains e) &&
  sp.ord.all (· < sp.m) && (List.range sp.m).all (fun a => sp.ord.contains a)

theorem AffSpec.ok2_of {sp : AffSpec} (h : sp.ok2 = true) :
    (∀ a < sp.m, ∀ e < sp.E.length, ((sp.eE e).1 = a ∨ (sp.eE e).2 = a) → e ∈ sp.adj.getD a []) ∧
    (∀ a < sp.m, ∀ e ∈ sp.adj.getD a [], e < sp.E.length) ∧
    (∀ e < sp.E.length, e ∈ (sp.pe.take sp.m).drop 1) ∧
    (∀ a ∈ sp.ord, a < sp.m) ∧ (∀ a < sp.m, a ∈ sp.ord) := by
  unfold AffSpec.ok2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun a ha e he hi => ?_, h2, h3, h4, h5⟩
  rcases h1 a ha e he with h | h
  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    rcases hi with hi | hi
    · exact absurd hi h.1
    · exact absurd hi h.2
  · exact h

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- The kinds of the true configuration. -/
def affXK (a : Nat) : Kind := C.K a
/-- The irreps of the true configuration. -/
def affXR (e : Nat) : Rep × Rep := (C.Rp e (pE P e).1, C.Rp e (pE P e).2)

/-- The cost of a pattern edge at one of its ends. -/
theorem aff_cn {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) :
    C.Cn e a = ell (C.K a) (C.Rp e a) * dim (C.K b) (C.Rp e b) := by
  have hl := Ends.lt C he h
  have hab : C.vx a ≠ C.vx b := fun h' => Ends.ne C he h (C.vx_inj hl.1 hl.2 h')
  have hEab : (C.sE e).a ≠ (C.sE e).b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> first | exact hab | exact Ne.symm hab
  unfold Cn K Rp
  rw [ade_contrib_eq (C.sE_half he) hEab (Ends.inc C he h), Ends.oend C he h, Ends.orep C he h]

theorem aff_fc_eq (sp : AffSpec) (hE : sp.E = P.edges) {e a : Nat} (he : e < P.edges.length)
    (ha : (pE P e).1 = a ∨ (pE P e).2 = a) : aff_fc sp C.affXK C.affXR e a = C.Cn e a := by
  have hne := C.ne12 e he
  have hee : sp.eE e = pE P e := by unfold AffSpec.eE pE; rw [hE]
  unfold aff_fc affXK affXR
  rw [hee]
  by_cases h1 : (pE P e).1 = a
  · rw [if_pos h1, C.aff_cn he (b := (pE P e).2) (Or.inl ⟨h1.symm, rfl⟩), h1]
  · rw [if_neg h1]
    have h2 : (pE P e).2 = a := by rcases ha with h | h; exact absurd h h1; exact h
    rw [C.aff_cn he (b := (pE P e).1) (Or.inr ⟨h2.symm, rfl⟩), h2]

theorem aff_lsum_sum : ∀ l : List Nat, lsum l = l.sum
  | [] => rfl
  | x :: l => by simp [lsum, aff_lsum_sum l]

/-- **Exact load** at a pattern vertex. -/
theorem aff_load_exact (sp : AffSpec) (hE : sp.E = P.edges) (hm : sp.m = P.m)
    (h1 : sp.okB = true) (h2 : sp.ok2 = true) (hP : affPatOK P = true)
    (hends : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length)
    {a : Nat} (ha : a < P.m) : load s (C.vx a) = aff_fl sp C.affXK C.affXR a := by
  obtain ⟨-, -, -, -, -, hnd, hinc⟩ := sp.ok_of h1
  obtain ⟨hcomp, hlt, -, -, -⟩ := AffSpec.ok2_of h2
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  have hlen : sp.E.length = P.edges.length := by rw [hE]
  have ha' : a < sp.m := by rw [hm]; exact ha
  rw [ade_load_exact s (C.vx a) ((sp.adj.getD a []).map C.ks)]
  · unfold aff_fl
    rw [← aff_lsum_sum, List.map_map]
    apply lsum_map_congr
    intro e he
    have he' := hlt a ha' e he
    rw [hlen] at he'
    have hi := hinc a ha' e he
    rw [hee] at hi
    rw [C.aff_fc_eq sp hE he' hi]
    rfl
  · exact ade_nodup_map (hnd a ha') (fun e he e' he' h =>
      C.ks_inj e (hlen ▸ hlt a ha' e he) e' (hlen ▸ hlt a ha' e' he') h)
  · intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact C.ks_lt e (hlen ▸ hlt a ha' e he)
  · intro k hk hinck
    obtain ⟨e, he, rfl⟩ := C.aff_onto hP hends k hk
    refine List.mem_map.mpr ⟨e, ?_, rfl⟩
    apply hcomp a ha' e (by rw [hlen]; exact he)
    rw [hee]
    have hr := C.rng e he
    have hx : C.vx a = C.vx (pE P e).1 ∨ C.vx a = C.vx (pE P e).2 := by
      have := C.sE_ends he
      unfold sE at this
      rcases hinck with h | h <;> rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h.symm.trans h1)
      · exact Or.inr (h.symm.trans h1)
      · exact Or.inr (h.symm.trans h2)
      · exact Or.inl (h.symm.trans h2)
    rcases hx with h | h
    · exact Or.inl (C.vx_inj hr.1 ha h.symm)
    · exact Or.inr (C.vx_inj hr.2 ha h.symm)

end TreeCtx

end N2.HU
