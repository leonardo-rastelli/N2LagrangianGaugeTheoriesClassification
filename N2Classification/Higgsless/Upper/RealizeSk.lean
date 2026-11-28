import N2Classification.Higgsless.Upper.Realize
import N2Classification.Catalogue.Sound

/-!
# Skeleton-level placement: `Realizes s fs c` + `SkPat s Γ` ⇒ `CPat Γ fs c`

`RealData s fs c` is the unpacked data of a realisation (`realData_of : Realizes s fs c →
Nonempty (RealData s fs c)`). `SkPat s Γ` maps the nodes of the pattern quiver `Γ` to
skeleton nodes (not `so4`) or to virtual `SO(1)` leaves, and every non-leaf edge of `Γ`
injectively to a **half** edge of `s` (with an orientation `fwd`: `eso ↦ a`, `esp ↦ b` or the
reverse). Leaf edges (virtual `SO` end) are local half-hypers `½ □` at the `USp` end; they
are supplied by `hleaf` (from `D.Lc`), with distinct leaves at distinct skeleton nodes.

`SkPat.toCPat D P hff hw hleaf hrole`, and the end-user theorems `SkPat.ofWitness`,
`SkPat.hasWitness`:
* `hff`: the content is flavor-free;
* `hw`: the weights of the realising hypers at the pattern nodes are `wt` (one weight per
  pattern node: uniform triality at an `SO(8)` node; a node used through two different irreps,
  e.g. `USp(4)` and `SO(5)`, is two pattern nodes);
* `hrole`: `RoleModel` at every real pattern node (`Cover/Models.lean`, branch `hl-cover`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Default edge realisation. -/
def dRE : Edge × List SHyper := (⟨0, 0, .F, .F, false⟩, [])
/-- Default edge. -/
def dE : Edge := ⟨0, 0, .F, .F, false⟩

/-- **The unpacked data of `Realizes s fs c`.** -/
structure RealData (s : Skeleton) (fs : List Factor) (c : List SHyper) where
  φ : Nat → Nat
  ψ : Nat → Nat
  perm : (facList s φ ψ).Perm (List.range fs.length)
  kind : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2)
  ends : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length
  R : List (Edge × List SHyper)
  Lc : List SHyper
  hR : R.map Prod.fst = s.edges
  real : ∀ p ∈ R, EdgeReal fs φ ψ s p.1 p.2
  hc : c.Perm ((R.flatMap Prod.snd) ++ Lc)
  loc : ∀ h ∈ Lc, Valid (gaugeOf fs) h ∧ ∃ a, LocalAt (gaugeOf fs) h a

theorem realData_of {s : Skeleton} {fs : List Factor} {c : List SHyper} (h : Realizes s fs c) :
    Nonempty (RealData s fs c) := by
  obtain ⟨φ, ψ, hp, hk, he, R, Lc, hR, hreal, hc, hloc, _⟩ := h
  exact ⟨⟨φ, ψ, hp, hk, he, R, Lc, hR, hreal, hc, hloc⟩⟩

namespace RealData
variable {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- The (first) hyper realising the skeleton edge `k`. -/
def hyp (k : Nat) : SHyper := (D.R.getD k dRE).2.headD dH

theorem R_len : D.R.length = s.edges.length := by rw [← D.hR, List.length_map]

theorem R_get {k : Nat} (hk : k < s.edges.length) :
    D.R.getD k dRE ∈ D.R ∧ (D.R.getD k dRE).1 = s.edges.getD k dE := by
  have hk' : k < D.R.length := by rw [D.R_len]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  refine ⟨List.getElem_mem _, ?_⟩
  have := congrArg (fun l => l.getD k dE) D.hR
  try simp only at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk']
  rfl

/-- A half skeleton edge is realised by exactly one hyper. -/
theorem half_edge {k : Nat} (hk : k < s.edges.length) (hh : (s.edges.getD k dE).half = true) :
    (D.R.getD k dRE).2 = [D.hyp k] ∧ EdgeHyp fs D.φ D.ψ s (s.edges.getD k dE) (D.hyp k) := by
  obtain ⟨hm, h1⟩ := D.R_get hk
  rcases D.real _ hm with ⟨h, h2, _, h3⟩ | ⟨_, _, _, h2, _, _, _, _⟩
  · have : D.hyp k = h := by unfold hyp; rw [h2]; rfl
    rw [this, ← h1]; exact ⟨h2, h3⟩
  · rw [h1, hh] at h2; exact absurd h2 (by decide)

theorem hyp_mem_flat {k : Nat} (hk : k < s.edges.length) (hh : (s.edges.getD k dE).half = true) :
    D.hyp k ∈ D.R.flatMap Prod.snd :=
  List.mem_flatMap.mpr ⟨_, (D.R_get hk).1, by rw [(D.half_edge hk hh).1]; simp⟩

theorem mem_c_of_flat {h : SHyper} (hm : h ∈ D.R.flatMap Prod.snd) : h ∈ c :=
  D.hc.symm.mem_iff.mp (List.mem_append_left _ hm)
theorem mem_c_of_Lc {h : SHyper} (hm : h ∈ D.Lc) : h ∈ c :=
  D.hc.symm.mem_iff.mp (List.mem_append_right _ hm)

theorem nodup_all (hnd : c.Nodup) : ((D.R.flatMap Prod.snd) ++ D.Lc).Nodup :=
  D.hc.nodup_iff.mp hnd

theorem hyp_inj (hnd : c.Nodup) {k k' : Nat} (hk : k < s.edges.length) (hk' : k' < s.edges.length)
    (hh : (s.edges.getD k dE).half = true) (hh' : (s.edges.getD k' dE).half = true)
    (heq : D.hyp k = D.hyp k') : k = k' := by
  have hF := (List.nodup_append.mp (D.nodup_all hnd)).1
  unfold List.Nodup at hF
  have H := (List.pairwise_flatMap.mp hF).2
  rw [List.pairwise_iff_getElem] at H
  have h1 := (D.half_edge hk hh).1
  have h2 := (D.half_edge hk' hh').1
  have hkR : k < D.R.length := by rw [D.R_len]; exact hk
  have hkR' : k' < D.R.length := by rw [D.R_len]; exact hk'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkR] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkR'] at h2
  simp only [Option.getD_some] at h1 h2
  refine Classical.byContradiction fun hne => ?_
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := H k k' hkR hkR' hlt
    try simp only at this
    rw [h1, h2] at this
    exact this _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) heq
  · have := H k' k hkR' hkR hlt
    try simp only at this
    rw [h1, h2] at this
    exact this _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) heq.symm

theorem flat_Lc_disj (hnd : c.Nodup) {h : SHyper} (h1 : h ∈ D.R.flatMap Prod.snd)
    (h2 : h ∈ D.Lc) : False :=
  (List.nodup_append.mp (D.nodup_all hnd)).2.2 h h1 h h2 rfl

theorem φ_lt {i : Nat} (hi : i < s.nodes.length) : D.φ i < fs.length :=
  facs_lt D.perm hi (self_mem_nodeFacs i)

theorem φ_inj {i j : Nat} (hi : i < s.nodes.length) (hj : j < s.nodes.length)
    (h : D.φ i = D.φ j) : i = j :=
  nodeFacs_disj D.perm hi hj (self_mem_nodeFacs i) (h ▸ self_mem_nodeFacs j)

end RealData

/-- **A pattern quiver placed on a skeleton.** -/
structure SkPat (s : Skeleton) (Γ : OSQ) where
  nV : Nat
  node : Nat → Nat
  virt : Nat → Bool
  sk : Nat → Nat
  fwd : Nat → Bool
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < nV ∧ Γ.esp e < nV
  vdim : ∀ v < nV, virt v = true → Γ.dim v = 1 ∧ Γ.so v = true
  node_lt : ∀ v < nV, virt v = false → node v < s.nodes.length ∧ kindAt s (node v) ≠ .so4
  sk_lt : ∀ e < Γ.ne, virt (Γ.eso e) = false → sk e < s.edges.length ∧
    (s.edges.getD (sk e) dE).half = true ∧
    (if fwd e then (s.edges.getD (sk e) dE).a = node (Γ.eso e) ∧
        (s.edges.getD (sk e) dE).b = node (Γ.esp e)
      else (s.edges.getD (sk e) dE).b = node (Γ.eso e) ∧
        (s.edges.getD (sk e) dE).a = node (Γ.esp e))
  sk_inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, virt (Γ.eso e) = false → virt (Γ.eso e') = false →
    sk e = sk e' → e = e'
  leaf_inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, virt (Γ.eso e) = true → virt (Γ.eso e') = true →
    node (Γ.esp e) = node (Γ.esp e') → e = e'

namespace SkPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper}
  (D : RealData s fs c) (P : SkPat s Γ)

theorem esp_real {e : Nat} (he : e < Γ.ne) : P.virt (Γ.esp e) = false := by
  cases h : P.virt (Γ.esp e)
  · rfl
  · have := (P.vdim _ (P.bnd e he).2 h).2
    have h2 := (P.wf.edge_types e he).2
    rw [this] at h2; exact absurd h2 (by decide)

/-- Slot of a pattern node. -/
def slot (v : Nat) : Nat := if P.virt v then fs.length else D.φ (P.node v)

/-- Leaf data: a local `½□` at the `USp` end of every leaf edge, with the node's weight. -/
def Leaves (wt : Nat → List Nat) : Prop :=
  ∀ e < Γ.ne, P.virt (Γ.eso e) = true → ∃ h ∈ D.Lc,
    LocalAt (gaugeOf fs) h (D.φ (P.node (Γ.esp e))) ∧ wAt h (D.φ (P.node (Γ.esp e))) = wt (Γ.esp e)

open Classical in
/-- The hyper of a pattern edge. -/
noncomputable def hypOf {wt : Nat → List Nat} (hleaf : P.Leaves D wt) (e : Nat) : SHyper :=
  if h : e < Γ.ne ∧ P.virt (Γ.eso e) = true then (hleaf e h.1 h.2).choose else D.hyp (P.sk e)

theorem hypOf_leaf {wt : Nat → List Nat} (hleaf : P.Leaves D wt) {e : Nat} (he : e < Γ.ne)
    (hv : P.virt (Γ.eso e) = true) :
    P.hypOf D hleaf e ∈ D.Lc ∧ LocalAt (gaugeOf fs) (P.hypOf D hleaf e) (D.φ (P.node (Γ.esp e))) ∧
      wAt (P.hypOf D hleaf e) (D.φ (P.node (Γ.esp e))) = wt (Γ.esp e) := by
  unfold hypOf; rw [dif_pos ⟨he, hv⟩]; exact (hleaf e he hv).choose_spec

theorem hypOf_edge {wt : Nat → List Nat} (hleaf : P.Leaves D wt) {e : Nat}
    (hv : P.virt (Γ.eso e) = false) : P.hypOf D hleaf e = D.hyp (P.sk e) := by
  unfold hypOf; rw [dif_neg (fun h => by rw [h.2] at hv; exact absurd hv (by decide))]

theorem gaugeOf_len : (gaugeOf fs).length = fs.length := by simp [gaugeOf]

/-- The hyper of a non-leaf edge is a 2-gon at the slots of its ends. -/
theorem gon_edge {e : Nat} (he : e < Γ.ne) (hv : P.virt (Γ.eso e) = false) :
    Valid (gaugeOf fs) (D.hyp (P.sk e)) ∧
    Gon2 (gaugeOf fs) (D.hyp (P.sk e)) (P.slot D (Γ.eso e)) (P.slot D (Γ.esp e)) := by
  obtain ⟨hk, hh, hor⟩ := P.sk_lt e he hv
  have hv2 := P.esp_real he
  obtain ⟨_, hEH⟩ := D.half_edge hk hh
  have hb1 := P.node_lt _ (P.bnd e he).1 hv
  have hb2 := P.node_lt _ (P.bnd e he).2 hv2
  unfold slot; rw [hv, hv2]; simp only [Bool.false_eq_true, if_false]
  refine ⟨hEH.1, ?_⟩
  have hEH2 := hEH.2
  split at hor
  · rw [hor.2] at hEH2; rw [if_neg hb2.2] at hEH2
    have := hEH2.1; rw [hor.1] at this; exact this
  · rw [hor.1] at hEH2; rw [if_neg hb1.2] at hEH2
    have := hEH2.1; rw [hor.2] at this; exact this.symm

/-- **The content-level placement of a skeleton pattern.** -/
noncomputable def toCPat (hff : FlavorFree fs c) (wt : Nat → List Nat) (hleaf : P.Leaves D wt)
    (hw : ∀ e < Γ.ne, P.virt (Γ.eso e) = false →
      wAt (D.hyp (P.sk e)) (D.φ (P.node (Γ.eso e))) = wt (Γ.eso e) ∧
      wAt (D.hyp (P.sk e)) (D.φ (P.node (Γ.esp e))) = wt (Γ.esp e))
    (hrole : ∀ v < P.nV, P.virt v = false →
      RoleModel (fs.getD (D.φ (P.node v)) .G2) (wt v) (Γ.so v) (Γ.dim v)) : CPat Γ fs c where
  nV := P.nV
  slot := P.slot D
  wt := wt
  hyp := P.hypOf D hleaf
  wf := P.wf
  bnd := P.bnd
  slot_le := fun v hv => by
    unfold slot
    cases hvv : P.virt v
    · simp only [Bool.false_eq_true, if_false]; exact Nat.le_of_lt (D.φ_lt (P.node_lt v hv hvv).1)
    · simp
  virt := fun v hv hs => by
    unfold slot at hs
    cases hvv : P.virt v
    · rw [hvv] at hs; simp only [Bool.false_eq_true, if_false] at hs
      have := D.φ_lt (P.node_lt v hv hvv).1; omega
    · exact P.vdim v hv hvv
  mem := fun e he => by
    cases hv : P.virt (Γ.eso e)
    · rw [P.hypOf_edge D hleaf hv]
      obtain ⟨hk, hh, _⟩ := P.sk_lt e he hv
      exact D.mem_c_of_flat (D.hyp_mem_flat hk hh)
    · exact D.mem_c_of_Lc (P.hypOf_leaf D hleaf he hv).1
  inj := fun e he e' he' heq => by
    cases hv : P.virt (Γ.eso e) <;> cases hv' : P.virt (Γ.eso e')
    · rw [P.hypOf_edge D hleaf hv, P.hypOf_edge D hleaf hv'] at heq
      obtain ⟨hk, hh, _⟩ := P.sk_lt e he hv
      obtain ⟨hk', hh', _⟩ := P.sk_lt e' he' hv'
      exact P.sk_inj e he e' he' hv hv' (D.hyp_inj hff.2 hk hk' hh hh' heq)
    · rw [P.hypOf_edge D hleaf hv] at heq
      obtain ⟨hk, hh, _⟩ := P.sk_lt e he hv
      exact (D.flat_Lc_disj hff.2 (D.hyp_mem_flat hk hh)
        (heq ▸ (P.hypOf_leaf D hleaf he' hv').1)).elim
    · rw [P.hypOf_edge D hleaf hv'] at heq
      obtain ⟨hk, hh, _⟩ := P.sk_lt e' he' hv'
      exact (D.flat_Lc_disj hff.2 (D.hyp_mem_flat hk hh)
        (heq.symm ▸ (P.hypOf_leaf D hleaf he hv).1)).elim
    · obtain ⟨_, hl, _⟩ := P.hypOf_leaf D hleaf he hv
      obtain ⟨_, hl', _⟩ := P.hypOf_leaf D hleaf he' hv'
      rw [heq] at hl
      have hb := P.node_lt _ (P.bnd e he).2 (P.esp_real he)
      have hb' := P.node_lt _ (P.bnd e' he').2 (P.esp_real he')
      have hφ : D.φ (P.node (Γ.esp e)) = D.φ (P.node (Γ.esp e')) := by
        refine Classical.byContradiction fun hne => ?_
        exact hl'.2.1 (hl.2.2 _ (by rw [gaugeOf_len]; exact (by
          have := hl'.1; rw [gaugeOf_len] at this; exact this)) (Ne.symm hne))
      exact P.leaf_inj e he e' he' hv hv' (D.φ_inj hb.1 hb'.1 hφ)
  ends := fun e he => by
    cases hv : P.virt (Γ.eso e)
    · exact (P.gon_edge D he hv).2.1
    · unfold slot; rw [hv, P.esp_real he]; simp only [if_true, Bool.false_eq_true, if_false]
      have := D.φ_lt (P.node_lt _ (P.bnd e he).2 (P.esp_real he)).1; omega
  valid := fun e he => by
    cases hv : P.virt (Γ.eso e)
    · rw [P.hypOf_edge D hleaf hv]; exact (P.gon_edge D he hv).1
    · exact (D.loc _ (P.hypOf_leaf D hleaf he hv).1).1
  half := fun e he => hff.1 _ (by
    cases hv : P.virt (Γ.eso e)
    · rw [P.hypOf_edge D hleaf hv]
      obtain ⟨hk, hh, _⟩ := P.sk_lt e he hv
      exact D.mem_c_of_flat (D.hyp_mem_flat hk hh)
    · exact D.mem_c_of_Lc (P.hypOf_leaf D hleaf he hv).1)
  w_so := fun e he hs => by
    cases hv : P.virt (Γ.eso e)
    · rw [P.hypOf_edge D hleaf hv]; unfold slot; rw [hv]; exact (hw e he hv).1
    · unfold slot at hs; rw [hv] at hs; simp at hs
  w_sp := fun e he _ => by
    cases hv : P.virt (Γ.eso e)
    · rw [P.hypOf_edge D hleaf hv]; unfold slot; rw [P.esp_real he]; exact (hw e he hv).2
    · unfold slot; rw [P.esp_real he]; exact (P.hypOf_leaf D hleaf he hv).2.2
  triv := fun e he b hb h1 h2 => by
    cases hv : P.virt (Γ.eso e)
    · rw [P.hypOf_edge D hleaf hv]
      exact (P.gon_edge D he hv).2.2.2.2.2.2 b (by rw [gaugeOf_len]; exact hb) h1 h2
    · have hl := (P.hypOf_leaf D hleaf he hv).2.1
      unfold slot at h2; rw [P.esp_real he] at h2
      exact hl.2.2 b (by rw [gaugeOf_len]; exact hb) h2
  role := fun v hv hs => by
    unfold slot at hs ⊢
    cases hvv : P.virt v
    · simp only [hvv, Bool.false_eq_true, if_false]; exact hrole v hv hvv
    · simp [hvv] at hs

/-- **Skeleton-level bridge (ordinary witness).** -/
theorem ofWitness (hff : FlavorFree fs c) (wt : Nat → List Nat) (hleaf : P.Leaves D wt)
    (hw : ∀ e < Γ.ne, P.virt (Γ.eso e) = false →
      wAt (D.hyp (P.sk e)) (D.φ (P.node (Γ.eso e))) = wt (Γ.eso e) ∧
      wAt (D.hyp (P.sk e)) (D.φ (P.node (Γ.esp e))) = wt (Γ.esp e))
    (hrole : ∀ v < P.nV, P.virt v = false →
      RoleModel (fs.getD (D.φ (P.node v)) .G2) (wt v) (Γ.so v) (Γ.dim v))
    (W : Witness GI Γ) : HasHiggsWitness fs c :=
  (P.toCPat D hff wt hleaf hw hrole).ofWitness W

end SkPat

end N2.HU
