import N2Classification.Higgsless.Witness.Cert

/-!
# Witnesses for quivers with special gauge nodes (`ex_` framework)

Flavor-free theories contain gauge nodes that act on their half-hypers through more than one
representation, or through a representation that is not the defining one of a classical group:
`USp(4) ≅ Spin(5)` on `𝟒` and `𝟓`, `SU(2) ≅ Spin(3)` on `𝟐` and `𝟑`, `Spin(7)` on `𝟖` (and `𝟕`),
`G₂ ⊂ SO(7)` on `𝟕`, …  Such a node is modelled by a list of **copies**: nodes of an `OSQ`, each
of `SO` type (invariant form `δ`) or `USp` type (invariant form `Jm`), carrying the edges
(half-hypers) in which the node acts through that representation, together with an explicit
basis `T₀, …, T_{ng-1}` of the Lie algebra, represented on copy `c` by a matrix `ρ_c(T_k)`
(`SNode.gen i k`, `i` = position of the copy in `SNode.cs`).

`ρ_c(T)` acts on the row index of the edge matrices at an `SO` copy (`Q ↦ ρ Q`) and on the column
index at a `USp` copy (`Q ↦ Q ρᵀ`).  The holomorphic moment map of `T` on the half-hypers
`x ∈ V ⊗ W` with symplectic form `Ω(x, y) = tr(x J yᵀ)` is `μ(T) = ½ Ω(T x, x)`, i.e.
`½ tr(ρ(T) · Q J Qᵀ)` for the `V` (`SO`) factor and `½ tr(ρ(T)ᵀ J · Qᵀ Q)` for the `W` (`USp`)
factor.  Summing over the edges and copies, the F-term of the special node is
`SNode.F k = ∑_c tr(Π_c(T_k) · mom c) = 0` for every `k`, with `Π = ρ` at `SO` copies and
`Π = ρᵀ Jm` at `USp` copies (`SNode.pi`).  This is the full moment map of the node provided
(i) each `ρ_c` is a representation with the **same** structure constants (so `⊕_c ρ_c` is a
representation of one Lie algebra), (ii) the `T_k` are a basis (linearly independent, `ng` =
dimension of the algebra), (iii) `ρ_c(T)` preserves the invariant form of the copy.  These are
checked for each node model in `Witness/ExModels.lean`.

Closed-walk invariants (`wtrace`) are invariant under `∏ O × ∏ Sp` of all the copies, which
contains the image of the gauge group (by (iii)), so they are gauge invariant; `ExWitness` is a
certificate exactly as `Witness` (`Witness/Cert.lean`).  `ExWitness.ofEmb` is the subquiver lemma
(with padding at the ordinary nodes; special copies are mapped to copies of the same model, with
the same dimension).
-/

namespace N2.HW

/-- A special gauge node: its copies (nodes of the `OSQ`), the number of generators and the
generator matrices (`gen i k` = generator `k` on the `i`-th copy). -/
structure SNode where
  cs : List Nat
  ng : Nat
  gen : Nat → Nat → Mat GI

namespace SNode

/-- The `i`-th copy. -/
abbrev c (sn : SNode) (i : Nat) : Nat := sn.cs.getD i 0

/-- Pairing matrix of generator `k` on copy `i`: `ρ` (`SO` copy) or `ρᵀ Jm` (`USp` copy). -/
def pi (q : OSQ) (sn : SNode) (i k : Nat) : Mat GI :=
  if q.so (sn.c i) then sn.gen i k else mmul (q.dim (sn.c i)) (tp (sn.gen i k)) Jm

/-- The F-term of generator `k`. -/
def F (q : OSQ) (Q : Config GI) (sn : SNode) (k : Nat) : GI :=
  fsum sn.cs.length (fun i =>
    tr (q.dim (sn.c i)) (mmul (q.dim (sn.c i)) (sn.pi q i k) (mom q Q (sn.c i))))

end SNode

/-- A Higgs-branch certificate for an `OSQ` whose nodes are ordinary (`std v = true`, full
F-term `mom v = 0`) or copies of the special nodes `sns`. -/
structure ExWitness (Γ : OSQ) (std : Nat → Bool) (sns : List SNode) where
  Q : Config GI
  s : Step
  ss : List Step
  flat : ∀ v, std v = true → ∀ a < Γ.dim v, ∀ b < Γ.dim v, mom Γ Q v a b = 0
  sflat : ∀ sn ∈ sns, ∀ k < sn.ng, sn.F Γ Q k = 0
  inΓ : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

/-- Bounded form of the ordinary F-terms (decidable). -/
theorem exflat_of_B {q : OSQ} {std : Nat → Bool} {nV : Nat} {Q : Config GI}
    (hb : ∀ e < q.ne, q.eso e < nV ∧ q.esp e < nV)
    (h : ∀ v < nV, std v = true → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0) :
    ∀ v, std v = true → ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0 := by
  intro v hs a ha b hb'
  by_cases hv : v < nV
  · exact h v hv hs a ha b hb'
  · unfold mom
    exact fsum_eq_zero _ (fun e he => by
      have h1 : q.eso e ≠ v := by have := (hb e he).1; omega
      have h2 : q.esp e ≠ v := by have := (hb e he).2; omega
      simp [emom, h1, h2]; grind)

/-! ## The subquiver lemma for `ExWitness` -/

namespace Emb
variable {P Γ : OSQ} (E : Emb P Γ)

/-- The moment map of `Γ` at a node that is not the image of an endpoint of a pattern edge
vanishes on `E.ext Q`. -/
theorem mom_ext_off (hP : P.WF) (Q : Config GI) (w : Nat)
    (hw : ∀ e < P.ne, E.φ (P.eso e) ≠ w ∧ E.φ (P.esp e) ≠ w) (a b : Nat) :
    mom Γ (E.ext Q) w a b = 0 := by
  rw [E.mom_ext]
  apply fsum_eq_zero
  intro e' he'
  rw [E.emom_ext_img hP Q w a b he']
  simp [(hw e' he').1, (hw e' he').2]; grind

/-- The moment map of `Γ` at the image of an endpoint `v` of a pattern edge is the padded
moment map of `P` at `v`. -/
theorem mom_ext_img (hP : P.WF) (hΓ : Γ.WF) (Q : Config GI) (v : Nat)
    (hv : ∃ e0 < P.ne, P.eso e0 = v ∨ P.esp e0 = v) (a b : Nat) :
    mom Γ (E.ext Q) (E.φ v) a b =
      if a < P.dim v ∧ b < P.dim v then mom P Q v a b else 0 := by
  rw [E.mom_ext]
  have tso : ∀ e < P.ne, Γ.so (E.φ (P.eso e)) = true := fun e he => by
    rw [← E.h_so e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).1
  have tsp : ∀ e < P.ne, Γ.so (E.φ (P.esp e)) = false := fun e he => by
    rw [← E.h_sp e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).2
  obtain ⟨e0, he0, hv0⟩ := hv
  rcases hv0 with hw | hw
  · subst hw
    have key : ∀ e' < P.ne, emom Γ (E.ext Q) (E.φ (P.eso e0)) (E.ψ e') a b =
        if a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) then emom P Q (P.eso e0) e' a b
        else 0 := by
      intro e' he'
      rw [E.emom_ext_img hP Q _ a b he']
      have n2 : E.φ (P.esp e') ≠ E.φ (P.eso e0) := by
        intro h; have := tsp e' he'; rw [h, tso e0 he0] at this; exact absurd this (by decide)
      have n3 : P.esp e' ≠ P.eso e0 := by
        intro h; have := (hP.edge_types e' he').2; rw [h, (hP.edge_types e0 he0).1] at this
        exact absurd this (by decide)
      simp only [n2, if_false]
      by_cases h4 : P.eso e' = P.eso e0
      · simp only [h4, if_true, emom, n3, pad]
        by_cases hab : a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) <;> simp [hab] <;> grind
      · have : E.φ (P.eso e') ≠ E.φ (P.eso e0) := fun h => h4 (E.φ_inj_so e' he' e0 he0 h)
        simp only [this, if_false, emom, h4, n3]
        by_cases hab : a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) <;> simp [hab] <;> grind
    rw [fsum_congr _ key]
    by_cases hab : a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0)
    · simp only [hab, and_self, if_true]; rfl
    · simp only [hab, if_false]; exact fsum_const_zero _
  · subst hw
    have key : ∀ e' < P.ne, emom Γ (E.ext Q) (E.φ (P.esp e0)) (E.ψ e') a b =
        if a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) then emom P Q (P.esp e0) e' a b
        else 0 := by
      intro e' he'
      rw [E.emom_ext_img hP Q _ a b he']
      have n2 : E.φ (P.eso e') ≠ E.φ (P.esp e0) := by
        intro h; have := tso e' he'; rw [h, tsp e0 he0] at this; exact absurd this (by decide)
      have n3 : P.eso e' ≠ P.esp e0 := by
        intro h; have := (hP.edge_types e' he').1; rw [h, (hP.edge_types e0 he0).2] at this
        exact absurd this (by decide)
      simp only [n2, if_false]
      by_cases h4 : P.esp e' = P.esp e0
      · simp only [h4, if_true, emom, n3, pad]
        by_cases hab : a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) <;> simp [hab] <;> grind
      · have : E.φ (P.esp e') ≠ E.φ (P.esp e0) := fun h => h4 (E.φ_inj_sp e' he' e0 he0 h)
        simp only [this, if_false, emom, h4, n3]
        by_cases hab : a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) <;> simp [hab] <;> grind
    rw [fsum_congr _ key]
    by_cases hab : a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0)
    · simp only [hab, and_self, if_true]; rfl
    · simp only [hab, if_false]; exact fsum_const_zero _

/-- The type of the image of an edge endpoint. -/
theorem so_img (hP : P.WF) (hΓ : Γ.WF) (v : Nat) (hv : ∃ e0 < P.ne, P.eso e0 = v ∨ P.esp e0 = v) :
    Γ.so (E.φ v) = P.so v := by
  obtain ⟨e0, he0, h | h⟩ := hv <;> subst h
  · rw [← E.h_so e0 he0, (hΓ.edge_types _ (E.ψ_lt e0 he0)).1, (hP.edge_types e0 he0).1]
  · rw [← E.h_sp e0 he0, (hΓ.edge_types _ (E.ψ_lt e0 he0)).2, (hP.edge_types e0 he0).2]

end Emb

/-- `sn'` (a special node of `Γ`) is the image of `sn` (a special node of `P`) under `E`:
same number of copies and generators, copies mapped positionally to copies of the same
dimension, same generator matrices, and every copy of `sn` is an endpoint of a pattern edge. -/
def SMatch {P Γ : OSQ} (E : Emb P Γ) (sn sn' : SNode) : Prop :=
  sn'.cs.length = sn.cs.length ∧ sn'.ng = sn.ng ∧
  ∀ i < sn.cs.length, sn'.c i = E.φ (sn.c i) ∧ P.dim (sn.c i) = Γ.dim (sn'.c i) ∧
    (∃ e0 < P.ne, P.eso e0 = sn.c i ∨ P.esp e0 = sn.c i) ∧
    ∀ k < sn.ng, ∀ a < P.dim (sn.c i), ∀ b < P.dim (sn.c i), sn'.gen i k a b = sn.gen i k a b

/-- `sn'` is untouched by the pattern: no pattern edge ends at one of its copies. -/
def SOff {P Γ : OSQ} (E : Emb P Γ) (sn' : SNode) : Prop :=
  ∀ i < sn'.cs.length, ∀ e < P.ne, E.φ (P.eso e) ≠ sn'.c i ∧ E.φ (P.esp e) ≠ sn'.c i

namespace ExWitness
variable {P Γ : OSQ} {stdP stdΓ : Nat → Bool} {snsP snsΓ : List SNode}

theorem pi_match {E : Emb P Γ} (hP : P.WF) (hΓ : Γ.WF) {sn sn' : SNode}
    (h : SMatch E sn sn') {i : Nat} (hi : i < sn.cs.length) {k : Nat} (hk : k < sn.ng)
    {a b : Nat} (ha : a < P.dim (sn.c i)) (hb : b < P.dim (sn.c i)) :
    sn'.pi Γ i k a b = sn.pi P i k a b := by
  obtain ⟨_, _, hc⟩ := h
  obtain ⟨hci, hdim, hend, hgen⟩ := hc i hi
  have hso : Γ.so (sn'.c i) = P.so (sn.c i) := by rw [hci]; exact E.so_img hP hΓ _ hend
  unfold SNode.pi
  rw [hso, ← hdim]
  cases P.so (sn.c i)
  · simp only [Bool.false_eq_true, if_false]
    unfold mmul tp
    exact fsum_congr _ (fun l hl => by rw [hgen k hk l hl a ha])
  · simp only [if_true]; exact hgen k hk a ha b hb

theorem F_match {E : Emb P Γ} (hP : P.WF) (hΓ : Γ.WF) (Q : Config GI) {sn sn' : SNode}
    (h : SMatch E sn sn') {k : Nat} (hk : k < sn.ng) : sn'.F Γ (E.ext Q) k = sn.F P Q k := by
  have h' := h
  obtain ⟨hl, _, hc⟩ := h'
  unfold SNode.F
  rw [hl]
  apply fsum_congr
  intro i hi
  obtain ⟨hci, hdim, hend, _⟩ := hc i hi
  rw [← hdim]
  unfold tr
  apply fsum_congr
  intro a ha
  unfold mmul
  apply fsum_congr
  intro b hb
  rw [hci, E.mom_ext_img hP hΓ Q _ hend b a]
  rw [if_pos ⟨hb, ha⟩, pi_match hP hΓ h hi hk ha hb]

theorem F_off {E : Emb P Γ} (hP : P.WF) (Q : Config GI) {sn' : SNode} (h : SOff E sn') (k : Nat) :
    sn'.F Γ (E.ext Q) k = 0 := by
  unfold SNode.F
  apply fsum_eq_zero
  intro i hi
  unfold tr mmul
  apply fsum_eq_zero; intro a _
  apply fsum_eq_zero; intro b _
  rw [E.mom_ext_off hP Q _ (fun e he => h i hi e he) b a]; grind

/-- **Subquiver lemma for `ExWitness`.**  Ordinary pattern nodes may map to ordinary or special
nodes of `Γ`; special pattern copies map to the matching special node of `Γ`; every special node
of `Γ` is either matched or untouched. -/
def ofEmb (hP : P.WF) (hΓ : Γ.WF) (E : Emb P Γ)
    (hstd : ∀ w, stdΓ w = true → (∀ e < P.ne, E.φ (P.eso e) ≠ w ∧ E.φ (P.esp e) ≠ w) ∨
      ∃ v, E.φ v = w ∧ stdP v = true ∧ ∃ e0 < P.ne, P.eso e0 = v ∨ P.esp e0 = v)
    (hsn : ∀ sn' ∈ snsΓ, SOff E sn' ∨ ∃ sn ∈ snsP, SMatch E sn sn')
    (W : ExWitness P stdP snsP) : ExWitness Γ stdΓ snsΓ where
  Q := E.ext W.Q
  s := E.mapS W.s
  ss := W.ss.map E.mapS
  flat := by
    intro w hw a ha b hb
    rcases hstd w hw with hoff | ⟨v, rfl, hv, hend⟩
    · exact E.mom_ext_off hP W.Q w hoff a b
    · rw [E.mom_ext_img hP hΓ W.Q v hend a b]
      split
      · next h => exact W.flat v hv a h.1 b h.2
      · rfl
  sflat := by
    intro sn' hsn' k hk
    rcases hsn sn' hsn' with hoff | ⟨sn, hsnP, hm⟩
    · exact F_off hP W.Q hoff k
    · have hk' : k < sn.ng := by rw [← hm.2.1]; exact hk
      rw [F_match hP hΓ W.Q hm hk']; exact W.sflat sn hsnP k hk'
  inΓ := ⟨E.ψ_lt _ W.inΓ.1, fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact E.ψ_lt _ (W.inΓ.2 u hu)⟩
  closed := E.closed_map W.s W.ss W.inΓ W.closed
  ne := by rw [E.wtrace_map hP hΓ W.Q W.s W.ss W.inΓ W.closed]; exact W.ne

/-- Every copy of `sn'` is either untouched by the pattern or the image of an ordinary pattern
node (e.g. an `SO(8)` pattern node mapped to one copy of a mixed `SO(8)` node of `Γ`). -/
def SStd {P Γ : OSQ} (E : Emb P Γ) (stdP : Nat → Bool) (sn' : SNode) : Prop :=
  ∀ i < sn'.cs.length, (∀ e < P.ne, E.φ (P.eso e) ≠ sn'.c i ∧ E.φ (P.esp e) ≠ sn'.c i) ∨
    ∃ v, E.φ v = sn'.c i ∧ stdP v = true ∧ ∃ e0 < P.ne, P.eso e0 = v ∨ P.esp e0 = v

theorem F_std {E : Emb P Γ} (hP : P.WF) (hΓ : Γ.WF) (W : ExWitness P stdP snsP) {sn' : SNode}
    (h : SStd E stdP sn') (k : Nat) : sn'.F Γ (E.ext W.Q) k = 0 := by
  unfold SNode.F
  apply fsum_eq_zero
  intro i hi
  unfold tr mmul
  apply fsum_eq_zero; intro a _
  apply fsum_eq_zero; intro b _
  rcases h i hi with hoff | ⟨v, hv, hs, hend⟩
  · rw [E.mom_ext_off hP W.Q _ hoff b a]; grind
  · rw [← hv, E.mom_ext_img hP hΓ W.Q v hend b a]
    split
    · next hab => rw [W.flat v hs b hab.1 a hab.2]; grind
    · grind

/-- `ofEmb` allowing, in addition, special nodes of `Γ` whose touched copies are images of
ordinary pattern nodes (`SStd`). -/
def ofEmb' (hP : P.WF) (hΓ : Γ.WF) (E : Emb P Γ)
    (hstd : ∀ w, stdΓ w = true → (∀ e < P.ne, E.φ (P.eso e) ≠ w ∧ E.φ (P.esp e) ≠ w) ∨
      ∃ v, E.φ v = w ∧ stdP v = true ∧ ∃ e0 < P.ne, P.eso e0 = v ∨ P.esp e0 = v)
    (hsn : ∀ sn' ∈ snsΓ, SStd E stdP sn' ∨ ∃ sn ∈ snsP, SMatch E sn sn')
    (W : ExWitness P stdP snsP) : ExWitness Γ stdΓ snsΓ where
  Q := E.ext W.Q
  s := E.mapS W.s
  ss := W.ss.map E.mapS
  flat := (ofEmb (snsΓ := []) hP hΓ E hstd (fun _ h => absurd h (by simp)) W).flat
  sflat := by
    intro sn' hsn' k hk
    rcases hsn sn' hsn' with hs | ⟨sn, hsnP, hm⟩
    · exact F_std hP hΓ W hs k
    · have hk' : k < sn.ng := by rw [← hm.2.1]; exact hk
      rw [F_match hP hΓ W.Q hm hk']; exact W.sflat sn hsnP k hk'
  inΓ := ⟨E.ψ_lt _ W.inΓ.1, fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact E.ψ_lt _ (W.inΓ.2 u hu)⟩
  closed := E.closed_map W.s W.ss W.inΓ W.closed
  ne := by rw [E.wtrace_map hP hΓ W.Q W.s W.ss W.inΓ W.closed]; exact W.ne

/-- An ordinary certificate is an `ExWitness` with no special nodes. -/
def _root_.N2.HW.Witness.toEx {Γ : OSQ} (W : Witness GI Γ) : ExWitness Γ (fun _ => true) [] where
  Q := W.Q
  s := W.s
  ss := W.ss
  flat := fun v _ => W.flat v
  sflat := fun _ h => absurd h (by simp)
  inΓ := W.inΓ
  closed := W.closed
  ne := W.ne

/-- **Leaf replacement (weakening).**  If the nodes `sn.cs` are ordinary in a certificate (full
F-term `mom = 0`), they may be declared copies of a special node `sn` (any generators: the F-term
of a subgroup `G ⊂ SO(N)` or `G ⊂ Sp(N)` is a projection of the full moment map, so it vanishes
when the full one does).  E.g. an `SO(7)` leaf becomes a `G₂` leaf, an `SO(8)` leaf an `SO(7)`
leaf acting through the spinor. -/
def weaken {Γ : OSQ} {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (sn : SNode) (hsn : ∀ i < sn.cs.length, std (sn.c i) = true)
    (std' : Nat → Bool) (hstd' : ∀ v, std' v = true → std v = true) :
    ExWitness Γ std' (sn :: sns) where
  Q := W.Q
  s := W.s
  ss := W.ss
  flat := fun v hv => W.flat v (hstd' v hv)
  sflat := by
    intro sn' hsn' k hk
    rcases List.mem_cons.1 hsn' with rfl | h
    · unfold SNode.F
      apply fsum_eq_zero
      intro i hi
      unfold tr mmul
      apply fsum_eq_zero; intro a ha
      apply fsum_eq_zero; intro b hb
      rw [W.flat _ (hsn i hi) b hb a ha]; grind
    · exact W.sflat sn' h k hk
  inΓ := W.inΓ
  closed := W.closed
  ne := W.ne

end ExWitness

end N2.HW
