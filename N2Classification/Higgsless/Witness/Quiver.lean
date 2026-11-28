import N2Classification.Higgsless.Witness.Basic

/-!
# Orthosymplectic quivers, F-terms, closed-walk invariants

An `OSQ` is a quiver whose nodes are `SO(dim v)` (`so v = true`) or `USp(dim v)` nodes, with a
list of half-hypermultiplets in bifundamentals `(□ SO, □ USp)` (`edges`, pairs
`(SO node, USp node)`).  A configuration `Q` assigns to edge number `e` a
`dim (SO end) × dim (USp end)` matrix `Q e` (row index: `SO` vector index `i`, column index:
`USp` index `a`, i.e. the half-hyper scalar `q^i_a`).  The invariant forms are `δ` (identity) on
`SO` nodes and the standard symplectic form `Jm` on `USp` nodes.

**F-terms** (paper, eq. (3.x) `eq:Fterms`, and `eq:moments`): the holomorphic moment map at a node
is the sum over the edges at that node of
* `Q J Qᵀ` (an antisymmetric `dim × dim` matrix, an element of `so(dim)`) at an `SO` node, and
* `Qᵀ Q` (a symmetric matrix, i.e. `Qᵀ Q J ∈ sp(dim)`) at a `USp` node.
`mom q Q v` is this sum; `FFlat q Q` says that it vanishes at every node.

**Closed-walk invariants** (paper, §3.6: every `O × USp` invariant is a polynomial in traces of
closed walks).  A step `⟨e, true⟩` goes from the `SO` end of `e` to its `USp` end and contributes
`Q e`; a step `⟨e, false⟩` goes back and contributes `Q eᵀ`.  Each passage through a node `v`
inserts `P v` (`1` at `SO`, `J` at `USp`).  For a closed walk `s :: ss` starting at `v₀`,
`wtrace = tr (P v₀ · X s · P v₁ · X s₁ ⋯)`.  `wtrace_gauge` proves invariance under
`Q e ↦ G (SO end) · Q e · G (USp end)ᵀ` whenever `Gᵥᵀ P v Gᵥ = P v` at every node, i.e. under
`∏ O(dᵥ, R) × ∏ Sp(dᵥ, R)` for any commutative ring `R` (in particular `ℂ`), hence under the
gauge group `∏ SO × ∏ USp`.  `wtrace_smul` proves homogeneity of degree `length`.
-/

namespace N2.HW

/-- An orthosymplectic quiver with half-bifundamentals. -/
structure OSQ where
  so : Nat → Bool
  dim : Nat → Nat
  edges : List (Nat × Nat)

namespace OSQ

/-- Number of edges. -/
def ne (q : OSQ) : Nat := q.edges.length
/-- The `SO` end of edge `e`. -/
def eso (q : OSQ) (e : Nat) : Nat := (q.edges.getD e (0, 0)).1
/-- The `USp` end of edge `e`. -/
def esp (q : OSQ) (e : Nat) : Nat := (q.edges.getD e (0, 0)).2

/-- Well-formedness: every edge joins an `SO` node to a `USp` node, `USp` dimensions are even. -/
structure WF (q : OSQ) : Prop where
  edge_types : ∀ e < q.ne, q.so (q.eso e) = true ∧ q.so (q.esp e) = false
  usp_even : ∀ v, q.so v = false → q.dim v % 2 = 0

end OSQ

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- A configuration: edge number `↦` matrix. -/
abbrev Config (R : Type) := Nat → Mat R

/-- Contribution of edge `e` to the moment map at node `v`. -/
def emom (q : OSQ) (Q : Config R) (v e : Nat) : Mat R := fun a b =>
  (if q.eso e = v then mmul (q.dim (q.esp e)) (mmul (q.dim (q.esp e)) (Q e) Jm) (tp (Q e)) a b
    else 0) +
  (if q.esp e = v then mmul (q.dim (q.eso e)) (tp (Q e)) (Q e) a b else 0)

/-- The holomorphic moment map (F-term) at node `v`. -/
def mom (q : OSQ) (Q : Config R) (v : Nat) : Mat R := fun a b =>
  fsum q.ne (fun e => emom q Q v e a b)

/-- All F-terms vanish. -/
def FFlat (q : OSQ) (Q : Config R) : Prop :=
  ∀ v, ∀ a < q.dim v, ∀ b < q.dim v, mom q Q v a b = 0

/-! ## Walks -/

/-- A step along edge `e`: `fwd = true` from the `SO` end to the `USp` end. -/
structure Step where
  e : Nat
  fwd : Bool
deriving DecidableEq, Repr

namespace Step
def src (q : OSQ) (s : Step) : Nat := if s.fwd then q.eso s.e else q.esp s.e
def tgt (q : OSQ) (s : Step) : Nat := if s.fwd then q.esp s.e else q.eso s.e
end Step

/-- The matrix of a step (`dim src × dim tgt`). -/
def X (Q : Config R) (s : Step) : Mat R := if s.fwd then Q s.e else tp (Q s.e)

/-- The invariant form at a node. -/
def Pf (q : OSQ) (v : Nat) : Mat R := if q.so v then one else Jm

/-- Multiply by the invariant form of `v` on the left. -/
def pm (q : OSQ) (v : Nat) (A : Mat R) : Mat R := mmul (q.dim v) (Pf q v) A

/-- `Z s [s₁, …] = X s · P · X s₁ · P ⋯ X sₖ` (a `dim (src s) × dim (tgt sₖ)` matrix). -/
def Zw (q : OSQ) (Q : Config R) : Step → List Step → Mat R
  | s, [] => X Q s
  | s, t :: ts => mmul (q.dim (s.tgt q)) (X Q s) (pm q (s.tgt q) (Zw q Q t ts))

/-- Last target of a walk. -/
def lastTgt (q : OSQ) : Step → List Step → Nat
  | s, [] => s.tgt q
  | _, t :: ts => lastTgt q t ts

/-- Consecutive steps. -/
def Chain (q : OSQ) : Step → List Step → Prop
  | _, [] => True
  | s, t :: ts => s.tgt q = t.src q ∧ Chain q t ts

/-- A closed walk. -/
def Closed (q : OSQ) (s : Step) (ss : List Step) : Prop :=
  Chain q s ss ∧ lastTgt q s ss = s.src q

/-- The closed-walk invariant `tr (P v₀ · Z)`. -/
def wtrace (q : OSQ) (Q : Config R) (s : Step) (ss : List Step) : R :=
  tr (q.dim (s.src q)) (pm q (s.src q) (Zw q Q s ss))

/-! ## Gauge invariance -/

/-- Gauge action: `Q e ↦ G (SO end) · Q e · G (USp end)ᵀ`. -/
def act (q : OSQ) (G : Nat → Mat R) (Q : Config R) : Config R := fun e =>
  mmul (q.dim (q.eso e)) (G (q.eso e)) (mmul (q.dim (q.esp e)) (Q e) (tp (G (q.esp e))))

/-- `G` preserves the invariant forms: `Gᵥᵀ P Gᵥ = P` at every node (`O(d)` at `SO` nodes,
`Sp(d)` at `USp` nodes). -/
def Preserves (q : OSQ) (G : Nat → Mat R) : Prop :=
  ∀ v, MEq (q.dim v) (q.dim v)
    (mmul (q.dim v) (tp (G v)) (mmul (q.dim v) (Pf q v) (G v))) (Pf q v)

theorem X_act (q : OSQ) (G : Nat → Mat R) (Q : Config R) (s : Step) :
    X (act q G Q) s =
      mmul (q.dim (s.src q)) (G (s.src q)) (mmul (q.dim (s.tgt q)) (X Q s) (tp (G (s.tgt q)))) := by
  unfold X act Step.src Step.tgt
  cases s.fwd
  · simp only [Bool.false_eq_true, if_false]
    rw [tp_mmul, tp_mmul, ← mmul_assoc]
    have : tp (tp (G (q.esp s.e))) = G (q.esp s.e) := rfl
    rw [this]
  · simp

/-- Core of the telescoping argument: `Z(G·Q) = G_{v₀} · Z(Q) · G_{last}ᵀ`. -/
theorem Zw_act (q : OSQ) (G : Nat → Mat R) (hG : Preserves q G) (Q : Config R) :
    ∀ (s : Step) (ss : List Step), Chain q s ss →
      MEq (q.dim (s.src q)) (q.dim (lastTgt q s ss)) (Zw q (act q G Q) s ss)
        (mmul (q.dim (s.src q)) (G (s.src q))
          (mmul (q.dim (lastTgt q s ss)) (Zw q Q s ss) (tp (G (lastTgt q s ss))))) := by
  intro s ss
  induction ss generalizing s with
  | nil =>
    intro _
    simp only [Zw, lastTgt]
    rw [X_act]
    exact MEq.refl _ _ _
  | cons t ts ih =>
    intro hc
    obtain ⟨hst, hc'⟩ := hc
    simp only [Zw, lastTgt]
    have ih' := ih t hc'
    generalize hv : s.tgt q = v at *
    generalize hw : lastTgt q t ts = w at *
    rw [← hst] at ih'
    rw [X_act, hv]
    generalize s.src q = u
    generalize hZ : Zw q Q t ts = Z at *
    generalize Zw q (act q G Q) t ts = Z' at *
    have hP := hG v
    unfold pm
    refine MEq.trans (B := mmul (q.dim v)
      (mmul (q.dim u) (G u) (mmul (q.dim v) (X Q s) (tp (G v))))
      (mmul (q.dim v) (Pf q v) (mmul (q.dim v) (G v) (mmul (q.dim w) Z (tp (G w))))))
      (mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _) ih')) ?_
    have e1 : mmul (q.dim v)
        (mmul (q.dim u) (G u) (mmul (q.dim v) (X Q s) (tp (G v))))
        (mmul (q.dim v) (Pf q v) (mmul (q.dim v) (G v) (mmul (q.dim w) Z (tp (G w)))))
        = mmul (q.dim u) (G u) (mmul (q.dim v) (X Q s)
            (mmul (q.dim v) (mmul (q.dim v) (tp (G v)) (mmul (q.dim v) (Pf q v) (G v)))
              (mmul (q.dim w) Z (tp (G w))))) := by
      simp only [mmul_assoc]
    have e2 : mmul (q.dim u) (G u) (mmul (q.dim w) (mmul (q.dim v) (X Q s)
        (mmul (q.dim v) (Pf q v) Z)) (tp (G w)))
        = mmul (q.dim u) (G u) (mmul (q.dim v) (X Q s)
            (mmul (q.dim v) (Pf q v) (mmul (q.dim w) Z (tp (G w))))) := by
      simp only [mmul_assoc]
    rw [e1, e2]
    exact mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _)
      (mmul_congr hP (MEq.refl _ _ _)))

/-- **Gauge invariance** of closed-walk invariants under `∏ O × ∏ Sp` (any commutative ring). -/
theorem wtrace_gauge (q : OSQ) (G : Nat → Mat R) (hG : Preserves q G) (Q : Config R)
    (s : Step) (ss : List Step) (hc : Closed q s ss) :
    wtrace q (act q G Q) s ss = wtrace q Q s ss := by
  obtain ⟨hch, hcl⟩ := hc
  have hZ := Zw_act q G hG Q s ss hch
  rw [hcl] at hZ
  unfold wtrace pm
  generalize s.src q = u at *
  rw [tr_congr (mmul_congr (MEq.refl _ _ _) hZ)]
  -- tr (P · (G Z Gᵀ)) = tr (Gᵀ P G Z) = tr (P Z)
  have e1 : mmul (q.dim u) (Pf q u) (mmul (q.dim u) (G u) (mmul (q.dim u) (Zw q Q s ss) (tp (G u))))
      = mmul (q.dim u) (mmul (q.dim u) (Pf q u) (mmul (q.dim u) (G u) (Zw q Q s ss))) (tp (G u)) := by
    simp only [mmul_assoc]
  rw [e1, tr_mmul_comm]
  have e2 : mmul (q.dim u) (tp (G u)) (mmul (q.dim u) (Pf q u) (mmul (q.dim u) (G u) (Zw q Q s ss)))
      = mmul (q.dim u) (mmul (q.dim u) (tp (G u)) (mmul (q.dim u) (Pf q u) (G u))) (Zw q Q s ss) := by
    simp only [mmul_assoc]
  rw [e2]
  exact tr_congr (mmul_congr (hG u) (MEq.refl _ _ _))

/-! ## Homogeneity -/

theorem X_smul (c : R) (Q : Config R) (s : Step) :
    X (fun e => msmul c (Q e)) s = msmul c (X Q s) := by
  unfold X; cases s.fwd <;> rfl

theorem Zw_smul (q : OSQ) (c : R) (Q : Config R) :
    ∀ (s : Step) (ss : List Step),
      Zw q (fun e => msmul c (Q e)) s ss = msmul (c ^ (ss.length + 1)) (Zw q Q s ss) := by
  intro s ss
  induction ss generalizing s with
  | nil =>
    simp only [Zw, X_smul, List.length_nil]
    congr 1; grind
  | cons t ts ih =>
    simp only [Zw, ih, pm, X_smul, mmul_smul_left, mmul_smul_right, msmul_msmul, List.length_cons]
    congr 1; grind

/-- Homogeneity: a closed-walk invariant of a walk with `k` steps has degree `k`. -/
theorem wtrace_smul (q : OSQ) (c : R) (Q : Config R) (s : Step) (ss : List Step) :
    wtrace q (fun e => msmul c (Q e)) s ss = c ^ (ss.length + 1) * wtrace q Q s ss := by
  unfold wtrace pm tr
  rw [Zw_smul, mmul_smul_right, ← fsum_mul_left]
  rfl

/-- Every closed-walk invariant vanishes at the origin. -/
theorem wtrace_zero (q : OSQ) (s : Step) (ss : List Step) :
    wtrace q (fun _ => (fun _ _ => (0 : R))) s ss = 0 := by
  have h := wtrace_smul q (0 : R) (fun _ => fun _ _ => (0 : R)) s ss
  have e : (fun _ => msmul (0 : R) (fun (_ : Nat) (_ : Nat) => (0 : R))) =
      (fun (_ : Nat) => (fun (_ : Nat) (_ : Nat) => (0 : R))) := by
    funext _ _ _; unfold msmul; grind
  rw [e] at h
  rw [h]; grind

end

end N2.HW
