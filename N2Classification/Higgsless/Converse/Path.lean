import N2Classification.Higgsless.Witness.Quiver

/-!
# Converse direction, layer 1: path matrices and the preprojective relations

For an orthosymplectic quiver `q` and a configuration `Q`, the *arrow matrix* of a step `s` is
`cvA s = X_s · P_{tgt s}` (a `dim (src s) × dim (tgt s)` matrix), and the *path matrix* of a list
of steps is the product `cvP [s₁, …, sₖ] = cvA s₁ ⋯ cvA sₖ` (`cvP [] = 1`).

* `cv_rel_zero`: on an F-flat configuration of a well-formed quiver, at every node `v`,
  `Σ_{s : src s = v} cvA s · cvA (rev s) = 0`.  These are the relations of the preprojective
  algebra of the underlying graph (with all signs `+`, which is equivalent to the usual signed
  relations for a bipartite graph): the F-terms say exactly that the path algebra of the doubled
  graph acts on the configuration through the preprojective algebra.
* `cv_wtrace_eq`: every closed-walk invariant is the trace of a path matrix,
  `wtrace q Q s ss = tr (cvP (s :: ss))`.
* `cvP_append`: path matrices are multiplicative.
-/

namespace N2.HW

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- The zero matrix. -/
def zm : Mat R := fun _ _ => 0

/-- Matrix sum. -/
def madd (A B : Mat R) : Mat R := fun i j => A i j + B i j

/-- Arrow matrix of a step: `X_s · P_{tgt s}`. -/
def cvA (q : OSQ) (Q : Config R) (s : Step) : Mat R :=
  mmul (q.dim (s.tgt q)) (X Q s) (Pf q (s.tgt q))

/-- Path matrix. -/
def cvP (q : OSQ) (Q : Config R) : List Step → Mat R
  | [] => one
  | s :: ss => mmul (q.dim (s.tgt q)) (cvA q Q s) (cvP q Q ss)

/-- A walk starting at `v` (all edges in range). -/
def cvWalk (q : OSQ) : Nat → List Step → Prop
  | _, [] => True
  | v, s :: ss => s.e < q.ne ∧ s.src q = v ∧ cvWalk q (s.tgt q) ss

/-- End node of a walk. -/
def cvEnd (q : OSQ) : Nat → List Step → Nat
  | v, [] => v
  | _, s :: ss => cvEnd q (s.tgt q) ss

/-- The reverse step. -/
def Step.rev (s : Step) : Step := ⟨s.e, !s.fwd⟩

/-- The relation (preprojective element) at node `v`:
`Σ_e [eso e = v] A(e,→) A(e,←) + [esp e = v] A(e,←) A(e,→)`. -/
def cvRel (q : OSQ) (Q : Config R) (v : Nat) : Mat R := fun a b =>
  fsum q.ne (fun e =>
    (if q.eso e = v then mmul (q.dim (q.esp e)) (cvA q Q ⟨e, true⟩) (cvA q Q ⟨e, false⟩) a b
      else 0) +
    (if q.esp e = v then mmul (q.dim (q.eso e)) (cvA q Q ⟨e, false⟩) (cvA q Q ⟨e, true⟩) a b
      else 0))

theorem mmul_zm_right (k : Nat) (A : Mat R) : mmul k A zm = zm := by
  funext i j; unfold mmul zm; exact fsum_eq_zero k (fun _ _ => by grind)

theorem mmul_zm_left (k : Nat) (A : Mat R) : mmul k zm A = zm := by
  funext i j; unfold mmul zm; exact fsum_eq_zero k (fun _ _ => by grind)

theorem mmul_madd_left (k : Nat) (A B C : Mat R) :
    mmul k (madd A B) C = madd (mmul k A C) (mmul k B C) := by
  funext i j; unfold mmul madd; rw [← fsum_add]; exact fsum_congr k (fun _ _ => by grind)

theorem mmul_madd_right (k : Nat) (A B C : Mat R) :
    mmul k A (madd B C) = madd (mmul k A B) (mmul k A C) := by
  funext i j; unfold mmul madd; rw [← fsum_add]; exact fsum_congr k (fun _ _ => by grind)

theorem MEq.madd {r c : Nat} {A A' B B' : Mat R} (h1 : MEq r c A A') (h2 : MEq r c B B') :
    MEq r c (madd A B) (madd A' B') := by
  intro i hi j hj; unfold HW.madd; rw [h1 i hi j hj, h2 i hi j hj]

/-- `mmul` distributes over a finite sum of matrices. -/
theorem mmul_fsum_left (k n : Nat) (F : Nat → Mat R) (C : Mat R) :
    mmul k (fun a b => fsum n (fun e => F e a b)) C =
      fun a b => fsum n (fun e => mmul k (F e) C a b) := by
  funext a b; unfold mmul
  dsimp only
  rw [fsum_comm n k]
  exact fsum_congr k (fun l _ => (fsum_mul_right n (C l b) _).symm)

theorem mmul_fsum_right (k n : Nat) (A : Mat R) (F : Nat → Mat R) :
    mmul k A (fun a b => fsum n (fun e => F e a b)) =
      fun a b => fsum n (fun e => mmul k A (F e) a b) := by
  funext a b; unfold mmul
  dsimp only
  rw [fsum_comm n k]
  exact fsum_congr k (fun l _ => (fsum_mul_left n (A a l) _).symm)

/-! ## The relations from F-flatness -/

theorem cv_rel_term (q : OSQ) (hq : q.WF) (Q : Config R) (v e : Nat) (he : e < q.ne) :
    MEq (q.dim v) (q.dim v)
      (fun a b => (if q.eso e = v then mmul (q.dim (q.esp e)) (cvA q Q ⟨e, true⟩)
          (cvA q Q ⟨e, false⟩) a b else 0) +
        (if q.esp e = v then mmul (q.dim (q.eso e)) (cvA q Q ⟨e, false⟩)
          (cvA q Q ⟨e, true⟩) a b else 0))
      (mmul (q.dim v) (emom q Q v e) (Pf q v)) := by
  have ht := hq.edge_types e he
  intro a ha b hb
  by_cases h1 : q.eso e = v
  · subst h1
    have h2 : q.esp e ≠ q.eso e := by
      intro h; have h3 := ht.2; rw [h, ht.1] at h3; cases h3
    simp only [h2, if_true, if_false]
    have eA1 : cvA q Q ⟨e, true⟩ = mmul (q.dim (q.esp e)) (Q e) Jm := by
      unfold cvA Step.tgt X Pf; simp [ht.2]
    have eA2 : cvA q Q ⟨e, false⟩ = mmul (q.dim (q.eso e)) (tp (Q e)) one := by
      unfold cvA Step.tgt X Pf; simp [ht.1]
    have hPv : (Pf q (q.eso e) : Mat R) = one := by unfold Pf; simp [ht.1]
    rw [eA1, eA2, hPv]
    rw [mmul_one (q.dim (q.eso e)) (q.dim (q.eso e)) (emom q Q (q.eso e) e) a ha b hb]
    unfold emom
    simp only [h2, if_true, if_false]
    have h3 := mmul_congr (MEq.refl (q.dim (q.eso e)) (q.dim (q.esp e))
        (mmul (q.dim (q.esp e)) (Q e) Jm))
      (mmul_one (q.dim (q.esp e)) (q.dim (q.eso e)) (tp (Q e)))
    rw [h3 a ha b hb]
  · by_cases h2 : q.esp e = v
    · subst h2
      simp only [h1, if_true, if_false]
      have eA1 : cvA q Q ⟨e, true⟩ = mmul (q.dim (q.esp e)) (Q e) Jm := by
        unfold cvA Step.tgt X Pf; simp [ht.2]
      have eA2 : cvA q Q ⟨e, false⟩ = mmul (q.dim (q.eso e)) (tp (Q e)) one := by
        unfold cvA Step.tgt X Pf; simp [ht.1]
      have hPv : (Pf q (q.esp e) : Mat R) = Jm := by unfold Pf; simp [ht.2]
      rw [eA1, eA2, hPv]
      unfold emom
      simp only [h1, if_true, if_false]
      have e1 : mmul (q.dim (q.esp e))
          (fun a b => 0 + mmul (q.dim (q.eso e)) (tp (Q e)) (Q e) a b) Jm
          = mmul (q.dim (q.esp e)) (mmul (q.dim (q.eso e)) (tp (Q e)) (Q e)) Jm := by
        congr 1; funext x y; grind
      rw [e1]
      have h3 := mmul_congr (r := q.dim (q.esp e)) (k := q.dim (q.eso e)) (c := q.dim (q.esp e))
        (mmul_one (q.dim (q.esp e)) (q.dim (q.eso e)) (tp (Q e)))
        (MEq.refl _ _ (mmul (q.dim (q.esp e)) (Q e) Jm))
      rw [h3 a ha b hb, ← mmul_assoc]; grind
    · simp only [h1, h2, if_false]
      unfold emom; simp only [h1, h2, if_false]
      unfold mmul; rw [fsum_eq_zero _ (fun _ _ => by grind)]; grind

/-- **The preprojective relations hold on the F-flat locus.** -/
theorem cv_rel_zero (q : OSQ) (hq : q.WF) (Q : Config R) (hQ : FFlat q Q) (v : Nat) :
    MEq (q.dim v) (q.dim v) (cvRel q Q v) zm := by
  intro a ha b hb
  unfold cvRel
  rw [fsum_congr q.ne (fun e he => cv_rel_term q hq Q v e he a ha b hb)]
  have : fsum q.ne (fun e => mmul (q.dim v) (emom q Q v e) (Pf q v) a b) =
      mmul (q.dim v) (mom q Q v) (Pf q v) a b := by
    unfold mom; rw [mmul_fsum_left]
  rw [this]
  unfold mmul zm
  exact fsum_eq_zero _ (fun l hl => by rw [hQ v a ha l hl]; grind)

/-! ## Multiplicativity, closed walks -/

theorem cvEnd_append (q : OSQ) : ∀ (v : Nat) (ss tt : List Step),
    cvEnd q v (ss ++ tt) = cvEnd q (cvEnd q v ss) tt := by
  intro v ss; induction ss generalizing v with
  | nil => intro _; rfl
  | cons s ss ih => intro tt; exact ih _ tt

theorem cvWalk_append (q : OSQ) : ∀ (v : Nat) (ss tt : List Step),
    cvWalk q v (ss ++ tt) ↔ cvWalk q v ss ∧ cvWalk q (cvEnd q v ss) tt := by
  intro v ss; induction ss generalizing v with
  | nil => intro _; simp [cvWalk, cvEnd]
  | cons s ss ih => intro tt; simp only [List.cons_append, cvWalk, cvEnd, ih, and_assoc]

theorem cvP_append (q : OSQ) (Q : Config R) : ∀ (v : Nat) (ss tt : List Step),
    cvWalk q v ss →
    MEq (q.dim v) (q.dim (cvEnd q (cvEnd q v ss) tt)) (cvP q Q (ss ++ tt))
      (mmul (q.dim (cvEnd q v ss)) (cvP q Q ss) (cvP q Q tt)) := by
  intro v ss; induction ss generalizing v with
  | nil => intro tt _; exact (one_mmul _ _ _).symm
  | cons s ss ih =>
    intro tt hw
    obtain ⟨_, hs, hw'⟩ := hw
    simp only [List.cons_append, cvP, cvEnd]
    rw [mmul_assoc]
    rw [← hs]
    exact mmul_congr (MEq.refl _ _ _) (ih (s.tgt q) tt hw')

/-- `Zw · P_last = cvP`. -/
theorem cv_Zw_eq (q : OSQ) (Q : Config R) : ∀ (s : Step) (ss : List Step), Chain q s ss →
    MEq (q.dim (s.src q)) (q.dim (lastTgt q s ss))
      (mmul (q.dim (lastTgt q s ss)) (Zw q Q s ss) (Pf q (lastTgt q s ss))) (cvP q Q (s :: ss)) := by
  intro s ss; induction ss generalizing s with
  | nil =>
    intro _
    simp only [Zw, lastTgt, cvP]
    exact (mmul_one _ _ _).symm
  | cons t ts ih =>
    intro hc
    have h := ih t hc.2
    simp only [Zw, lastTgt]
    show MEq _ _ _ (mmul _ (cvA q Q s) (cvP q Q (t :: ts)))
    unfold pm
    rw [mmul_assoc, mmul_assoc]
    unfold cvA
    rw [mmul_assoc]
    rw [← hc.1] at h
    exact mmul_congr (MEq.refl _ _ _) (mmul_congr (MEq.refl _ _ _) h)

/-- **Closed-walk invariants are traces of path matrices.** -/
theorem cv_wtrace_eq (q : OSQ) (Q : Config R) (s : Step) (ss : List Step)
    (hch : Chain q s ss) (hc : lastTgt q s ss = s.src q) :
    wtrace q Q s ss = tr (q.dim (s.src q)) (cvP q Q (s :: ss)) := by
  unfold wtrace pm
  rw [tr_mmul_comm]
  have h := cv_Zw_eq q Q s ss hch
  rw [hc] at h
  exact tr_congr h

theorem cvWalk_of_chain (q : OSQ) : ∀ (s : Step) (ss : List Step),
    s.e < q.ne → (∀ t ∈ ss, t.e < q.ne) → Chain q s ss → cvWalk q (s.src q) (s :: ss) ∧
      cvEnd q (s.src q) (s :: ss) = lastTgt q s ss := by
  intro s ss; induction ss generalizing s with
  | nil => intro hs _ _; exact ⟨⟨hs, rfl, trivial⟩, rfl⟩
  | cons t ts ih =>
    intro hs hts hc
    obtain ⟨h1, h2⟩ := ih t (hts t (List.mem_cons_self ..))
      (fun u hu => hts u (List.mem_cons_of_mem _ hu)) hc.2
    refine ⟨⟨hs, rfl, ?_⟩, ?_⟩
    · rw [hc.1]; exact h1
    · exact h2

end

end N2.HW
