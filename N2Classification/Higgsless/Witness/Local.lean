import N2Classification.Higgsless.Witness.SpinEmb

/-!
# Certificates with one node carrying local matter (`ex_`, branch `ub-exotic`)

`LocWitness Γ vs Λ`: a configuration of the orthosymplectic quiver `Γ` whose node F-terms vanish
at every node except `vs`, where the moment map is `−Λ`, plus a closed walk with non-zero trace.
`Λ` is cancelled by the F-term of local (single-factor, non-bifundamental) half-hypers at the
factor of `vs` (`Upper/Local.lean`, `QModel.locCert`), e.g. the `½ 32` of `SO(12)` or the `½ 14′`
of `USp(6)`.

* `LocWitness.insert`: trunk insertion (`Witness/Insert.lean`) away from `vs` (`vs < N`).
* `LocWitness.ofEmb`: subquiver + padding (`Witness/Embed.lean`), `vs` an end of a pattern edge with
  `dim P vs = dim Γ (φ vs)`.
-/

namespace N2.HW

/-- **A certificate with one special node `vs`, cancelled by local matter `Λ`.** -/
structure LocWitness (Γ : OSQ) (vs : Nat) (Λ : Mat GI) where
  Q : Config GI
  s : Step
  ss : List Step
  flat : ∀ v, v ≠ vs → ∀ a < Γ.dim v, ∀ b < Γ.dim v, mom Γ Q v a b = 0
  sflat : ∀ a < Γ.dim vs, ∀ b < Γ.dim vs, mom Γ Q vs a b + Λ a b = 0
  inΓ : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne
  closed : Closed Γ s ss
  ne : wtrace Γ Q s ss ≠ 0

/-- **Trunk insertion** away from the special node. -/
def LocWitness.insert {q : OSQ} {vs : Nat} {Λ : Mat GI} (hq : q.WF) (W : LocWitness q vs Λ)
    (e0 N k : Nat) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k)
    (hw : InsWalk q e0 W.s W.ss) (hvs : vs < N) : LocWitness (insQ q e0 N k) vs Λ where
  Q := insC W.Q e0 q.ne
  s := W.s
  ss := W.ss
  flat := by
    intro v hv a ha b hb
    by_cases hvN : v < N
    · rw [mom_ins_old W.Q he0 hN hk hvN]
      rw [insQ_dim_old q e0 N k hvN] at ha hb
      exact W.flat v hv a ha b hb
    · exact mom_ins_new W.Q he0 hN hk (by omega) a b
  sflat := by
    intro a ha b hb
    rw [mom_ins_old W.Q he0 hN hk hvs]
    rw [insQ_dim_old q e0 N k hvs] at ha hb
    exact W.sflat a ha b hb
  inΓ := by
    have h := (ins_agree (k := k) hq W.Q he0 hN hw).2.2
    rw [insQ_ne]
    exact ⟨by have := h W.s (by simp); omega,
      fun t ht => by have := h t (List.mem_cons_of_mem _ ht); omega⟩
  closed := (ins_agree hq W.Q he0 hN hw).2.1 W.closed
  ne := by
    rw [← wtrace_congr2 _ _ _ _ _ _ (ins_agree hq W.Q he0 hN hw).1]; exact W.ne

namespace Emb
variable {R : Type} [Lean.Grind.CommRing R]
variable {P Γ : OSQ} (E : Emb P Γ)

/-- The moment map at the image of an `SO` end. -/
theorem mom_ext_eso (hP : P.WF) (hΓ : Γ.WF) (Q : Config R) {e0 : Nat} (he0 : e0 < P.ne)
    (a b : Nat) : mom Γ (E.ext Q) (E.φ (P.eso e0)) a b =
      if a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) then mom P Q (P.eso e0) a b else 0 := by
  have tso : ∀ e < P.ne, Γ.so (E.φ (P.eso e)) = true := fun e he => by
    rw [← E.h_so e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).1
  have tsp : ∀ e < P.ne, Γ.so (E.φ (P.esp e)) = false := fun e he => by
    rw [← E.h_sp e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).2
  rw [E.mom_ext]
  have key : ∀ e' < P.ne, emom Γ (E.ext Q) (E.φ (P.eso e0)) (E.ψ e') a b =
      if a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) then emom P Q (P.eso e0) e' a b else 0 := by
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

/-- The moment map at the image of a `USp` end. -/
theorem mom_ext_esp (hP : P.WF) (hΓ : Γ.WF) (Q : Config R) {e0 : Nat} (he0 : e0 < P.ne)
    (a b : Nat) : mom Γ (E.ext Q) (E.φ (P.esp e0)) a b =
      if a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) then mom P Q (P.esp e0) a b else 0 := by
  have tso : ∀ e < P.ne, Γ.so (E.φ (P.eso e)) = true := fun e he => by
    rw [← E.h_so e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).1
  have tsp : ∀ e < P.ne, Γ.so (E.φ (P.esp e)) = false := fun e he => by
    rw [← E.h_sp e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).2
  rw [E.mom_ext]
  have key : ∀ e' < P.ne, emom Γ (E.ext Q) (E.φ (P.esp e0)) (E.ψ e') a b =
      if a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) then emom P Q (P.esp e0) e' a b else 0 := by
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

/-- Images of pattern ends coincide only for equal ends. -/
theorem φ_end_inj (hΓ : Γ.WF) {e e' w w' : Nat} (he : e < P.ne) (he' : e' < P.ne)
    (hw : w = P.eso e ∨ w = P.esp e) (hw' : w' = P.eso e' ∨ w' = P.esp e')
    (h : E.φ w = E.φ w') : w = w' := by
  have tso : ∀ e < P.ne, Γ.so (E.φ (P.eso e)) = true := fun e he => by
    rw [← E.h_so e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).1
  have tsp : ∀ e < P.ne, Γ.so (E.φ (P.esp e)) = false := fun e he => by
    rw [← E.h_sp e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).2
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact E.φ_inj_so e he e' he' h
  · have := tso e he; rw [h, tsp e' he'] at this; exact absurd this (by decide)
  · have := tsp e he; rw [h, tso e' he'] at this; exact absurd this (by decide)
  · exact E.φ_inj_sp e he e' he' h

end Emb

/-- **Subquiver + padding** for certificates with one special node (an end of the pattern edge
`ev`, of the same dimension in `P` and `Γ`). -/
def LocWitness.ofEmb {P Γ : OSQ} {vs : Nat} {Λ : Mat GI} (hP : P.WF) (hΓ : Γ.WF)
    (E : Emb P Γ) (W : LocWitness P vs Λ) {ev : Nat} (hev : ev < P.ne)
    (hvs : vs = P.eso ev ∨ vs = P.esp ev) (hd : P.dim vs = Γ.dim (E.φ vs)) :
    LocWitness Γ (E.φ vs) Λ where
  Q := E.ext W.Q
  s := E.mapS W.s
  ss := W.ss.map E.mapS
  flat := by
    intro w hw a ha b hb
    rcases E.mom_ext_cases hP hΓ W.Q w with ⟨e0, he0, w0, hw0, hφ, hm⟩ | hz
    · rw [hm]
      have hne : w0 ≠ vs := by
        intro h; apply hw; rw [← hφ, h]
      split
      · next hab => exact W.flat w0 hne a hab.1 b hab.2
      · rfl
    · exact hz a b
  sflat := by
    intro a ha b hb
    have hm : mom Γ (E.ext W.Q) (E.φ vs) a b = mom P W.Q vs a b := by
      rcases hvs with rfl | rfl
      · rw [E.mom_ext_eso hP hΓ W.Q hev]
        rw [← hd] at ha hb; simp [ha, hb]
      · rw [E.mom_ext_esp hP hΓ W.Q hev]
        rw [← hd] at ha hb; simp [ha, hb]
    rw [hm]; rw [← hd] at ha hb; exact W.sflat a ha b hb
  inΓ := by
    refine ⟨E.ψ_lt _ W.inΓ.1, fun t ht => ?_⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact E.ψ_lt _ (W.inΓ.2 t' ht')
  closed := E.closed_map W.s W.ss W.inΓ W.closed
  ne := by rw [E.wtrace_map hP hΓ W.Q W.s W.ss W.inΓ W.closed]; exact W.ne

end N2.HW
