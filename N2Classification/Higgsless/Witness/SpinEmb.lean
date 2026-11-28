import N2Classification.Higgsless.Witness.Insert

/-!
# Subquiver + padding for `Spin(7)` certificates

`Emb.mom_ext_cases`: under an embedding `E : Emb P Γ` with the extended configuration `E.ext Q`,
the moment map at a node `w` of `Γ` is either the padded moment map of `P` at a node `w₀` with
`φ w₀ = w` (an endpoint of an edge of `P`), or zero.  This gives `SpinWitness.ofEmb`: `Spin(7)`
nodes of `P` (of dimension `8`) mapped to `Spin(7)` nodes of `Γ`, ordinary nodes to ordinary
nodes.
-/

namespace N2.HW

namespace Emb
variable {R : Type} [Lean.Grind.CommRing R]
variable {P Γ : OSQ} (E : Emb P Γ)

theorem mom_ext_cases (hP : P.WF) (hΓ : Γ.WF) (Q : Config R) (w : Nat) :
    (∃ e0 < P.ne, ∃ w0, (w0 = P.eso e0 ∨ w0 = P.esp e0) ∧ E.φ w0 = w ∧
      ∀ a b, mom Γ (E.ext Q) w a b =
        if a < P.dim w0 ∧ b < P.dim w0 then mom P Q w0 a b else 0) ∨
    (∀ a b, mom Γ (E.ext Q) w a b = 0) := by
  have tso : ∀ e < P.ne, Γ.so (E.φ (P.eso e)) = true := fun e he => by
    rw [← E.h_so e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).1
  have tsp : ∀ e < P.ne, Γ.so (E.φ (P.esp e)) = false := fun e he => by
    rw [← E.h_sp e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).2
  by_cases h1 : ∃ e0 < P.ne, E.φ (P.eso e0) = w
  · obtain ⟨e0, he0, hw⟩ := h1
    refine Or.inl ⟨e0, he0, P.eso e0, Or.inl rfl, hw, fun a b => ?_⟩
    rw [E.mom_ext]
    have key : ∀ e' < P.ne, emom Γ (E.ext Q) w (E.ψ e') a b =
        if a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) then emom P Q (P.eso e0) e' a b else 0 := by
      intro e' he'
      rw [E.emom_ext_img hP Q w a b he']
      have n2 : E.φ (P.esp e') ≠ w := by
        intro h; have := tsp e' he'; rw [h, ← hw, tso e0 he0] at this; exact absurd this (by decide)
      have n3 : P.esp e' ≠ P.eso e0 := by
        intro h; have := (hP.edge_types e' he').2; rw [h, (hP.edge_types e0 he0).1] at this
        exact absurd this (by decide)
      simp only [n2, if_false]
      by_cases h4 : P.eso e' = P.eso e0
      · have : E.φ (P.eso e') = w := by rw [h4, hw]
        simp only [if_true, emom, h4, n3, pad]
        by_cases hab : a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) <;> simp [hab, hw] <;> grind
      · have : E.φ (P.eso e') ≠ w := fun h => h4 (E.φ_inj_so e' he' e0 he0 (h.trans hw.symm))
        simp only [this, if_false, emom, h4, n3]
        by_cases hab : a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0) <;> simp [hab] <;> grind
    rw [fsum_congr _ key]
    by_cases hab : a < P.dim (P.eso e0) ∧ b < P.dim (P.eso e0)
    · simp only [hab, and_self, if_true]; rfl
    · simp only [hab, if_false]; exact fsum_const_zero _
  · by_cases h2 : ∃ e0 < P.ne, E.φ (P.esp e0) = w
    · obtain ⟨e0, he0, hw⟩ := h2
      refine Or.inl ⟨e0, he0, P.esp e0, Or.inr rfl, hw, fun a b => ?_⟩
      rw [E.mom_ext]
      have key : ∀ e' < P.ne, emom Γ (E.ext Q) w (E.ψ e') a b =
          if a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) then emom P Q (P.esp e0) e' a b
          else 0 := by
        intro e' he'
        rw [E.emom_ext_img hP Q w a b he']
        have n2 : E.φ (P.eso e') ≠ w := fun h => h1 ⟨e', he', h⟩
        have n3 : P.eso e' ≠ P.esp e0 := by
          intro h; have := (hP.edge_types e' he').1; rw [h, (hP.edge_types e0 he0).2] at this
          exact absurd this (by decide)
        simp only [n2, if_false]
        by_cases h4 : P.esp e' = P.esp e0
        · have : E.φ (P.esp e') = w := by rw [h4, hw]
          simp only [if_true, emom, h4, n3, pad]
          by_cases hab : a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) <;> simp [hab, hw] <;> grind
        · have : E.φ (P.esp e') ≠ w := fun h => h4 (E.φ_inj_sp e' he' e0 he0 (h.trans hw.symm))
          simp only [this, if_false, emom, h4, n3]
          by_cases hab : a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0) <;> simp [hab] <;> grind
      rw [fsum_congr _ key]
      by_cases hab : a < P.dim (P.esp e0) ∧ b < P.dim (P.esp e0)
      · simp only [hab, and_self, if_true]; rfl
      · simp only [hab, if_false]; exact fsum_const_zero _
    · refine Or.inr (fun a b => ?_)
      rw [E.mom_ext]
      exact fsum_eq_zero _ (fun e' he' => by
        rw [E.emom_ext_img hP Q w a b he']
        have n1 : E.φ (P.eso e') ≠ w := fun h => h1 ⟨e', he', h⟩
        have n2 : E.φ (P.esp e') ≠ w := fun h => h2 ⟨e', he', h⟩
        simp [n1, n2]; grind)

end Emb

theorem tr_LL_zero (i j : Nat) : tr 8 (mmul 8 (mmul 8 (Lmat i) (Lmat j)) (fun _ _ => (0 : GI))) = 0 := by
  unfold tr mmul
  exact fsum_eq_zero _ (fun _ _ => fsum_eq_zero _ (fun _ _ => by grind))

/-- **Subquiver lemma with padding for `Spin(7)` certificates.**  `Spin(7)` nodes are
matched with `Spin(7)` nodes (of dimension `8` in `P`), ordinary with ordinary. -/
def SpinWitness.ofEmb {P Γ : OSQ} {spinP spinΓ : Nat → Bool} (hP : P.WF) (hΓ : Γ.WF)
    (E : Emb P Γ) (W : SpinWitness P spinP)
    (hsp : ∀ e < P.ne, spinΓ (E.φ (P.eso e)) = spinP (P.eso e) ∧
      spinΓ (E.φ (P.esp e)) = spinP (P.esp e))
    (h8 : ∀ v, spinP v = true → P.dim v = 8)
    (hin : W.s.e < P.ne ∧ ∀ t ∈ W.ss, t.e < P.ne) :
    SpinWitness Γ spinΓ where
  Q := E.ext W.Q
  s := E.mapS W.s
  ss := W.ss.map E.mapS
  flat := by
    intro w
    rcases E.mom_ext_cases hP hΓ W.Q w with ⟨e0, he0, w0, hw0, hφ, hm⟩ | hz
    · have hs : spinΓ w = spinP w0 := by
        rw [← hφ]; rcases hw0 with h | h <;> rw [h]
        · exact (hsp e0 he0).1
        · exact (hsp e0 he0).2
      refine ⟨fun hf a _ b _ => ?_, fun ht i hi j hj => ?_⟩
      · rw [hm]; rw [hs] at hf
        split
        · next hab => exact (W.flat w0).1 hf a hab.1 b hab.2
        · rfl
      · rw [hs] at ht
        have hd := h8 w0 ht
        have heq : MEq 8 8 (mom Γ (E.ext W.Q) w) (mom P W.Q w0) := by
          intro a ha b hb; rw [hm, hd]; simp [ha, hb]
        rw [tr_congr (mmul_congr (MEq.refl _ _ _) heq)]
        exact (W.flat w0).2 ht i hi j hj
    · have hz' : mom Γ (E.ext W.Q) w = fun _ _ => 0 := by funext a b; exact hz a b
      refine ⟨fun _ a _ b _ => hz a b, fun _ i _ j _ => ?_⟩
      rw [hz']; exact tr_LL_zero i j
  closed := E.closed_map W.s W.ss hin W.closed
  ne := by rw [E.wtrace_map hP hΓ W.Q W.s W.ss hin W.closed]; exact W.ne

end N2.HW
