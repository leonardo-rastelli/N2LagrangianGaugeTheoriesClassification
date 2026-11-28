import N2Classification.Higgsless.Witness.Quiver

/-!
# The subquiver lemma at the level of certificates (with padding)

Paper, §3.3 (Subquiver lemma): if a subquiver `T_sub` of `T` has a gauge-invariant operator `O`
that is not set to zero by the F-terms of `T_sub`, then `O` is non-zero in the chiral ring of
`T`.  The proof sets the half-hypers `q_rest` not in `T_sub` to zero (`ρ(I) = I_sub` because the
F-terms are quadratic).

Here we prove the corresponding statement for *points*, which is what a certificate uses, and
we combine it with *padding*: a pattern quiver `P` mapped into `Γ` by `E : Emb P Γ` with
`dim_P v ≤ dim_Γ (φ v)` (the subquiver of `Γ` may have larger ranks than `P`).

* `Emb.ext Q`: the configuration on `Γ` that is `Q` (padded by zeros) on the image edges and
  `0` on all other edges.
* `Emb.fflat`: `FFlat P Q → FFlat Γ (E.ext Q)` (the F-terms of `Γ` at an image node are the
  padded F-terms of `P`; at all other nodes, and in the padded rows/columns, they vanish).
* `Emb.wtrace_ext`: every closed-walk invariant of `P` equals the invariant of the image walk
  in `Γ`, evaluated on `E.ext Q`.

So a witness `(Q, walk)` for `P` gives a witness `(E.ext Q, image walk)` for `Γ`.  Extra matter
of `Γ` (any other half-hypers, in any representations, with moment maps vanishing at the origin)
is set to zero: see `HasWitness.of_emb` / `Theory` in `Witness/Cert.lean`.
-/

namespace N2.HW

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- Padding an `r × c` matrix by zeros. -/
def pad (r c : Nat) (A : Mat R) : Mat R := fun i j => if i < r ∧ j < c then A i j else 0

theorem mmul_pad {r k c K : Nat} (hk : k ≤ K) (A B : Mat R) :
    mmul K (pad r k A) (pad k c B) = pad r c (mmul k A B) := by
  funext i j
  unfold mmul pad
  by_cases hij : i < r ∧ j < c
  · rw [if_pos hij]
    rw [fsum_extend hk (fun l hl _ => by
      have : ¬ (l < k) := by omega
      simp [this]; grind)]
    exact fsum_congr k (fun l hl => by simp [hij.1, hij.2, hl])
  · rw [if_neg hij]
    apply fsum_eq_zero
    intro l _
    by_cases hi : i < r
    · have hj : ¬ j < c := fun hj => hij ⟨hi, hj⟩
      simp [hj]; grind
    · simp [hi]; grind

theorem tp_pad (r c : Nat) (A : Mat R) : tp (pad r c A) = pad c r (tp A) := by
  funext i j; unfold tp pad
  by_cases h1 : i < c <;> by_cases h2 : j < r <;> simp [h1, h2]

/-- `J` restricted to the first `m` coordinates, `m` even. -/
theorem Jm_pad {m M : Nat} (hm : m % 2 = 0) (hmM : m ≤ M) (c : Nat) (B : Mat R) :
    mmul M Jm (pad m c B) = pad m c (mmul m Jm B) := by
  funext i j
  unfold mmul pad
  by_cases hij : i < m ∧ j < c
  · rw [if_pos hij]
    rw [fsum_extend hmM (fun l hl _ => by
      have : ¬ (l < m) := by omega
      simp [this]; grind)]
    exact fsum_congr m (fun l hl => by simp [hij.2, hl])
  · rw [if_neg hij]
    apply fsum_eq_zero
    intro l _
    by_cases hj : j < c
    · have hi : ¬ i < m := fun hi => hij ⟨hi, hj⟩
      by_cases hl : l < m
      · -- `l < m ≤ i`, so `J i l = 0` (pairs `(2t, 2t+1)` do not straddle `m`, `m` even)
        have : (Jm i l : R) = 0 := by
          unfold Jm
          have h1 : ¬ (i % 2 = 0 ∧ l = i + 1) := by omega
          have h2 : ¬ (l % 2 = 0 ∧ i = l + 1) := by omega
          simp [h1, h2]
        rw [this]; grind
      · simp [hl]; grind
    · simp [hj]; grind

theorem one_pad {m M : Nat} (hmM : m ≤ M) (c : Nat) (B : Mat R) :
    mmul M one (pad m c B) = pad m c (mmul m one B) := by
  funext i j
  unfold mmul pad
  by_cases hij : i < m ∧ j < c
  · rw [if_pos hij]
    rw [fsum_extend hmM (fun l hl _ => by
      have : ¬ (l < m) := by omega
      simp [this]; grind)]
    exact fsum_congr m (fun l hl => by simp [hij.2, hl])
  · rw [if_neg hij]
    apply fsum_eq_zero
    intro l _
    by_cases hj : j < c
    · have hi : ¬ i < m := fun hi => hij ⟨hi, hj⟩
      by_cases hl : l < m
      · have : i ≠ l := by omega
        simp [one, this]; grind
      · simp [hl]; grind
    · simp [hj]; grind

theorem tr_pad {n N : Nat} (h : n ≤ N) (A : Mat R) : tr N (pad n n A) = tr n A := by
  unfold tr pad
  rw [fsum_extend h (fun l hl _ => by
    have : ¬ (l < n) := by omega
    simp [this])]
  exact fsum_congr n (fun l hl => by simp [hl])

end

/-- An embedding of a pattern quiver `P` into `Γ`: node map `φ`, injective edge map `ψ`
compatible with the ends, and `dim_P ≤ dim_Γ ∘ φ`. -/
structure Emb (P Γ : OSQ) where
  φ : Nat → Nat
  ψ : Nat → Nat
  ψ_lt : ∀ e < P.ne, ψ e < Γ.ne
  ψ_inj : ∀ e < P.ne, ∀ e' < P.ne, ψ e = ψ e' → e = e'
  h_so : ∀ e < P.ne, Γ.eso (ψ e) = φ (P.eso e)
  h_sp : ∀ e < P.ne, Γ.esp (ψ e) = φ (P.esp e)
  φ_inj_so : ∀ e < P.ne, ∀ e' < P.ne, φ (P.eso e) = φ (P.eso e') → P.eso e = P.eso e'
  φ_inj_sp : ∀ e < P.ne, ∀ e' < P.ne, φ (P.esp e) = φ (P.esp e') → P.esp e = P.esp e'
  dim_le : ∀ v, P.dim v ≤ Γ.dim (φ v)

namespace Emb
variable {R : Type} [Lean.Grind.CommRing R]
variable {P Γ : OSQ} (E : Emb P Γ)

/-- Extension by zero (and padding). -/
def ext (Q : Config R) : Config R := fun e a b =>
  fsum P.ne (fun e' => if E.ψ e' = e then pad (P.dim (P.eso e')) (P.dim (P.esp e')) (Q e') a b
    else 0)

theorem ext_at (Q : Config R) {e : Nat} (he : e < P.ne) :
    E.ext Q (E.ψ e) = pad (P.dim (P.eso e)) (P.dim (P.esp e)) (Q e) := by
  funext a b
  unfold ext
  rw [fsum_single he (fun k hk hke => by
    have : E.ψ k ≠ E.ψ e := fun h => hke (E.ψ_inj k hk e he h)
    simp [this])]
  simp

theorem ext_off (Q : Config R) {e : Nat} (he : ∀ e' < P.ne, E.ψ e' ≠ e) :
    E.ext Q e = fun _ _ => 0 := by
  funext a b
  unfold ext
  exact fsum_eq_zero _ (fun k hk => by simp [he k hk])

theorem emom_zero (q : OSQ) (Q : Config R) (v e : Nat) (h0 : Q e = fun _ _ => 0) :
    emom q Q v e = fun _ _ => 0 := by
  funext a b
  unfold emom mmul tp
  rw [h0]
  simp only
  rw [fsum_eq_zero _ (fun _ _ => by
        rw [fsum_eq_zero _ (fun _ _ => by grind)]; grind),
      fsum_eq_zero _ (fun _ _ => by grind)]
  grind

/-- The `SO`-end moment contribution of a padded matrix. -/
theorem so_part_pad {r k K : Nat} (hk2 : k % 2 = 0) (hkK : k ≤ K) (A : Mat R) :
    mmul K (mmul K (pad r k A) Jm) (tp (pad r k A)) = pad r r (mmul k (mmul k A Jm) (tp A)) := by
  rw [mmul_assoc, mmul_assoc, tp_pad, Jm_pad hk2 hkK, mmul_pad hkK]

/-- The `USp`-end moment contribution of a padded matrix. -/
theorem sp_part_pad {r k R' : Nat} (hr : r ≤ R') (A : Mat R) :
    mmul R' (tp (pad r k A)) (pad r k A) = pad k k (mmul r (tp A) A) := by
  rw [tp_pad, mmul_pad hr]

theorem emom_ext_sum (Q : Config R) (w e a b : Nat) :
    emom Γ (E.ext Q) w e a b =
      fsum P.ne (fun e' => if E.ψ e' = e then emom Γ (E.ext Q) w (E.ψ e') a b else 0) := by
  by_cases h : ∃ e' < P.ne, E.ψ e' = e
  · obtain ⟨e0, he0, hψ⟩ := h
    rw [fsum_single he0 (fun k hk hke => by
      have : E.ψ k ≠ e := fun h' => hke (E.ψ_inj k hk e0 he0 (h'.trans hψ.symm))
      simp [this])]
    simp [hψ]
  · have hoff : ∀ e' < P.ne, E.ψ e' ≠ e := fun e' he' h' => h ⟨e', he', h'⟩
    rw [emom_zero Γ _ w e (E.ext_off Q hoff)]
    exact (fsum_eq_zero _ (fun k hk => by simp [hoff k hk])).symm

theorem mom_ext (Q : Config R) (w a b : Nat) :
    mom Γ (E.ext Q) w a b = fsum P.ne (fun e' => emom Γ (E.ext Q) w (E.ψ e') a b) := by
  unfold mom
  rw [fsum_congr _ (fun e _ => E.emom_ext_sum Q w e a b), fsum_comm]
  exact fsum_congr _ (fun e' he' =>
    (fsum_single (f := fun e => if E.ψ e' = e then emom Γ (E.ext Q) w (E.ψ e') a b else 0)
      (E.ψ_lt e' he') (fun k _ hk => by simp [Ne.symm hk])).trans (by simp))

theorem emom_ext_img (hP : P.WF) (Q : Config R) (w a b : Nat) {e' : Nat} (he' : e' < P.ne) :
    emom Γ (E.ext Q) w (E.ψ e') a b =
      (if E.φ (P.eso e') = w then
        pad (P.dim (P.eso e')) (P.dim (P.eso e'))
          (mmul (P.dim (P.esp e')) (mmul (P.dim (P.esp e')) (Q e') Jm) (tp (Q e'))) a b
       else 0) +
      (if E.φ (P.esp e') = w then
        pad (P.dim (P.esp e')) (P.dim (P.esp e')) (mmul (P.dim (P.eso e')) (tp (Q e')) (Q e')) a b
       else 0) := by
  unfold emom
  rw [E.ext_at Q he', E.h_so e' he', E.h_sp e' he',
    so_part_pad (hP.usp_even _ (hP.edge_types e' he').2) (E.dim_le _),
    sp_part_pad (E.dim_le _)]

/-- **Subquiver + padding, F-terms.** -/
theorem fflat (hP : P.WF) (hΓ : Γ.WF) (Q : Config R) (hQ : FFlat P Q) : FFlat Γ (E.ext Q) := by
  intro w a ha b hb
  rw [E.mom_ext]
  -- types of image nodes
  have tso : ∀ e < P.ne, Γ.so (E.φ (P.eso e)) = true := fun e he => by
    rw [← E.h_so e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).1
  have tsp : ∀ e < P.ne, Γ.so (E.φ (P.esp e)) = false := fun e he => by
    rw [← E.h_sp e he]; exact (hΓ.edge_types _ (E.ψ_lt e he)).2
  by_cases h1 : ∃ e0 < P.ne, E.φ (P.eso e0) = w
  · obtain ⟨e0, he0, hw⟩ := h1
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
    · simp only [hab, and_self, if_true]
      exact hQ _ a hab.1 b hab.2
    · simp only [hab, if_false]; exact fsum_const_zero _
  · by_cases h2 : ∃ e0 < P.ne, E.φ (P.esp e0) = w
    · obtain ⟨e0, he0, hw⟩ := h2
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
      · simp only [hab, and_self, if_true]
        exact hQ _ a hab.1 b hab.2
      · simp only [hab, if_false]; exact fsum_const_zero _
    · apply fsum_eq_zero
      intro e' he'
      rw [E.emom_ext_img hP Q w a b he']
      have n1 : E.φ (P.eso e') ≠ w := fun h => h1 ⟨e', he', h⟩
      have n2 : E.φ (P.esp e') ≠ w := fun h => h2 ⟨e', he', h⟩
      simp [n1, n2]; grind

/-! ### Walks -/

/-- Image of a step. -/
def mapS (s : Step) : Step := ⟨E.ψ s.e, s.fwd⟩

/-- All edges of a walk lie in `P`. -/
def InP (s : Step) (ss : List Step) : Prop := s.e < P.ne ∧ ∀ t ∈ ss, t.e < P.ne

theorem src_map {s : Step} (hs : s.e < P.ne) : (E.mapS s).src Γ = E.φ (s.src P) := by
  unfold mapS Step.src; cases s.fwd <;> simp [E.h_so _ hs, E.h_sp _ hs]

theorem tgt_map {s : Step} (hs : s.e < P.ne) : (E.mapS s).tgt Γ = E.φ (s.tgt P) := by
  unfold mapS Step.tgt; cases s.fwd <;> simp [E.h_so _ hs, E.h_sp _ hs]

theorem X_map (Q : Config R) {s : Step} (hs : s.e < P.ne) :
    X (E.ext Q) (E.mapS s) = pad (P.dim (s.src P)) (P.dim (s.tgt P)) (X Q s) := by
  unfold X mapS Step.src Step.tgt
  cases hf : s.fwd
  · simp only [Bool.false_eq_true, if_false]; rw [E.ext_at Q hs, tp_pad]
  · simp only [if_true]; rw [E.ext_at Q hs]

theorem lastTgt_map : ∀ (s : Step) (ss : List Step), InP (P := P) s ss →
    lastTgt Γ (E.mapS s) (ss.map E.mapS) = E.φ (lastTgt P s ss) := by
  intro s ss
  induction ss generalizing s with
  | nil => intro h; exact E.tgt_map h.1
  | cons t ts ih =>
    intro h
    exact ih t ⟨h.2 t (by simp), fun u hu => h.2 u (by simp [hu])⟩

/-- `Pf` at an endpoint of a pattern edge. -/
theorem pm_map (hP : P.WF) (hΓ : Γ.WF) {s : Step} (hs : s.e < P.ne) (c : Nat) (Z : Mat R) :
    pm Γ (E.φ (s.tgt P)) (pad (P.dim (s.tgt P)) c Z) = pad (P.dim (s.tgt P)) c (pm P (s.tgt P) Z) := by
  have hΓt : Γ.so (E.φ (s.tgt P)) = P.so (s.tgt P) := by
    have a1 := hP.edge_types _ hs; have a2 := hΓ.edge_types _ (E.ψ_lt _ hs)
    unfold Step.tgt; cases s.fwd
    · simp only [Bool.false_eq_true, if_false]; rw [← E.h_so _ hs, a1.1, a2.1]
    · simp only [if_true]; rw [← E.h_sp _ hs, a1.2, a2.2]
  unfold pm Pf
  rw [hΓt]
  cases ht : P.so (s.tgt P)
  · simp only [Bool.false_eq_true, if_false]
    exact Jm_pad (hP.usp_even _ ht) (E.dim_le _) c Z
  · simp only [if_true]
    exact one_pad (E.dim_le _) c Z

theorem Zw_map (hP : P.WF) (hΓ : Γ.WF) (Q : Config R) :
    ∀ (s : Step) (ss : List Step), InP (P := P) s ss → Chain P s ss →
      Zw Γ (E.ext Q) (E.mapS s) (ss.map E.mapS) =
        pad (P.dim (s.src P)) (P.dim (lastTgt P s ss)) (Zw P Q s ss) := by
  intro s ss
  induction ss generalizing s with
  | nil => intro h _; simp only [List.map_nil, Zw, lastTgt]; exact E.X_map Q h.1
  | cons t ts ih =>
    intro h hc
    have ht : InP (P := P) t ts := ⟨h.2 t (by simp), fun u hu => h.2 u (by simp [hu])⟩
    simp only [List.map_cons, Zw, lastTgt]
    rw [ih t ht hc.2, E.tgt_map h.1, ← hc.1, E.pm_map hP hΓ h.1, E.X_map Q h.1,
      mmul_pad (E.dim_le _)]

/-- **Subquiver + padding, invariants.** -/
theorem wtrace_map (hP : P.WF) (hΓ : Γ.WF) (Q : Config R) (s : Step) (ss : List Step)
    (hin : InP (P := P) s ss) (hc : Closed P s ss) :
    wtrace Γ (E.ext Q) (E.mapS s) (ss.map E.mapS) = wtrace P Q s ss := by
  unfold wtrace
  rw [E.Zw_map hP hΓ Q s ss hin hc.1, hc.2, E.src_map hin.1]
  -- `pm` at the start node
  have hs := hin.1
  have hsrc : Γ.so (E.φ (s.src P)) = P.so (s.src P) := by
    have a1 := hP.edge_types _ hs; have a2 := hΓ.edge_types _ (E.ψ_lt _ hs)
    unfold Step.src; cases s.fwd
    · simp only [Bool.false_eq_true, if_false]; rw [← E.h_sp _ hs, a1.2, a2.2]
    · simp only [if_true]; rw [← E.h_so _ hs, a1.1, a2.1]
  have hpm : pm Γ (E.φ (s.src P)) (pad (P.dim (s.src P)) (P.dim (s.src P)) (Zw P Q s ss)) =
      pad (P.dim (s.src P)) (P.dim (s.src P)) (pm P (s.src P) (Zw P Q s ss)) := by
    unfold pm Pf
    rw [hsrc]
    cases ht : P.so (s.src P)
    · simp only [Bool.false_eq_true, if_false]
      exact Jm_pad (hP.usp_even _ ht) (E.dim_le _) _ _
    · simp only [if_true]
      exact one_pad (E.dim_le _) _ _
  rw [hpm, tr_pad (E.dim_le _)]

theorem chain_map : ∀ (s : Step) (ss : List Step), InP (P := P) s ss → Chain P s ss →
    Chain Γ (E.mapS s) (ss.map E.mapS) := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _ _; trivial
  | cons t ts ih =>
    intro h hc
    have ht : InP (P := P) t ts := ⟨h.2 t (by simp), fun u hu => h.2 u (by simp [hu])⟩
    exact ⟨by rw [E.tgt_map h.1, E.src_map ht.1, hc.1], ih t ht hc.2⟩

theorem closed_map (s : Step) (ss : List Step)
    (hin : InP (P := P) s ss) (hc : Closed P s ss) :
    Closed Γ (E.mapS s) (ss.map E.mapS) :=
  ⟨E.chain_map s ss hin hc.1, by rw [E.lastTgt_map s ss hin, hc.2, E.src_map hin.1]⟩

end Emb

end N2.HW
