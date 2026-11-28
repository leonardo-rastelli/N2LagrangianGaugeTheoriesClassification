import N2Classification.Higgsless.Affine.Labels

/-!
# The canonical skeleton of a configuration (`aff_`)

* `aff_tsk sp st`: the skeleton of a full configuration (node `a` = pattern vertex `a`, residual
  `budget − load`, edges along `sp.E`, written towards an `so4` end);
* `aff_irr sp dl st`: configuration-level irregularity (an `so4`, two roles at a vertex, or a role
  of dimension `< 2δ`, with `δ = dl`);
* `TreeCtx.aff_skmap`: a realised tree skeleton is isomorphic (`Catalogue.SkMap`) to the
  canonical skeleton of its true configuration;
* `TreeCtx.aff_irreg`: an irregular `Ẽ` skeleton (`¬ ade_EtReg`) has a vertex `a₀` of label
  `≤ max (2δ − 1) 5` and an irregular configuration.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section
variable (sp : AffSpec)

/-- The irrep of edge `e` at its end `a`. -/
def aff_rat (r : Rep × Rep) (e a : Nat) : Rep := if (sp.eE e).1 = a then r.1 else r.2

def aff_irrAt (dl : List Nat) (st : AffSt) (a : Nat) : Bool :=
  match st.ks a with
  | none => false
  | some k =>
    aff_isSo4 k ||
    (sp.adj.getD a []).any (fun e =>
      match st.rs e with
      | none => false
      | some r =>
        (match roleOf k (aff_rat sp r e a) with
          | some ρ => decide (roleDim ρ < 2 * dl.getD a 0)
          | none => false) ||
        (sp.adj.getD a []).any (fun e' =>
          match st.rs e' with
          | none => false
          | some r' => roleOf k (aff_rat sp r e a) != roleOf k (aff_rat sp r' e' a)))

def aff_irr (dl : List Nat) (st : AffSt) : Bool := (List.range sp.m).any (aff_irrAt sp dl st)

def aff_K (st : AffSt) (a : Nat) : Kind := (st.ks a).getD .so4

/-- The canonical skeleton of a configuration. -/
def aff_tsk (st : AffSt) : Skeleton :=
  ⟨(List.range sp.m).map (fun a => ⟨aff_K st a, 0, budget (aff_K st a) - aff_pl sp st a⟩),
   (List.range sp.E.length).map (fun e =>
     let r := (st.rs e).getD (.F, .F)
     if aff_K st (sp.eE e).1 = .so4 then ⟨(sp.eE e).2, (sp.eE e).1, r.2, r.1, true⟩
     else ⟨(sp.eE e).1, (sp.eE e).2, r.1, r.2, true⟩)⟩

/-- Edges of the specification inside `[0, m)`. -/
def AffSpec.ok3 : Bool :=
  (List.range sp.E.length).all (fun e => decide ((sp.eE e).1 < sp.m) && decide ((sp.eE e).2 < sp.m))

theorem AffSpec.ok3_of {sp : AffSpec} (h : sp.ok3 = true) :
    ∀ e < sp.E.length, (sp.eE e).1 < sp.m ∧ (sp.eE e).2 < sp.m := by
  unfold AffSpec.ok3 at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

variable {sp} in
theorem aff_X_ks (h1 : sp.okB = true) (h2 : sp.ok2 = true) (xk : Nat → Kind)
    (xr : Nat → Rep × Rep) {a : Nat} (ha : a < sp.m) :
    (affProj sp sp.m xk xr).ks a = some (xk a) := by
  obtain ⟨l1, -⟩ := sp.ok_of h1
  obtain ⟨-, -, -, -, h5⟩ := AffSpec.ok2_of h2
  unfold affProj
  dsimp only
  rw [if_pos (by rw [← l1, List.take_length]; exact h5 a ha)]

variable {sp} in
theorem aff_X_rs (h2 : sp.ok2 = true) (xk : Nat → Kind) (xr : Nat → Rep × Rep) {e : Nat}
    (he : e < sp.E.length) : (affProj sp sp.m xk xr).rs e = some (xr e) := by
  obtain ⟨-, -, h3, -, -⟩ := AffSpec.ok2_of h2
  unfold affProj
  dsimp only
  rw [if_pos (h3 e he)]

variable {sp} in
theorem aff_pl_full (h1 : sp.okB = true) (h2 : sp.ok2 = true) (h3 : sp.ok3 = true)
    (xk : Nat → Kind) (xr : Nat → Rep × Rep) {a : Nat} (ha : a < sp.m) :
    aff_pl sp (affProj sp sp.m xk xr) a = aff_fl sp xk xr a := by
  obtain ⟨-, hlt, -, -, -⟩ := AffSpec.ok2_of h2
  unfold aff_pl aff_fl
  apply lsum_map_congr
  intro e he
  have he' := hlt a ha e he
  have hr := AffSpec.ok3_of h3 e he'
  unfold aff_ca aff_fc
  rw [aff_X_ks h1 h2 xk xr hr.1, aff_X_ks h1 h2 xk xr hr.2, aff_X_rs h2 xk xr he']

end

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P) (sp : AffSpec)

theorem aff_adj_ends (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true)
    (h2 : sp.ok2 = true) {a e : Nat} (ha : a < P.m) (he : e ∈ sp.adj.getD a []) :
    e < P.edges.length ∧ C.Ends e a (aff_oth sp e a) := by
  obtain ⟨-, -, -, -, -, -, hinc⟩ := sp.ok_of h1
  obtain ⟨-, hlt, -, -, -⟩ := AffSpec.ok2_of h2
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  have ha' : a < sp.m := by rw [hm]; exact ha
  refine ⟨by rw [← hE]; exact hlt a ha' e he, ?_⟩
  unfold aff_oth Ends; rw [hee]
  rcases hinc a ha' e he with h | h <;> rw [hee] at h
  · rw [if_pos h]; exact Or.inl ⟨h.symm, rfl⟩
  · by_cases h' : (pE P e).1 = a
    · rw [if_pos h']; exact Or.inl ⟨h'.symm, rfl⟩
    · rw [if_neg h']; exact Or.inr ⟨h.symm, rfl⟩

theorem aff_inc_adj (hE : sp.E = P.edges) (hm : sp.m = P.m) (h2 : sp.ok2 = true)
    (hP : affPatOK P = true) (hends : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length)
    {a k : Nat} (ha : a < P.m) (hk : k < s.edges.length)
    (hinck : (s.edges.getD k dE).a = C.vx a ∨ (s.edges.getD k dE).b = C.vx a) :
    ∃ e ∈ sp.adj.getD a [], C.ks e = k := by
  obtain ⟨hcomp, -, -, -, -⟩ := AffSpec.ok2_of h2
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  obtain ⟨e, he, rfl⟩ := C.aff_onto hP hends k hk
  refine ⟨e, ?_, rfl⟩
  apply hcomp a (by rw [hm]; exact ha) e (by rw [hE]; exact he)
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

theorem aff_rat_X (hE : sp.E = P.edges) {e a : Nat} (h : (pE P e).1 = a ∨ (pE P e).2 = a) :
    aff_rat sp (C.affXR e) e a = C.Rp e a := by
  have hee : sp.eE e = pE P e := by unfold AffSpec.eE pE; rw [hE]
  unfold aff_rat affXR; rw [hee]
  by_cases h1 : (pE P e).1 = a
  · rw [if_pos h1, h1]
  · rw [if_neg h1]; rcases h with h | h; exact absurd h h1; rw [h]

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- **An irregular skeleton has an irregular configuration at a vertex of small label.** -/
theorem aff_irreg (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true)
    (h2 : sp.ok2 = true) (dl : List Nat) (hdl : ∀ a < P.m, dl.getD a 0 = P.δ a)
    (hP : affPatOK P = true) (hreg : ¬ ade_EtReg s P C.vs) :
    ∃ a0 < P.m, aff_lab (C.K a0) ≤ max (2 * P.δ a0 - 1) 5 ∧
      aff_irr sp dl (affProj sp sp.m C.affXK C.affXR) = true := by
  have hends := D.ends
  have hends' : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length := by
    intro k hk; apply hends
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  have hXk : ∀ a < P.m, (affProj sp sp.m C.affXK C.affXR).ks a = some (C.K a) := fun a ha =>
    aff_X_ks h1 h2 _ _ (by rw [hm]; exact ha)
  have hXr : ∀ e < P.edges.length, (affProj sp sp.m C.affXK C.affXR).rs e = some (C.affXR e) :=
    fun e he => aff_X_rs h2 _ _ (by rw [hE]; exact he)
  have hirr : ∀ a < P.m, aff_irrAt sp dl (affProj sp sp.m C.affXK C.affXR) a = true →
      aff_irr sp dl (affProj sp sp.m C.affXK C.affXR) = true := fun a ha h =>
    List.any_eq_true.mpr ⟨a, List.mem_range.mpr (by rw [hm]; exact ha), h⟩
  have hinc_e : ∀ a e, a < P.m → e ∈ sp.adj.getD a [] → (pE P e).1 = a ∨ (pE P e).2 = a := by
    intro a e ha he
    obtain ⟨-, hEe⟩ := C.aff_adj_ends sp hE hm h1 h2 ha he
    rcases hEe with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  unfold ade_EtReg at hreg
  rcases Classical.not_and_iff_not_or_not.mp hreg with hA | hBC
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hA
    obtain ⟨ha, h4⟩ := not_imp.mp ha
    have h4 : C.K a = .so4 := Classical.byContradiction h4
    refine ⟨a, ha, by rw [h4]; exact Nat.le_trans (by decide : aff_lab .so4 ≤ 5) (Nat.le_max_right _ _), hirr a ha ?_⟩
    unfold aff_irrAt; rw [hXk a ha, h4]; rfl
  rcases Classical.not_and_iff_not_or_not.mp hBC with hB | hC
  · unfold ade_SingleRole at hB
    obtain ⟨x, hx⟩ := Classical.not_forall.mp hB
    obtain ⟨k, hx⟩ := Classical.not_forall.mp hx
    obtain ⟨k', hx⟩ := Classical.not_forall.mp hx
    obtain ⟨hk, hx⟩ := not_imp.mp hx
    obtain ⟨hk', hx⟩ := not_imp.mp hx
    obtain ⟨hix, hx⟩ := not_imp.mp hx
    obtain ⟨hix', hne⟩ := not_imp.mp hx
    have hxn : x < s.nodes.length := by
      rcases hix with h | h <;> rw [← h]
      · exact (hends' k hk).1
      · exact (hends' k hk).2
    obtain ⟨a, ha, rfl⟩ := C.aff_vx_surj hxn
    obtain ⟨e, he, rfl⟩ := C.aff_inc_adj sp hE hm h2 hP hends' ha hk hix
    obtain ⟨e', he', rfl⟩ := C.aff_inc_adj sp hE hm h2 hP hends' ha hk' hix'
    obtain ⟨hel, hEn⟩ := C.aff_adj_ends sp hE hm h1 h2 ha he
    obtain ⟨hel', hEn'⟩ := C.aff_adj_ends sp hE hm h1 h2 ha he'
    have r1 := (C.aff_edge_lab D hfs hff hel hEn).2.1
    have r2 := (C.aff_edge_lab D hfs hff hel' hEn').2.1
    have hne' : C.Rp e a ≠ C.Rp e' a := fun h => hne (by unfold Rp sE at h; rw [h])
    refine ⟨a, ha, Nat.le_trans (aff_reps_two r1 r2 hne') (Nat.le_max_right _ _), hirr a ha ?_⟩
    unfold aff_irrAt; rw [hXk a ha]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨e, he, ?_⟩
    rw [hXr e hel]
    dsimp only
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨e', he', ?_⟩
    rw [hXr e' hel']
    dsimp only
    rw [aff_rat_X C sp hE (hinc_e a e ha he), aff_rat_X C sp hE (hinc_e a e' ha he')]
    simp only [bne_iff_ne, ne_eq]
    exact fun h => hne (by unfold K Rp sE at h; exact h)
  · obtain ⟨a, ha⟩ := Classical.not_forall.mp hC
    obtain ⟨ha, h⟩ := not_imp.mp ha
    obtain ⟨k, hk⟩ := Classical.not_forall.mp h
    obtain ⟨hk, h⟩ := not_imp.mp hk
    obtain ⟨hix, h⟩ := not_imp.mp h
    obtain ⟨ρ, hρ⟩ := Classical.not_forall.mp h
    obtain ⟨hro, hlt⟩ := not_imp.mp hρ
    have hlt : roleDim ρ < 2 * P.δ a := Nat.lt_of_not_le hlt
    obtain ⟨e, he, rfl⟩ := C.aff_inc_adj sp hE hm h2 hP hends' ha hk hix
    obtain ⟨hel, hEn⟩ := C.aff_adj_ends sp hE hm h1 h2 ha he
    have hro' : roleOf (C.K a) (C.Rp e a) = some ρ := hro
    obtain ⟨hval, r1, -⟩ := C.aff_edge_lab D hfs hff hel hEn
    have hK4 : C.K a ≠ .so4 := fun h => by rw [h] at hro'; simp [roleOf] at hro'
    obtain ⟨ρ', hρ', hs'⟩ := aff_reps_role r1 hK4
    rw [hρ'] at hro'; cases hro'
    have adm : ∀ g, C.K a = .fac g → g.Adm := fun g hg => ade_kind_adm D hfs (C.vx_lt ha) hg
    have tab := (aff_role_tab hρ' hs' adm).1
    refine ⟨a, ha, Nat.le_trans (by split at tab <;> omega) (Nat.le_max_left _ _), hirr a ha ?_⟩
    unfold aff_irrAt; rw [hXk a ha]
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨e, he, ?_⟩
    rw [hXr e hel]
    dsimp only
    rw [aff_rat_X C sp hE (hinc_e a e ha he), hρ', hdl a ha]
    simp [hlt]

omit D hfs hff in
theorem aff_K_X (h1 : sp.okB = true) (h2 : sp.ok2 = true) (hm : sp.m = P.m) {a : Nat}
    (ha : a < P.m) : aff_K (affProj sp sp.m C.affXK C.affXR) a = C.K a := by
  unfold aff_K; rw [aff_X_ks h1 h2 _ _ (by rw [hm]; exact ha)]; rfl

/-- **The canonical skeleton of the true configuration is isomorphic to `s`.** -/
theorem aff_skmap (hb : budgetOK s = true) (hE : sp.E = P.edges) (hm : sp.m = P.m)
    (h1 : sp.okB = true) (h2 : sp.ok2 = true) (h3 : sp.ok3 = true) (hP : affPatOK P = true) :
    ∃ σ τ fl, N2.Catalogue.SkMap s (aff_tsk sp (affProj sp sp.m C.affXK C.affXR)) σ τ fl := by
  classical
  have hends' : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length := by
    intro k hk; apply D.ends
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  have hn := C.aff_nlen
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  have hlen : sp.E.length = P.edges.length := by rw [hE]
  obtain ⟨-, -, -, hord⟩ := affPatOK.facts hP
  generalize hX : affProj sp sp.m C.affXK C.affXR = X
  have hK : ∀ a < P.m, aff_K X a = C.K a := fun a ha => hX ▸ C.aff_K_X sp h1 h2 hm ha
  have hR : ∀ e < P.edges.length, (X.rs e).getD (.F, .F) = C.affXR e := fun e he => by
    rw [← hX, aff_X_rs h2 _ _ (by rw [hlen]; exact he)]; rfl
  have hpl : ∀ a < P.m, aff_pl sp X a = load s (C.vx a) := fun a ha => by
    rw [← hX, aff_pl_full h1 h2 h3 _ _ (by rw [hm]; exact ha),
      C.aff_load_exact sp hE hm h1 h2 hP hends' ha]
  let σ : Nat → Nat := fun i => if h : ∃ a, a < P.m ∧ C.vx a = i then Classical.choose h else 0
  have hσ : ∀ a < P.m, σ (C.vx a) = a := by
    intro a ha
    have h : ∃ a', a' < P.m ∧ C.vx a' = C.vx a := ⟨a, ha, rfl⟩
    show (if h : ∃ a', a' < P.m ∧ C.vx a' = C.vx a then Classical.choose h else 0) = a
    rw [dif_pos h]
    exact C.vx_inj (Classical.choose_spec h).1 ha (Classical.choose_spec h).2
  have hsurj : ∀ i < s.nodes.length, ∃ a < P.m, C.vx a = i := fun i hi => C.aff_vx_surj hi
  have hgetT : ∀ a < P.m, (aff_tsk sp X).nodes.getD a dfltNode =
      ⟨C.K a, 0, budget (C.K a) - load s (C.vx a)⟩ := by
    intro a ha
    unfold aff_tsk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hm]; exact ha)]
    simp only [Option.map_some, Option.getD_some]
    rw [hK a ha, hpl a ha]
  let fl : Edge → Bool := fun E => decide (σ E.b < σ E.a) && !aff_isSo4 (kindAt s E.b)
  -- the edges
  have hsE : ∀ e < P.edges.length, (aff_tsk sp X).edges.getD e dE =
      imgE σ fl (C.sE e) := by
    intro e he
    have hu := (hord e he)
    have hr := C.rng e he
    have hh := C.sE_half he
    have hT : (aff_tsk sp X).edges.getD e dE =
        (if C.K (pE P e).1 = .so4 then
          (⟨(pE P e).2, (pE P e).1, C.Rp e (pE P e).2, C.Rp e (pE P e).1, true⟩ : Edge)
        else ⟨(pE P e).1, (pE P e).2, C.Rp e (pE P e).1, C.Rp e (pE P e).2, true⟩) := by
      unfold aff_tsk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hlen]; exact he)]
      simp only [Option.map_some, Option.getD_some]
      rw [hR e he, hee, hK _ hr.1]; rfl
    rw [hT]
    have hsa := (aff_sedge D hfs hff (C.ks_lt e he) hh).2
    rcases C.sE_ends he with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · have r1 := C.crep_a he ha; have r2 := C.crep_b he hb'
      have hKu : C.K (pE P e).1 ≠ .so4 := by unfold K; rw [← ha]; exact hsa
      rw [if_neg hKu]
      have hfl : fl (C.sE e) = false := by
        show (decide (σ (C.sE e).b < σ (C.sE e).a) && _) = false
        rw [ha, hb', hσ _ hr.1, hσ _ hr.2]; simp; omega
      unfold imgE mapE; rw [hfl]; simp only [Bool.false_eq_true, if_false]
      unfold Rp; rw [r1, r2, ha, hb', hσ _ hr.1, hσ _ hr.2, hh]
    · have r1 := C.crep_b he hb'; have r2 := C.crep_a he ha
      have hfl : fl (C.sE e) = !aff_isSo4 (C.K (pE P e).1) := by
        show (decide (σ (C.sE e).b < σ (C.sE e).a) && _) = _
        rw [ha, hb', hσ _ hr.1, hσ _ hr.2]; simp [hu.1]; rfl
      by_cases h4 : C.K (pE P e).1 = .so4
      · rw [if_pos h4]
        have : fl (C.sE e) = false := by rw [hfl, h4]; rfl
        unfold imgE mapE; rw [this]; simp only [Bool.false_eq_true, if_false]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr.1, hσ _ hr.2, hh]
      · rw [if_neg h4]
        have : fl (C.sE e) = true := by
          rw [hfl]; unfold aff_isSo4; split
          · rename_i h; exact absurd h h4
          · rfl
        unfold imgE mapE flipE; rw [this]; simp only [if_true]
        unfold Rp; rw [r1, r2, ha, hb', hσ _ hr.1, hσ _ hr.2, hh]
  -- the skeleton edges are the images of the pattern edges
  have hlenE : s.edges.length = P.edges.length := by
    have hp : ((List.range P.edges.length).map C.ks).Perm (List.range s.edges.length) := by
      refine N2.Catalogue.perm_of_nodup_mem ?_ List.nodup_range fun k => ?_
      · exact ade_nodup_map List.nodup_range (fun e he e' he' h =>
          C.ks_inj e (List.mem_range.mp he) e' (List.mem_range.mp he') h)
      · simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨e, he, rfl⟩; exact C.ks_lt e he
        · intro hk; exact C.aff_onto hP hends' k hk
    have := hp.length_eq; simpa using this.symm
  have hpE : ((List.range P.edges.length).map C.sE).Perm s.edges := by
    have hp : ((List.range P.edges.length).map C.ks).Perm (List.range s.edges.length) := by
      refine N2.Catalogue.perm_of_nodup_mem ?_ List.nodup_range fun k => ?_
      · exact ade_nodup_map List.nodup_range (fun e he e' he' h =>
          C.ks_inj e (List.mem_range.mp he) e' (List.mem_range.mp he') h)
      · simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨e, he, rfl⟩; exact C.ks_lt e he
        · intro hk; exact C.aff_onto hP hends' k hk
    have h1 := hp.map (fun k => s.edges.getD k dE)
    rw [List.map_map] at h1
    have h2 : (List.range s.edges.length).map (fun k => s.edges.getD k dE) = s.edges := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    rw [h2] at h1
    exact h1
  have hTE : (aff_tsk sp X).edges = (List.range P.edges.length).map (fun e => imgE σ fl (C.sE e)) := by
    apply List.ext_getElem (by simp [aff_tsk, hlen])
    intro i h1 h2
    have hi : i < P.edges.length := by simpa using h2
    rw [List.getElem_map, List.getElem_range, ← hsE i hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1]; rfl
  refine ⟨σ, C.vx, fl, ?_⟩
  refine ⟨by simp [aff_tsk, hm, hn], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurj i hi
    rw [hσ a ha, hn]; exact ha
  · intro j hj; rw [hn] at hj; exact C.vx_lt hj
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurj i hi
    rw [hσ a ha]
  · intro j hj; rw [hn] at hj; exact hσ j hj
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurj i hi
    rw [hσ a ha]
    unfold kindAt; rw [show (⟨.so4, 0, 0⟩ : Node) = dfltNode from rfl, hgetT a ha]; rfl
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := hsurj i hi
    rw [hσ a ha, hgetT a ha]
    have := ade_budget_eq hb (C.vx_lt ha)
    show budget (C.K a) - load s (C.vx a) = _
    unfold K; omega
  · rw [hTE]
    have := hpE.map (imgE σ fl)
    rw [List.map_map] at this
    exact this
  · intro E hE' hfl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hE'
    have hEk : s.edges[k] = s.edges.getD k dE := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    rw [hEk] at hfl ⊢
    refine ⟨(aff_sedge D hfs hff hk (C.half k hk)).2, fun h4 => ?_⟩
    have : fl (s.edges.getD k dE) = false := by
      show (decide _ && !aff_isSo4 (kindAt s (s.edges.getD k dE).b)) = false
      rw [h4]; simp [aff_isSo4]
    rw [this] at hfl; cases hfl

end TreeCtx

end N2.HU
