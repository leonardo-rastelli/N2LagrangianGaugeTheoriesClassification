import N2Classification.Higgsless.Cover.ADEDtW
import N2Classification.Higgsless.Cover.TrunkLeaf
import N2Classification.Higgsless.Witness.D4

/-!
# Placing tree patterns with residual leaves on any skeleton (`fir_`)

`FirPl s P t d` places the orthosymplectic quiver `patQ P t d` of a tree pattern `P` on a
skeleton `s`: real pattern vertices go to non-`so4` skeleton nodes with an orthosymplectic role
`ρ v` (type `t v`, dimension `≥ d v`), pattern edges between real vertices go injectively to half
skeleton edges playing these roles at both ends, and **virtual** vertices (`SO(1)` leaves) are
residual `½□` at their `USp` neighbour (`tk_leafOK`), as in the paper's *extended graph* (one
`1`-gon drawn as a leaf).

* `FirPl.witness`: a witness of `patQ P t d` gives a Higgs witness of every flavor-free
  realisation, provided the `SO(8)` pattern vertices see one weight on their real edges
  (`FirPl.Uni`, automatic under `D4Uniform`, `FirPl.uni_of`).
* `fir_dtPl_witness`: the case `P = D̃_M` (`ade_dtW`, all `M ≥ 1`), and `fir_starPl_witness`, the
  `D̃₄` star (`USp(2)[SO(1)⁴]`, `SO(4)[USp(2)⁴]`).

Unlike `AdeSub.witness` there is no global `D4Uniform`; unlike `LPat` the pattern ranks are only
lower bounds (`Witness.ofEmb` padding), so one parametric certificate covers every rank.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **A tree pattern `patQ P t d` placed on `s`, with residual leaves.** -/
structure FirPl (s : Skeleton) (P : Pattern) (t : Nat → Bool) (d : Nat → Nat) where
  nd : Nat → Nat
  virt : Nat → Bool
  sk : Nat → Nat
  fw : Nat → Bool
  ρ : Nat → Role
  inc : Nat → Nat
  rng : ∀ e < P.edges.length, (pE P e).1 < P.m ∧ (pE P e).2 < P.m
  wf : (patQ P t d).WF
  vdim : ∀ v < P.m, virt v = true → d v = 1 ∧ t v = true
  node : ∀ v < P.m, virt v = false → nd v < s.nodes.length ∧ kindAt s (nd v) ≠ .so4
  sd : ∀ v < P.m, virt v = false → (ade_SD (ρ v)).isSome ∧ roleSO (ρ v) = t v ∧
    d v ≤ roleDim (ρ v)
  edge : ∀ e < P.edges.length, virt (pE P e).1 = false → virt (pE P e).2 = false →
    sk e < s.edges.length ∧ (s.edges.getD (sk e) dE).half = true ∧
    EdgeOK s (s.edges.getD (sk e) dE) (fw e) (nd (pE P e).1) (nd (pE P e).2)
      (ρ (pE P e).1) (ρ (pE P e).2)
  inj : ∀ e < P.edges.length, ∀ e' < P.edges.length,
    virt (pE P e).1 = false → virt (pE P e).2 = false →
    virt (pE P e').1 = false → virt (pE P e').2 = false → sk e = sk e' → e = e'
  leaf : ∀ e < P.edges.length, ∀ v w, ((pE P e).1 = v ∧ (pE P e).2 = w ∨
      (pE P e).1 = w ∧ (pE P e).2 = v) → virt v = true →
    leafRole (kindAt s (nd w)) = some (ρ w) ∧
    tk_leafOK (kindAt s (nd w)) (s.nodes.getD (nd w) dfltNode).residual = true
  leaf_inj : ∀ e < P.edges.length, ∀ e' < P.edges.length, ∀ v w v' w',
    ((pE P e).1 = v ∧ (pE P e).2 = w ∨ (pE P e).1 = w ∧ (pE P e).2 = v) → virt v = true →
    ((pE P e').1 = v' ∧ (pE P e').2 = w' ∨ (pE P e').1 = w' ∧ (pE P e').2 = v') →
    virt v' = true → nd w = nd w' → e = e'
  inc_ok : ∀ v < P.m, virt v = false → inc v < P.edges.length ∧
    virt (pE P (inc v)).1 = false ∧ virt (pE P (inc v)).2 = false ∧
    ((pE P (inc v)).1 = v ∨ (pE P (inc v)).2 = v)

namespace FirPl
variable {s : Skeleton} {P : Pattern} {t : Nat → Bool} {d : Nat → Nat} (F : FirPl s P t d)

include F in
/-- The two ends of a pattern edge have opposite types. -/
theorem alt {e : Nat} (he : e < P.edges.length) : t (pE P e).1 ≠ t (pE P e).2 := by
  have h := F.wf.edge_types e (by rw [patQ_ne]; exact he)
  rw [patQ_eso P t d he, patQ_esp P t d he] at h
  show t (pE P e).1 ≠ t (pE P e).2
  have hso : (patQ P t d).so = t := rfl
  rw [hso] at h
  split at h <;> simp_all

/-- At most one end of a pattern edge is virtual: the `USp` end is real. -/
theorem real_of_usp {v : Nat} (hv : v < P.m) (ht : t v = false) : F.virt v = false := by
  cases h : F.virt v
  · rfl
  · rw [(F.vdim v hv h).2] at ht; exact absurd ht (by decide)

theorem eso_real_iff {e : Nat} (he : e < P.edges.length) :
    F.virt ((patQ P t d).eso e) = false ↔
      F.virt (pE P e).1 = false ∧ F.virt (pE P e).2 = false := by
  have ha := F.alt he
  have r := F.rng e he
  rw [patQ_eso P t d he]
  cases h1 : t (pE P e).1
  · have h2 : t (pE P e).2 = true := by revert ha; rw [h1]; cases t (pE P e).2 <;> simp
    simp only [Bool.false_eq_true, if_false]
    have := F.real_of_usp r.1 h1
    constructor
    · intro h; exact ⟨this, h⟩
    · intro h; exact h.2
  · have h2 : t (pE P e).2 = false := by revert ha; rw [h1]; cases t (pE P e).2 <;> simp
    simp only [if_true]
    have := F.real_of_usp r.2 h2
    constructor
    · intro h; exact ⟨h, this⟩
    · intro h; exact h.1

/-- The underlying `AdeSub`. -/
def toSub : AdeSub s (patQ P t d) where
  nV := P.m
  node := F.nd
  virt := F.virt
  sk := F.sk
  fwd e := if t (pE P e).1 then F.fw e else !F.fw e
  ρ := F.ρ
  inc := F.inc
  wf := F.wf
  bnd e he := by
    rw [patQ_ne] at he
    have r := F.rng e he
    rw [patQ_eso P t d he, patQ_esp P t d he]
    split <;> exact ⟨by omega, by omega⟩
  vdim v hv h := F.vdim v hv h
  node_lt v hv h := F.node v hv h
  sd v hv h := F.sd v hv h
  sk_lt e he hv := by
    rw [patQ_ne] at he
    obtain ⟨h1, h2⟩ := (F.eso_real_iff he).mp hv
    obtain ⟨k, hh, hok⟩ := F.edge e he h1 h2
    refine ⟨k, hh, ?_⟩
    rw [patQ_eso P t d he, patQ_esp P t d he]
    unfold EdgeOK at hok ⊢
    by_cases ht : t (pE P e).1 = true
    · simp only [ht, if_true]; exact hok
    · simp only [ht, if_false, Bool.false_eq_true]
      cases hf : F.fw e
      · rw [hf] at hok; simp only [Bool.false_eq_true, if_false] at hok
        simp only [Bool.not_false, if_true]
        exact ⟨hok.2.1, hok.1, hok.2.2.2, hok.2.2.1⟩
      · rw [hf] at hok; simp only [if_true] at hok
        simp only [Bool.not_true, Bool.false_eq_true, if_false]
        exact ⟨hok.2.1, hok.1, hok.2.2.2, hok.2.2.1⟩
  sk_inj e he e' he' hv hv' h := by
    rw [patQ_ne] at he he'
    obtain ⟨a1, a2⟩ := (F.eso_real_iff he).mp hv
    obtain ⟨b1, b2⟩ := (F.eso_real_iff he').mp hv'
    exact F.inj e he e' he' a1 a2 b1 b2 h
  leaf_inj e he e' he' hv hv' h := by
    rw [patQ_ne] at he he'
    have g : ∀ {e}, e < P.edges.length → F.virt ((patQ P t d).eso e) = true →
        ((pE P e).1 = (patQ P t d).eso e ∧ (pE P e).2 = (patQ P t d).esp e ∨
          (pE P e).1 = (patQ P t d).esp e ∧ (pE P e).2 = (patQ P t d).eso e) := by
      intro e he _
      rw [patQ_eso P t d he, patQ_esp P t d he]
      split
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact F.leaf_inj e he e' he' _ _ _ _ (g he hv) hv (g he' hv') hv' h
  inc_ok v hv hr := by
    obtain ⟨h1, h2, h3, h4⟩ := F.inc_ok v hv hr
    refine ⟨by rw [patQ_ne]; exact h1, (F.eso_real_iff h1).mpr ⟨h2, h3⟩, ?_⟩
    rw [patQ_eso P t d h1, patQ_esp P t d h1]
    split
    · rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases h4 with h | h
      · exact Or.inr h
      · exact Or.inl h

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- **Local uniformity** at the `SO(8)` pattern vertices (real edges only). -/
def Uni : Prop :=
  ∀ e < P.edges.length, ∀ e' < P.edges.length,
    F.virt (pE P e).1 = false → F.virt (pE P e).2 = false →
    F.virt (pE P e').1 = false → F.virt (pE P e').2 = false →
    ∀ v, ((pE P e).1 = v ∨ (pE P e).2 = v) → ((pE P e').1 = v ∨ (pE P e').2 = v) →
    fs.getD (D.φ (F.nd v)) .G2 = .D 4 →
    wAt (D.hyp (F.sk e)) (D.φ (F.nd v)) = wAt (D.hyp (F.sk e')) (D.φ (F.nd v))

theorem uni_of (hU : D4Uniform fs c) : F.Uni D := by
  intro e he e' he' a1 a2 b1 b2 v hv hv' h4
  have A := F.toSub
  have ce := F.eso_real_iff he
  have ce' := F.eso_real_iff he'
  have hen : e < (patQ P t d).ne := by rw [patQ_ne]; exact he
  have hen' : e' < (patQ P t d).ne := by rw [patQ_ne]; exact he'
  have hve : v = (patQ P t d).eso e ∨ v = (patQ P t d).esp e := by
    rw [patQ_eso P t d he, patQ_esp P t d he]; split <;> rcases hv with h | h <;> simp [h]
  have hve' : v = (patQ P t d).eso e' ∨ v = (patQ P t d).esp e' := by
    rw [patQ_eso P t d he', patQ_esp P t d he']; split <;> rcases hv' with h | h <;> simp [h]
  obtain ⟨m1, l1, t1, r1⟩ := F.toSub.endFacts D hen (ce.mpr ⟨a1, a2⟩) hve
  obtain ⟨m2, _, t2, r2⟩ := F.toSub.endFacts D hen' (ce'.mpr ⟨b1, b2⟩) hve'
  exact hU _ l1 h4 _ m1 _ m2 t1 t2

/-- `AdeSub.wt_eq` under local uniformity. -/
theorem wt_eq (hu : F.Uni D) {e : Nat} (he : e < (patQ P t d).ne)
    (hv : F.toSub.virt ((patQ P t d).eso e) = false)
    {v : Nat} (hve : v = (patQ P t d).eso e ∨ v = (patQ P t d).esp e) :
    wAt (D.hyp (F.toSub.sk e)) (D.φ (F.toSub.node v)) = F.toSub.wt D v := by
  have A := F.toSub
  have he' : e < P.edges.length := by rw [patQ_ne] at he; exact he
  have hvn : v < P.m := by
    have := F.toSub.bnd e he
    rcases hve with rfl | rfl
    · exact this.1
    · exact this.2
  have hvr : F.virt v = false := by
    rcases hve with rfl | rfl
    · exact hv
    · exact F.toSub.esp_real he
  obtain ⟨hi, hiv, hio⟩ := F.toSub.inc_ok v hvn hvr
  obtain ⟨m1, l1, t1, r1⟩ := F.toSub.endFacts D he hv hve
  obtain ⟨m2, _, t2, r2⟩ := F.toSub.endFacts D hi hiv (v := v) (by rcases hio with h | h <;> simp [h])
  show wAt (D.hyp (F.sk e)) (D.φ (F.nd v)) = wAt (D.hyp (F.sk (F.inc v))) (D.φ (F.nd v))
  by_cases h4 : fs.getD (D.φ (F.nd v)) .G2 = .D 4
  · have hi' : F.inc v < P.edges.length := by rw [patQ_ne] at hi; exact hi
    obtain ⟨a1, a2⟩ := (F.eso_real_iff he').mp hv
    obtain ⟨b1, b2⟩ := (F.eso_real_iff hi').mp hiv
    have hv1 : (pE P e).1 = v ∨ (pE P e).2 = v := by
      rcases hve with rfl | rfl
      · rw [patQ_eso P t d he']; split <;> simp
      · rw [patQ_esp P t d he']; split <;> simp
    have hv2 : (pE P (F.inc v)).1 = v ∨ (pE P (F.inc v)).2 = v := (F.inc_ok v hvn hvr).2.2.2
    exact hu e he' _ hi' a1 a2 b1 b2 v hv1 hv2 h4
  · exact ade_role_uniq h4 r1 r2 (F.sd v hvn hvr).1

/-- Residual leaves supply the leaf hypers. -/
theorem leaves (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) :
    F.toSub.pat.Leaves D (F.toSub.wt D) := by
  intro e he hv
  have he' : e < P.edges.length := by
    have : (F.toSub.big).ne = (patQ P t d).ne := rfl
    rw [this, patQ_ne] at he; exact he
  have hv' : F.virt ((patQ P t d).eso e) = true := hv
  have hpair : (pE P e).1 = (patQ P t d).eso e ∧ (pE P e).2 = (patQ P t d).esp e ∨
      (pE P e).1 = (patQ P t d).esp e ∧ (pE P e).2 = (patQ P t d).eso e := by
    rw [patQ_eso P t d he', patQ_esp P t d he']
    split
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨hlr, hok⟩ := F.leaf e he' _ _ hpair hv'
  have hen : e < (patQ P t d).ne := by rw [patQ_ne]; exact he'
  have hsp := (F.toSub.bnd e hen).2
  have hspr := F.toSub.esp_real hen
  have hn := (F.node _ hsp hspr).1
  obtain ⟨h, hm, hl, hrole⟩ := tk_leaf hfs hff D hD hn hlr hok
  refine ⟨h, hm, hl, ?_⟩
  have h4 := tk_leafRole_ne4 hlr (D.kind _ hn _ (self_mem_nodeFacs _))
  obtain ⟨hi, hiv, hio⟩ := F.toSub.inc_ok _ hsp hspr
  obtain ⟨_, _, _, r2⟩ := F.toSub.endFacts D hi hiv (v := (patQ P t d).esp e)
    (by rcases hio with h | h <;> simp [h])
  exact ade_role_uniq h4 hrole r2 (F.sd _ hsp hspr).1

/-- **A placed pattern with a witness gives a Higgs witness.** -/
theorem witness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : F.Uni D)
    (W : Witness GI (patQ P t d)) : HasHiggsWitness fs c := by
  refine F.toSub.pat.ofWitness D hff (F.toSub.wt D) (F.leaves D hfs hff hD) ?_ ?_
    (Witness.ofEmb F.toSub.wf F.toSub.big_wf F.toSub.emb W)
  · intro e he hv
    exact ⟨F.wt_eq D hu he hv (Or.inl rfl), F.wt_eq D hu he hv (Or.inr rfl)⟩
  · intro v hv hvr
    show RoleModel _ (F.toSub.wt D v) ((patQ P t d).so v)
      (if v < F.toSub.nV ∧ F.toSub.virt v = false then roleDim (F.toSub.ρ v) else (patQ P t d).dim v)
    rw [if_pos ⟨hv, hvr⟩]
    obtain ⟨hi, hiv, hio⟩ := F.toSub.inc_ok v hv hvr
    obtain ⟨_, l, _, r⟩ := F.toSub.endFacts D hi hiv (v := v) (by rcases hio with h | h <;> simp [h])
    obtain ⟨hs, hso, _⟩ := F.toSub.sd v hv hvr
    rw [← hso]
    exact ade_role_model (cov_adm hfs l) r (ade_SD_eq hs)

end FirPl

/-! ## `D̃_M` and the `D̃₄` star -/

/-- **`D̃_M` placed on a skeleton (all `M ≥ 1`, both end types).** -/
theorem fir_dt_witness {s : Skeleton} {fs : List Factor} {c : List SHyper} {b0 : Bool} {M : Nat}
    (hM : 1 ≤ M) (F : FirPl s (dtilde M) (dtT b0 M) (dtD b0 M)) (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (D : RealData s fs c) (hD : D.ResEq) (hu : F.Uni D) :
    HasHiggsWitness fs c :=
  F.witness D hfs hff hD hu (Classical.choice (ade_dtW b0 M hM))

/-- `USp(2)[SO(1)⁴]` on the numbering of `D̃₄ = dtilde 0`. -/
def fir_dt0uEmb : Emb wD4uQ (patQ (dtilde 0) (dtT false 0) (dtD false 0)) :=
  ade_dtEmb 5 id id (by decide) (by intro v _ v' _ h; exact h) (by decide) (by
    intro e e' _ _ h; exact h) (by decide) (by
      intro v
      by_cases h : v < 5
      · revert v; decide
      · simp [wD4uQ, mkQ, List.getD_eq_getElem?_getD, show 5 ≤ v by omega])

/-- `SO(4)[USp(2)⁴]` on the numbering of `D̃₄ = dtilde 0`. -/
def fir_dt0oEmb : Emb wD4oQ (patQ (dtilde 0) (dtT true 0) (dtD true 0)) :=
  ade_dtEmb 5 id id (by decide) (by intro v _ v' _ h; exact h) (by decide) (by
    intro e e' _ _ h; exact h) (by decide) (by
      intro v
      by_cases h : v < 5
      · revert v; decide
      · simp [wD4oQ, mkQ, List.getD_eq_getElem?_getD, show 5 ≤ v by omega])

/-- **`D̃_M` witnesses for every `M`** (including the star `M = 0`). -/
theorem fir_dtW (b0 : Bool) (M : Nat) :
    Nonempty (Witness GI (patQ (dtilde M) (dtT b0 M) (dtD b0 M))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · cases b0
    · exact ⟨Witness.ofEmb wD4u_wf (dt_wf _ _) fir_dt0uEmb wD4u⟩
    · exact ⟨Witness.ofEmb wD4o_wf (dt_wf _ _) fir_dt0oEmb wD4o⟩
  · exact ade_dtW b0 M hM

/-- **`D̃_M` (and the `D̃₄` star) placed on a skeleton.** -/
theorem fir_dt_witness' {s : Skeleton} {fs : List Factor} {c : List SHyper} {b0 : Bool} {M : Nat}
    (F : FirPl s (dtilde M) (dtT b0 M) (dtD b0 M)) (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (D : RealData s fs c) (hD : D.ResEq) (hu : F.Uni D) :
    HasHiggsWitness fs c :=
  F.witness D hfs hff hD hu (Classical.choice (fir_dtW b0 M))

end N2.HU

/-! ## `D̃_M` placements from chain data -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The ends of the pattern edges of `D̃_M`. -/
theorem fir_dt_ends (M : Nat) {e : Nat} (he : e < M + 4) :
    (e < 4 ∧ pE (dtilde M) e = (M + 1 + e, if e < 2 then 0 else M)) ∨
    (4 ≤ e ∧ pE (dtilde M) e = (e - 4, e - 3)) := by
  by_cases h : e < 4
  · exact Or.inl ⟨h, dt_pE_leaf M h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    have := dt_pE_path M (i := e - 4) (by omega)
    rw [show 4 + (e - 4) = e by omega, show e - 4 + 1 = e - 3 by omega] at this
    exact this

/-- The pattern edges of `D̃_M` are distinct as unordered pairs. -/
theorem fir_dt_pair_inj (M : Nat) {e e' : Nat} (he : e < M + 4) (he' : e' < M + 4)
    (h : (pE (dtilde M) e).1 = (pE (dtilde M) e').1 ∧ (pE (dtilde M) e).2 = (pE (dtilde M) e').2 ∨
      (pE (dtilde M) e).1 = (pE (dtilde M) e').2 ∧ (pE (dtilde M) e).2 = (pE (dtilde M) e').1) :
    e = e' := by
  rcases fir_dt_ends M he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases fir_dt_ends M he' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] at h <;>
    simp only at h <;> (repeat' split at h) <;> omega

theorem fir_edgeOK_ends {s : Skeleton} {E : Edge} {f : Bool} {i j : Nat} {ρi ρj : Role}
    (h : EdgeOK s E f i j ρi ρj) : (E.a = i ∧ E.b = j) ∨ (E.b = i ∧ E.a = j) := by
  unfold EdgeOK at h
  split at h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.1, h.2.1⟩

/-- **Chain data for `D̃_M`**: path vertices `0 … M`, leaves `M+1, M+2` at `0` and `M+3, M+4`
at `M`; only leaves may be virtual (residual `½□`), at most one per end. -/
structure FirDt (s : Skeleton) (b0 : Bool) (M : Nat) where
  nd : Nat → Nat
  virt : Nat → Bool
  sk : Nat → Nat
  fw : Nat → Bool
  ρ : Nat → Role
  vleaf : ∀ v < M + 5, virt v = true → M < v ∧ dtD b0 M v = 1 ∧ dtT b0 M v = true
  node : ∀ v < M + 5, virt v = false → nd v < s.nodes.length ∧ kindAt s (nd v) ≠ .so4
  ndinj : ∀ v < M + 5, ∀ v' < M + 5, virt v = false → virt v' = false → nd v = nd v' → v = v'
  sd : ∀ v < M + 5, virt v = false → (ade_SD (ρ v)).isSome ∧ roleSO (ρ v) = dtT b0 M v ∧
    dtD b0 M v ≤ roleDim (ρ v)
  edge : ∀ e < M + 4, virt (pE (dtilde M) e).1 = false → virt (pE (dtilde M) e).2 = false →
    sk e < s.edges.length ∧ (s.edges.getD (sk e) dE).half = true ∧
    EdgeOK s (s.edges.getD (sk e) dE) (fw e) (nd (pE (dtilde M) e).1) (nd (pE (dtilde M) e).2)
      (ρ (pE (dtilde M) e).1) (ρ (pE (dtilde M) e).2)
  leaf : ∀ j < 4, virt (M + 1 + j) = true →
    leafRole (kindAt s (nd (if j < 2 then 0 else M))) = some (ρ (if j < 2 then 0 else M)) ∧
    tk_leafOK (kindAt s (nd (if j < 2 then 0 else M)))
      (s.nodes.getD (nd (if j < 2 then 0 else M)) dfltNode).residual = true
  vone : ∀ j < 4, ∀ j' < 4, virt (M + 1 + j) = true → virt (M + 1 + j') = true →
    (if j < 2 then 0 else M) = (if j' < 2 then 0 else M) → j = j'

namespace FirDt
variable {s : Skeleton} {b0 : Bool} {M : Nat} (C : FirDt s b0 M)

theorem path_real {v : Nat} (hv : v ≤ M) : C.virt v = false := by
  cases h : C.virt v
  · rfl
  · have := (C.vleaf v (by omega) h).1; omega

/-- A real incident pattern edge of every real vertex. -/
def inc (v : Nat) : Nat :=
  if v ≤ M then
    (if M = 0 then (if C.virt 1 = true then 1 else 0) else if v < M then 4 + v else M + 3)
  else v - M - 1

theorem inc_ok (v : Nat) (hv : v < M + 5) (hr : C.virt v = false) :
    C.inc v < M + 4 ∧ C.virt (pE (dtilde M) (C.inc v)).1 = false ∧
      C.virt (pE (dtilde M) (C.inc v)).2 = false ∧
      ((pE (dtilde M) (C.inc v)).1 = v ∨ (pE (dtilde M) (C.inc v)).2 = v) := by
  unfold inc
  by_cases hvM : v ≤ M
  · rw [if_pos hvM]
    by_cases hM : M = 0
    · subst hM
      have hv0 : v = 0 := by omega
      subst hv0
      rw [if_pos rfl]
      by_cases h1 : C.virt 1 = true
      · rw [if_pos h1]
        have h2 : C.virt 2 = false := by
          cases h2 : C.virt 2
          · rfl
          · have := C.vone 0 (by omega) 1 (by omega) h1 h2 rfl; omega
        rw [dt_pE_leaf 0 (j := 1) (by omega)]
        exact ⟨by omega, h2, C.path_real (by simp), by simp⟩
      · rw [if_neg h1]
        rw [dt_pE_leaf 0 (j := 0) (by omega)]
        exact ⟨by omega, by simpa using h1, C.path_real (by simp), by simp⟩
    · rw [if_neg hM]
      by_cases hvl : v < M
      · rw [if_pos hvl, dt_pE_path M hvl]
        exact ⟨by omega, C.path_real (by omega), C.path_real (by omega), Or.inl rfl⟩
      · rw [if_neg hvl]
        rcases fir_dt_ends M (e := M + 3) (by omega) with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · rw [h2]
          exact ⟨by omega, C.path_real (by omega), C.path_real (by omega), Or.inr (by omega)⟩
  · rw [if_neg hvM]
    rw [dt_pE_leaf M (j := v - M - 1) (by omega), show M + 1 + (v - M - 1) = v by omega]
    refine ⟨by omega, hr, C.path_real (by split <;> omega), Or.inl rfl⟩

/-- The leaf edge of a virtual vertex. -/
theorem virt_edge {e v w : Nat} (he : e < M + 4)
    (hp : (pE (dtilde M) e).1 = v ∧ (pE (dtilde M) e).2 = w ∨
      (pE (dtilde M) e).1 = w ∧ (pE (dtilde M) e).2 = v) (hv : C.virt v = true) :
    e < 4 ∧ v = M + 1 + e ∧ w = (if e < 2 then 0 else M) := by
  have hvM := (C.vleaf v (by
      rcases fir_dt_ends M he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hp <;> simp only at hp <;>
        (repeat' split at hp) <;> omega) hv).1
  rcases fir_dt_ends M he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at hp <;> simp only at hp
  · refine ⟨h1, ?_, ?_⟩ <;> (repeat' split at hp) <;> (repeat' split) <;> omega
  · omega

/-- **The placement.** -/
def toPl : FirPl s (dtilde M) (dtT b0 M) (dtD b0 M) where
  nd := C.nd
  virt := C.virt
  sk := C.sk
  fw := C.fw
  ρ := C.ρ
  inc := C.inc
  rng e he := by
    rw [dt_len] at he
    rw [dt_m]
    rcases fir_dt_ends M he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> simp only <;>
      (repeat' split) <;> omega
  wf := dt_wf b0 M
  vdim v hv h := by rw [dt_m] at hv; exact ⟨(C.vleaf v hv h).2.1, (C.vleaf v hv h).2.2⟩
  node v hv h := by rw [dt_m] at hv; exact C.node v hv h
  sd v hv h := by rw [dt_m] at hv; exact C.sd v hv h
  edge e he h1 h2 := by rw [dt_len] at he; exact C.edge e he h1 h2
  inj e he e' he' a1 a2 b1 b2 hk := by
    rw [dt_len] at he he'
    obtain ⟨_, _, ok⟩ := C.edge e he a1 a2
    obtain ⟨_, _, ok'⟩ := C.edge e' he' b1 b2
    rw [hk] at ok
    have r := fun e (he : e < M + 4) => (show (pE (dtilde M) e).1 < M + 5 ∧
        (pE (dtilde M) e).2 < M + 5 by
      rcases fir_dt_ends M he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> simp only <;>
        (repeat' split) <;> omega)
    have i1 := fun {u u'} (hu : u < M + 5) (hu' : u' < M + 5) hr hr' (h : C.nd u = C.nd u') =>
      C.ndinj u hu u' hu' hr hr' h
    apply fir_dt_pair_inj M he he'
    rcases fir_edgeOK_ends ok with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
      rcases fir_edgeOK_ends ok' with ⟨y1, y2⟩ | ⟨y1, y2⟩
    · exact Or.inl ⟨i1 (r e he).1 (r e' he').1 a1 b1 (x1.symm.trans y1),
        i1 (r e he).2 (r e' he').2 a2 b2 (x2.symm.trans y2)⟩
    · exact Or.inr ⟨i1 (r e he).1 (r e' he').2 a1 b2 (x1.symm.trans y2),
        i1 (r e he).2 (r e' he').1 a2 b1 (x2.symm.trans y1)⟩
    · exact Or.inr ⟨i1 (r e he).1 (r e' he').2 a1 b2 (x1.symm.trans y2),
        i1 (r e he).2 (r e' he').1 a2 b1 (x2.symm.trans y1)⟩
    · exact Or.inl ⟨i1 (r e he).1 (r e' he').1 a1 b1 (x1.symm.trans y1),
        i1 (r e he).2 (r e' he').2 a2 b2 (x2.symm.trans y2)⟩
  leaf e he v w hp hv := by
    rw [dt_len] at he
    obtain ⟨h1, rfl, rfl⟩ := C.virt_edge he hp hv
    exact C.leaf e h1 hv
  leaf_inj e he e' he' v w v' w' hp hv hp' hv' hw := by
    rw [dt_len] at he he'
    obtain ⟨h1, rfl, rfl⟩ := C.virt_edge he hp hv
    obtain ⟨h1', rfl, rfl⟩ := C.virt_edge he' hp' hv'
    have hw' := C.ndinj _ (by split <;> omega) _ (by split <;> omega)
      (C.path_real (by split <;> omega)) (C.path_real (by split <;> omega)) hw
    exact C.vone e h1 e' h1' hv hv' hw'
  inc_ok v hv hr := by
    rw [dt_m] at hv
    have := C.inc_ok v hv hr
    rw [dt_len]; exact this

end FirDt

/-- **`D̃_M` chain data give a Higgs witness.** -/
theorem fir_chain_witness {s : Skeleton} {fs : List Factor} {c : List SHyper} {b0 : Bool} {M : Nat}
    (C : FirDt s b0 M) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (D : RealData s fs c)
    (hD : D.ResEq) (hu : C.toPl.Uni D) : HasHiggsWitness fs c :=
  fir_dt_witness' C.toPl hfs hff D hD hu

/-- **Local uniformity of a placed `D̃` without `SO(8)` path vertex**: an `SO(8)` vertex is then a
leaf, on a single pattern edge. -/
theorem FirPl.uni_dtNoD4 {s : Skeleton} {b0 : Bool} {M : Nat}
    (F : FirPl s (dtilde M) (dtT b0 M) (dtD b0 M)) {fs : List Factor} {c : List SHyper}
    (D : RealData s fs c) (hno : ∀ v ≤ M, kindAt s (F.nd v) ≠ .fac (.D 4)) : F.Uni D := by
  intro e he e' he' a1 a2 _ _ v hv hv' h4
  have hvm : v < (dtilde M).m := by
    rcases hv with rfl | rfl
    · exact (F.rng e he).1
    · exact (F.rng e he).2
  have hvr : F.virt v = false := by
    rcases hv with rfl | rfl
    · exact a1
    · exact a2
  have hn := (F.node v hvm hvr).1
  have hk4 := D.kind _ hn (D.φ (F.nd v)) (self_mem_nodeFacs _)
  rw [h4] at hk4
  have hK : kindAt s (F.nd v) = .fac (.D 4) := by
    cases hkv : kindAt s (F.nd v) with
    | so4 => rw [hkv] at hk4; exact absurd hk4 (by simp [KindOK])
    | fac g =>
      rw [hkv] at hk4
      obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk4
      · rw [h1]
      · cases h2
  rw [dt_len] at he he'
  have hvM : M < v := by
    by_cases h : v ≤ M
    · exact absurd hK (hno v h)
    · omega
  have key : ∀ x < M + 4, ((pE (dtilde M) x).1 = v ∨ (pE (dtilde M) x).2 = v) → x = v - M - 1 := by
    intro x hx hxv
    rcases fir_dt_ends M hx with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h] at hxv <;> simp only at hxv
    · rcases hxv with rfl | h'
      · omega
      · exfalso; split at h' <;> omega
    · exfalso; rcases hxv with h' | h' <;> omega
  rw [key e he hv, key e' he' hv']

end N2.HU
