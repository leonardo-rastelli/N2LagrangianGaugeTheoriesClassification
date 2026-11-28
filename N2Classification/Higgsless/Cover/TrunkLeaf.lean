import N2Classification.Higgsless.Cover.TrunkLocal
import N2Classification.Higgsless.Residual
import N2Classification.Semisimple.FinalSOUSp

/-!
# Leaves and special nodes in skeleton patterns (`tk_`)

* **Leaf lemma** `tk_leaf`: at a node `i` of a flavor-free realisation whose residual `r > 0`
  only admits the defining irrep (`tk_leafOK k r`: every pseudoreal irrep of index
  `≤ r · T / budget` plays the role `leafRole k`, `uspF n` at `USp(2n)`, `uspF 1` at `SU(2)`),
  some node-local hyper of `D.Lc` sits at the factor of `i` with that role. This is the
  residual `½□` used as a virtual `SO(1)` leaf of a pattern.
* `LPat s Γ`: a pattern placed on a skeleton with virtual leaves (`TrkPat` plus leaves), and the
  content placement `LPat.cpat` (through `SkPat.toCPat`).
* `LPat.exWitness`: an `ExWitness` (ordinary nodes, and special nodes whose generators are the
  content's, e.g. mixed `SO(7)` / `USp(4)` nodes or `G₂`) gives `HasHiggsWitness`.
* `SkMap s t`, `LPat.map`: transport along an embedding of skeleta.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The residual equation and the leaf lemma -/

/-- The residual equation of a realisation, in terms of `RealData`. -/
def RealData.ResEq {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c) :
    Prop :=
  ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s D.φ D.ψ i,
    budget (kindAt s i) * lsum (D.Lc.map (contribAt (gaugeOf fs) a)) =
      (s.nodes.getD i dfltNode).residual * (fs.getD a .G2).data.target

theorem tk_realData {s : Skeleton} {fs : List Factor} {c : List SHyper} (h : Realizes s fs c) :
    ∃ D : RealData s fs c, D.ResEq := by
  obtain ⟨φ, ψ, hp, hk, he, R, Lc, hR, hreal, hc, hloc, hres⟩ := h
  exact ⟨⟨φ, ψ, hp, hk, he, R, Lc, hR, hreal, hc, hloc⟩, hres⟩

/-- The role of a leaf `½□` at a node of kind `k`. -/
def leafRole : Kind → Option Role
  | .fac (.C n) => some (.uspF n)
  | .fac (.A 1) => some (.uspF 1)
  | _ => none

/-- **Leaf test**: the residual `r` of a node of kind `k` is positive, at most half the budget,
and every pseudoreal irrep fitting in it plays the leaf role. -/
def tk_leafOK (k : Kind) (r : Nat) : Bool :=
  0 < r && 2 * r ≤ budget k && (kindFacs k).all fun f =>
    match tabOf f, leafRole k with
    | some t, some ρ => t.ents.all fun e =>
        !e.pr || !(decide (budget k * e.ind ≤ r * t.T)) || (roles f e.w).contains ρ
    | _, _ => false

theorem tk_lsum_pos {α : Type} {f : α → Nat} :
    ∀ {l : List α}, 0 < lsum (l.map f) → ∃ x ∈ l, 0 < f x
  | [], h => by simp [lsum] at h
  | x :: l, h => by
    simp only [List.map_cons, lsum] at h
    rcases Nat.eq_zero_or_pos (f x) with hx | hx
    · obtain ⟨y, hy, hy'⟩ := tk_lsum_pos (f := f) (l := l) (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

theorem tk_le_lsum {α : Type} {f : α → Nat} : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ lsum (l.map f)
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    simp only [List.map_cons, lsum]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := tk_le_lsum (f := f) h; omega

theorem tk_kindOK_D4 {k : Kind} (h : KindOK k (.D 4)) : k = .fac (.D 4) := by
  cases k with
  | so4 => exact absurd h (by simp [KindOK])
  | fac g =>
    obtain ⟨_, h1 | ⟨_, h2⟩⟩ := h
    · rw [h1]
    · cases h2

theorem tk_leafRole_ne4 {k : Kind} {ρ : Role} (h : leafRole k = some ρ) {f : Factor}
    (hk : KindOK k f) : f ≠ .D 4 := by
  rintro rfl
  rw [tk_kindOK_D4 hk] at h
  exact absurd h (by simp [leafRole])

/-- **Leaf lemma.** -/
theorem tk_leaf {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (D : RealData s fs c) (hD : D.ResEq) {i : Nat}
    (hi : i < s.nodes.length) {ρ : Role} (hρ : leafRole (kindAt s i) = some ρ)
    (hok : tk_leafOK (kindAt s i) (s.nodes.getD i dfltNode).residual = true) :
    ∃ h ∈ D.Lc, LocalAt (gaugeOf fs) h (D.φ i) ∧
      ρ ∈ roles (fs.getD (D.φ i) .G2) (wAt h (D.φ i)) := by
  have hmem : D.φ i ∈ nodeFacs s D.φ D.ψ i := self_mem_nodeFacs i
  have ha : D.φ i < fs.length := D.φ_lt hi
  have hK := D.kind i hi _ hmem
  have hres := hD i hi _ hmem
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres hok
  generalize hk : kindAt s i = k at hρ hok hK hres
  generalize hf : fs.getD (D.φ i) .G2 = f at hK hres ⊢
  have hfm := mem_kindFacs hK
  simp only [tk_leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hr0, h2r⟩, hall⟩ := hok
  have hf' := hall f hfm
  rw [hρ] at hf'
  cases ht : tabOf f with
  | none => rw [ht] at hf'; exact absurd hf' (by simp)
  | some t =>
  rw [ht] at hf'
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.contains_iff_mem] at hf'
  have hadm : f.Adm := by rw [← hf]; exact cov_adm hfs ha
  have hT := target_pos hadm
  have hbud : 0 < budget k := budget_pos_of hK
  have hpos : 0 < lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i))) := by
    rcases Nat.eq_zero_or_pos (lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i)))) with h0 | h0
    · rw [h0, Nat.mul_zero] at hres
      have := Nat.mul_pos hr0 hT; omega
    · exact h0
  obtain ⟨h, hm, hc⟩ := tk_lsum_pos hpos
  obtain ⟨hv, a', hl'⟩ := D.loc h hm
  have hl : LocalAt (gaugeOf fs) h (D.φ i) := by
    by_cases he : a' = D.φ i
    · rw [← he]; exact hl'
    · have := contribAt_trivial _ _ _ (hl'.2.2 _ (by rw [len_gaugeOf]; exact ha) (Ne.symm he))
      omega
  have hh : h.half = true := hff.1 h (D.mem_c_of_Lc hm)
  have hcon := contrib_local_half hfs hl hh
  have hfac : fac (gaugeOf fs) (D.φ i) = f.data := by rw [← hf]; exact fac_gaugeOf fs ha
  rw [hfac] at hcon
  have hle := tk_le_lsum (f := contribAt (gaugeOf fs) (D.φ i)) hm
  rw [hcon] at hle
  have hb1 : budget k * f.data.ind (wAt h (D.φ i)) ≤ r * f.data.target := by
    rw [← hres]; exact Nat.mul_le_mul_left _ hle
  have h2 : 2 * f.data.ind (wAt h (D.φ i)) ≤ f.data.target := by
    have e1 : budget k * (2 * f.data.ind (wAt h (D.φ i))) ≤ budget k * f.data.target := by
      have := Nat.mul_le_mul_right f.data.target h2r
      rw [Nat.mul_left_comm]; rw [Nat.mul_assoc] at this; omega
    exact Nat.le_of_mul_le_mul_left e1 hbud
  have hlen : (wAt h (D.φ i)).length = f.data.rank := by
    have := hv.2.1 (D.φ i) (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
  have hne : wAt h (D.φ i) ≠ f.data.zeroW := by
    have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
  obtain ⟨e, he, hew, hind, _, _, hp, hTe, _⟩ := tab_entry ht hlen hne h2
  have hpr : f.data.pseudoreal (wAt h (D.φ i)) = true := by
    obtain ⟨_, hodd⟩ := hv.2.2.2 hh
    unfold numPseudo at hodd
    rw [ssum_single (j := D.φ i) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
      have := hl.2.2 b hb hba
      unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
    revert hodd; cases f.data.pseudoreal (wAt h (D.φ i)) <;> simp
  refine ⟨h, hm, hl, ?_⟩
  rcases hf' e he with (h1 | h1) | h1
  · rw [← hp, hpr] at h1; exact absurd h1 (by decide)
  · exact absurd (by rw [← hind, hTe]; exact hb1) h1
  · rw [hew] at h1; exact h1

/-! ## Patterns with leaves -/

/-- **A pattern with virtual leaves placed on a skeleton.** Real nodes `v` (`virt v = false`) sit at
the skeleton node `τ v` with the role `ρ v`; real edges at the half skeleton edge `σ e`; a leaf edge
(`virt (eso e)`) is the residual `½□` at its `USp` end. -/
structure LPat (s : Skeleton) (Γ : OSQ) where
  nV : Nat
  τ : Nat → Nat
  virt : Nat → Bool
  σ : Nat → Nat
  fwd : Nat → Bool
  ρ : Nat → Role
  rep : Nat → Nat
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < nV ∧ Γ.esp e < nV
  vdim : ∀ v < nV, virt v = true → Γ.dim v = 1 ∧ Γ.so v = true
  nlt : ∀ v < nV, virt v = false → τ v < s.nodes.length
  kind : ∀ v < nV, virt v = false → kindAt s (τ v) ≠ .so4
  sd : ∀ v < nV, virt v = false → cov_roleSD (ρ v) = some (Γ.so v, Γ.dim v)
  elt : ∀ e < Γ.ne, virt (Γ.eso e) = false → σ e < s.edges.length
  eh : ∀ e < Γ.ne, virt (Γ.eso e) = false → (s.edges.getD (σ e) dE).half = true
  ea : ∀ e < Γ.ne, virt (Γ.eso e) = false →
    (s.edges.getD (σ e) dE).a = τ (if fwd e then Γ.eso e else Γ.esp e)
  eb : ∀ e < Γ.ne, virt (Γ.eso e) = false →
    (s.edges.getD (σ e) dE).b = τ (if fwd e then Γ.esp e else Γ.eso e)
  ra : ∀ e < Γ.ne, virt (Γ.eso e) = false → ∃ ρ', roleOf (kindAt s (s.edges.getD (σ e) dE).a)
    (s.edges.getD (σ e) dE).ra = some ρ' ∧ trk_orth ρ' = ρ (if fwd e then Γ.eso e else Γ.esp e)
  rb : ∀ e < Γ.ne, virt (Γ.eso e) = false → ∃ ρ', roleOf (kindAt s (s.edges.getD (σ e) dE).b)
    (s.edges.getD (σ e) dE).rb = some ρ' ∧ trk_orth ρ' = ρ (if fwd e then Γ.esp e else Γ.eso e)
  inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, virt (Γ.eso e) = false → virt (Γ.eso e') = false →
    σ e = σ e' → e = e'
  leaf : ∀ e < Γ.ne, virt (Γ.eso e) = true →
    leafRole (kindAt s (τ (Γ.esp e))) = some (ρ (Γ.esp e)) ∧
    tk_leafOK (kindAt s (τ (Γ.esp e))) (s.nodes.getD (τ (Γ.esp e)) dfltNode).residual = true
  leaf_inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, virt (Γ.eso e) = true → virt (Γ.eso e') = true →
    τ (Γ.esp e) = τ (Γ.esp e') → e = e'
  rep_lt : ∀ v < nV, virt v = false →
    rep v < Γ.ne ∧ virt (Γ.eso (rep v)) = false ∧ (Γ.eso (rep v) = v ∨ Γ.esp (rep v) = v)

namespace LPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : LPat s Γ)
  (D : RealData s fs c)

theorem esp_real {e : Nat} (he : e < Γ.ne) : P.virt (Γ.esp e) = false := by
  cases h : P.virt (Γ.esp e)
  · rfl
  · have := (P.vdim _ (P.bnd e he).2 h).2
    have h2 := (P.wf.edge_types e he).2
    rw [this] at h2; exact absurd h2 (by decide)

theorem end_real {e v : Nat} (he : e < Γ.ne) (hr : P.virt (Γ.eso e) = false)
    (hv : TrkPat.IsEnd (Γ := Γ) e v) : P.virt v = false := by
  rcases hv with rfl | rfl
  · exact hr
  · exact P.esp_real he

theorem end_lt {e v : Nat} (he : e < Γ.ne) (hv : TrkPat.IsEnd (Γ := Γ) e v) : v < P.nV := by
  rcases hv with rfl | rfl
  · exact (P.bnd e he).1
  · exact (P.bnd e he).2

/-- **Local uniformity** at the `SO(8)` pattern nodes (real edges). -/
def Uni : Prop :=
  ∀ e < Γ.ne, ∀ e' < Γ.ne, P.virt (Γ.eso e) = false → P.virt (Γ.eso e') = false →
    ∀ v, TrkPat.IsEnd (Γ := Γ) e v → TrkPat.IsEnd (Γ := Γ) e' v →
    fs.getD (D.φ (P.τ v)) .G2 = .D 4 →
    wAt (D.hyp (P.σ e)) (D.φ (P.τ v)) = wAt (D.hyp (P.σ e')) (D.φ (P.τ v))

/-- Every real pattern node at an `SO(8)` skeleton node carries at most one real edge (Boolean
form, decidable). -/
def Single4 : Prop :=
  ∀ v < P.nV, ∀ e < Γ.ne, ∀ e' < Γ.ne,
    (!P.virt v && kindAt s (P.τ v) == .fac (.D 4) && !P.virt (Γ.eso e) && !P.virt (Γ.eso e') &&
      (Γ.eso e == v || Γ.esp e == v) && (Γ.eso e' == v || Γ.esp e' == v)) = true → e = e'

theorem uni_of_single (h : P.Single4) : P.Uni D := by
  intro e he e' he' hr hr' v hv hv' h4
  have hvl := P.end_lt he hv
  have hvr := P.end_real he hr hv
  have hk := D.kind _ (P.nlt v hvl hvr) _ (self_mem_nodeFacs (P.τ v))
  rw [h4] at hk
  have hk' := tk_kindOK_D4 hk
  have := h v hvl e he e' he' (by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨hvr, hk'⟩, hr⟩, hr'⟩, ?_⟩, ?_⟩
    · rcases hv with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rcases hv' with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm)
  subst this; rfl

theorem at_end (_hfs : ∀ f ∈ fs, f.Adm) {e v : Nat} (he : e < Γ.ne)
    (hr : P.virt (Γ.eso e) = false) (hv : TrkPat.IsEnd (Γ := Γ) e v) :
    ¬ TrivAt (gaugeOf fs) (D.hyp (P.σ e)) (D.φ (P.τ v)) ∧
    P.ρ v ∈ roles (fs.getD (D.φ (P.τ v)) .G2) (wAt (D.hyp (P.σ e)) (D.φ (P.τ v))) := by
  have hkb : kindAt s (s.edges.getD (P.σ e) dE).b ≠ .so4 := by
    rw [P.eb e he hr]
    split
    · exact P.kind _ (P.bnd e he).2 (P.esp_real he)
    · exact P.kind _ (P.bnd e he).1 hr
  obtain ⟨g, ⟨ρa, hρa, ma⟩, ⟨ρb, hρb, mb⟩⟩ := cov_edge_roles D (P.elt e he hr) (P.eh e he hr) hkb
  obtain ⟨ρa', hra, hoa⟩ := P.ra e he hr
  obtain ⟨ρb', hrb, hob⟩ := P.rb e he hr
  rw [hρa] at hra; cases hra
  rw [hρb] at hrb; cases hrb
  have ma' := trk_orth_mem ma
  have mb' := trk_orth_mem mb
  rw [hoa] at ma'; rw [hob] at mb'
  rw [P.ea e he hr] at g ma'
  rw [P.eb e he hr] at g mb'
  rcases hv with rfl | rfl
  · cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at g mb'
      exact ⟨g.2.2.2.2.1, mb'⟩
    · simp only [hf, if_true] at g ma'
      exact ⟨g.2.2.2.1, ma'⟩
  · cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at g ma'
      exact ⟨g.2.2.2.1, ma'⟩
    · simp only [hf, if_true] at g mb'
      exact ⟨g.2.2.2.2.1, mb'⟩

theorem same_w (hfs : ∀ f ∈ fs, f.Adm) (hu : P.Uni D) {e e' v : Nat} (he : e < Γ.ne)
    (he' : e' < Γ.ne) (hr : P.virt (Γ.eso e) = false) (hr' : P.virt (Γ.eso e') = false)
    (hv : TrkPat.IsEnd (Γ := Γ) e v) (hv' : TrkPat.IsEnd (Γ := Γ) e' v) :
    wAt (D.hyp (P.σ e)) (D.φ (P.τ v)) = wAt (D.hyp (P.σ e')) (D.φ (P.τ v)) := by
  by_cases h4 : fs.getD (D.φ (P.τ v)) .G2 = .D 4
  · exact hu e he e' he' hr hr' v hv hv' h4
  · have m1 := (P.at_end D hfs he hr hv).2
    have m2 := (P.at_end D hfs he' hr' hv').2
    exact cov_role_uniq h4 m1 m2 (by rw [P.sd v (P.end_lt he hv) (P.end_real he hr hv)]; rfl)

/-- The skeleton pattern. -/
def skPat : SkPat s Γ where
  nV := P.nV
  node := P.τ
  virt := P.virt
  sk := P.σ
  fwd := P.fwd
  wf := P.wf
  bnd := P.bnd
  vdim := P.vdim
  node_lt v hv hr := ⟨P.nlt v hv hr, P.kind v hv hr⟩
  sk_lt e he hr := by
    refine ⟨P.elt e he hr, P.eh e he hr, ?_⟩
    have h1 := P.ea e he hr
    have h2 := P.eb e he hr
    cases hf : P.fwd e
    · simp only [hf, Bool.false_eq_true, if_false] at h1 h2 ⊢; exact ⟨h2, h1⟩
    · simp only [hf, if_true] at h1 h2 ⊢; exact ⟨h1, h2⟩
  sk_inj e he e' he' hr hr' h := P.inj e he e' he' hr hr' h
  leaf_inj e he e' he' hr hr' h := P.leaf_inj e he e' he' hr hr' h

/-- The weight at a real pattern node (read off its representative edge). -/
def wt (v : Nat) : List Nat := wAt (D.hyp (P.σ (P.rep v))) (D.φ (P.τ v))

theorem rep_end {v : Nat} (hv : v < P.nV) (hr : P.virt v = false) :
    TrkPat.IsEnd (Γ := Γ) (P.rep v) v := by
  rcases (P.rep_lt v hv hr).2.2 with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem wt_role (hfs : ∀ f ∈ fs, f.Adm) {v : Nat} (hv : v < P.nV) (hr : P.virt v = false) :
    P.ρ v ∈ roles (fs.getD (D.φ (P.τ v)) .G2) (P.wt D v) :=
  (P.at_end D hfs (P.rep_lt v hv hr).1 (P.rep_lt v hv hr).2.1 (P.rep_end hv hr)).2

theorem leaves (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) :
    P.skPat.Leaves D (P.wt D) := by
  intro e he hv
  obtain ⟨hlr, hok⟩ := P.leaf e he hv
  have hsp := (P.bnd e he).2
  have hspr := P.esp_real he
  have hn := P.nlt _ hsp hspr
  obtain ⟨h, hm, hl, hrole⟩ := tk_leaf hfs hff D hD hn hlr hok
  refine ⟨h, hm, hl, ?_⟩
  have h4 := tk_leafRole_ne4 hlr (D.kind _ hn _ (self_mem_nodeFacs _))
  have hsd := P.sd _ hsp hspr
  exact cov_role_uniq h4 hrole (P.wt_role D hfs hsp hspr) (by rw [hsd]; rfl)

theorem hw (hfs : ∀ f ∈ fs, f.Adm) (hu : P.Uni D) : ∀ e < Γ.ne, P.skPat.virt (Γ.eso e) = false →
    wAt (D.hyp (P.skPat.sk e)) (D.φ (P.skPat.node (Γ.eso e))) = P.wt D (Γ.eso e) ∧
    wAt (D.hyp (P.skPat.sk e)) (D.φ (P.skPat.node (Γ.esp e))) = P.wt D (Γ.esp e) := by
  intro e he hr
  have hr' : P.virt (Γ.eso e) = false := hr
  have r1 := P.rep_lt _ (P.bnd e he).1 hr'
  have r2 := P.rep_lt _ (P.bnd e he).2 (P.esp_real he)
  exact ⟨P.same_w D hfs hu he r1.1 hr' r1.2.1 (Or.inl rfl) (P.rep_end (P.bnd e he).1 hr'),
    P.same_w D hfs hu he r2.1 hr' r2.2.1 (Or.inr rfl) (P.rep_end (P.bnd e he).2 (P.esp_real he))⟩

theorem hrole (hfs : ∀ f ∈ fs, f.Adm) : ∀ v < P.skPat.nV, P.skPat.virt v = false →
    RoleModel (fs.getD (D.φ (P.skPat.node v)) .G2) (P.wt D v) (Γ.so v) (Γ.dim v) := by
  intro v hv hr
  exact cov_role_model (cov_adm hfs (D.φ_lt (P.nlt v hv hr))) (P.wt_role D hfs hv hr) (P.sd v hv hr)

/-- **The content-level placement.** -/
noncomputable def cpat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq)
    (hu : P.Uni D) : CPat Γ fs c :=
  P.skPat.toCPat D hff (P.wt D) (P.leaves D hfs hff hD) (P.hw D hfs hu) (P.hrole D hfs)

/-- **Ordinary witness.** -/
theorem witness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : P.Uni D)
    (W : Witness GI Γ) : HasHiggsWitness fs c :=
  (P.cpat D hfs hff hD hu).ofWitness W

end LPat

/-! ## Special nodes -/

/-- The content model of a role (for the roles used at special nodes). -/
def roleM : Role → Option IrrepModel
  | .so7S => some spin7M
  | .soV 7 => some (vecM 7)
  | .soV 5 => some (vecM 5)
  | .uspF 2 => some (spinM 5 4 gam5 1 Jm true)
  | .g2F => some g2M
  | _ => none

theorem tk_irrep_role {f : Factor} {w : List Nat} {ρ : Role} {M : IrrepModel}
    (h : ρ ∈ roles f w) (hM : roleM ρ = some M) : irrepOf f w = some M := by
  cases f with
  | A n =>
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp at h <;> subst h <;>
      simp [roleM] at hM
  | B n =>
    simp only [roles, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp at h <;> subst h
    · rename_i hw; subst hw
      have hn : n = 3 ∨ n = 2 := by
        unfold roleM at hM; split at hM <;> simp_all <;> omega
      rcases hn with rfl | rfl
      · simp [roleM] at hM; subst hM; rfl
      · simp [roleM] at hM; subst hM; rfl
    · rename_i hw; obtain ⟨rfl, rfl⟩ := hw; simp [roleM] at hM; subst hM; rfl
    · rename_i hw; obtain ⟨rfl, rfl⟩ := hw; simp [roleM] at hM; subst hM; rfl
    · simp [roleM] at hM
  | C n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h <;> subst h
    · rename_i hw; subst hw
      have hn : n = 2 := by unfold roleM at hM; split at hM <;> simp_all
      subst hn; simp [roleM] at hM; subst hM; rfl
    · rename_i hw; obtain ⟨rfl, rfl⟩ := hw; simp [roleM] at hM; subst hM; rfl
  | D n =>
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp at h <;> subst h <;>
      (unfold roleM at hM; split at hM <;> simp_all <;> omega)
  | G2 =>
    simp only [roles] at h; split at h <;> simp at h; subst h
    rename_i hw; subst hw; simp [roleM] at hM; subst hM; rfl
  | _ => simp [roles] at h

namespace LPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : LPat s Γ)
  (D : RealData s fs c)

/-- Conditions on a special node of an `ExWitness` placed by `P` (decidable). -/
def SnOK (std : Nat → Bool) (sn : SNode) : Prop :=
  sn.cs ≠ [] ∧ sn.cs.Nodup ∧ (∀ v ∈ sn.cs, v < P.nV) ∧
  (∀ v < P.nV, v ∈ sn.cs ↔ (P.virt v = false ∧ std v = false ∧ P.τ v = P.τ (sn.c 0))) ∧
  (∀ f ∈ kindFacs (kindAt s (P.τ (sn.c 0))), ng f ≤ sn.ng) ∧
  ∀ i < sn.cs.length, match roleM (P.ρ (sn.c i)) with
    | some M => ∀ A < sn.ng, ∀ r < Γ.dim (sn.c i), ∀ t < Γ.dim (sn.c i), sn.gen i A r t = M.gen A r t
    | none => False

theorem c0_mem (sn : SNode) (h : sn.cs ≠ []) : sn.c 0 ∈ sn.cs := by
  show sn.cs.getD 0 0 ∈ sn.cs
  cases hc : sn.cs with
  | nil => exact absurd hc h
  | cons x l => simp

/-- **`ExWitness` adapter.** -/
theorem exWitness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : P.Uni D)
    {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hsn : ∀ sn ∈ sns, P.SnOK std sn)
    (hcov : ∀ v < P.nV, P.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs) :
    HasHiggsWitness fs c := by
  refine (P.cpat D hfs hff hD hu).toQModel.ofExWitness W ?_
  have hslot : ∀ v, (P.cpat D hfs hff hD hu).toQModel.slot v =
      if P.virt v then fs.length else D.φ (P.τ v) := fun _ => rfl
  have hnV : (P.cpat D hfs hff hD hu).toQModel.nV = P.nV := rfl
  have hw : ∀ v, (P.cpat D hfs hff hD hu).toQModel.w v = P.wt D v := fun _ => rfl
  intro a ha
  by_cases hex : ∃ sn ∈ sns, D.φ (P.τ (sn.c 0)) = a
  · obtain ⟨sn, hm, hsa⟩ := hex
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem sn hne
    have hc0r := ((hiff _ (hlt _ hc0)).mp hc0)
    right
    refine ⟨sn, hm, ?_, hnd, ?_, ?_⟩
    · rw [← hsa]
      exact hng _ (mem_kindFacs (D.kind _ (P.nlt _ (hlt _ hc0) hc0r.1) _ (self_mem_nodeFacs _)))
    · intro v
      rw [hnV, hslot]
      constructor
      · intro hv
        obtain ⟨hr, hs, hτ⟩ := (hiff v (hlt v hv)).mp hv
        refine ⟨hlt v hv, ?_, hs⟩
        rw [hr]; simp only [Bool.false_eq_true, if_false]; rw [hτ, hsa]
      · rintro ⟨hv, hsl, hs⟩
        cases hr : P.virt v
        · rw [hr] at hsl; simp only [Bool.false_eq_true, if_false] at hsl
          refine (hiff v hv).mpr ⟨hr, hs, ?_⟩
          exact D.φ_inj (P.nlt v hv hr) (P.nlt _ (hlt _ hc0) hc0r.1) (by rw [hsl, hsa])
        · rw [hr] at hsl; simp at hsl; omega
    · intro i hi A hA
      have hci : sn.c i ∈ sn.cs := by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
      have hcl := hlt _ hci
      have hcr := ((hiff _ hcl).mp hci).1
      have hg := hgen i hi
      have hrole := P.wt_role D hfs hcl hcr
      revert hg
      cases hM : roleM (P.ρ (sn.c i)) with
      | none => intro hg; exact hg.elim
      | some M =>
        intro hg
        have hirr := tk_irrep_role hrole hM
        have hN : nodeM fs ((P.cpat D hfs hff hD hu).toQModel.slot (sn.c i))
            ((P.cpat D hfs hff hD hu).toQModel.w (sn.c i)) = M := by
          rw [hslot, hw, hcr]; simp only [Bool.false_eq_true, if_false]
          unfold nodeM; rw [if_pos (D.φ_lt (P.nlt _ hcl hcr)), hirr]; rfl
        rw [hN]
        have hng' : ng (fs.getD a .G2) ≤ sn.ng := by
          rw [← hsa]
          exact hng _ (mem_kindFacs (D.kind _ (P.nlt _ (hlt _ hc0) hc0r.1) _ (self_mem_nodeFacs _)))
        intro r hr t ht
        exact hg A (by omega) r hr t ht
  · left
    intro v hv hsl
    rw [hnV] at hv
    rw [hslot] at hsl
    cases hr : P.virt v
    · rw [hr] at hsl; simp only [Bool.false_eq_true, if_false] at hsl
      cases hs : std v
      · obtain ⟨sn, hm, hvm⟩ := hcov v hv hr hs
        obtain ⟨_, _, _, hiff, _, _⟩ := hsn sn hm
        have hτ := ((hiff v hv).mp hvm).2.2
        exact absurd ⟨sn, hm, by rw [← hτ, hsl]⟩ hex
      · rfl
    · rw [hr] at hsl; simp at hsl; omega

end LPat

/-! ## Transport along skeleton embeddings -/

/-- **An embedding of skeleta**: nodes to nodes (same node data, injective), edges to edges
(endpoints mapped, same irreps and half flag, injective). -/
structure SkMap (s t : Skeleton) where
  ι : Nat → Nat
  κ : Nat → Nat
  nlt : ∀ i < s.nodes.length, ι i < t.nodes.length
  node : ∀ i < s.nodes.length, t.nodes.getD (ι i) dfltNode = s.nodes.getD i dfltNode
  ιinj : ∀ i < s.nodes.length, ∀ j < s.nodes.length, ι i = ι j → i = j
  elt : ∀ k < s.edges.length, κ k < t.edges.length
  edge : ∀ k < s.edges.length, t.edges.getD (κ k) dE =
    { s.edges.getD k dE with a := ι (s.edges.getD k dE).a, b := ι (s.edges.getD k dE).b }
  κinj : ∀ k < s.edges.length, ∀ k' < s.edges.length, κ k = κ k' → k = k'

namespace SkMap
variable {s t : Skeleton} (M : SkMap s t)

theorem kind {i : Nat} (hi : i < s.nodes.length) : kindAt t (M.ι i) = kindAt s i := by
  show (t.nodes.getD (M.ι i) dfltNode).k = (s.nodes.getD i dfltNode).k
  rw [M.node i hi]

end SkMap

namespace LPat
variable {s t : Skeleton} {Γ : OSQ} (P : LPat s Γ) (M : SkMap s t)

theorem ea_lt {e : Nat} (he : e < Γ.ne) (hr : P.virt (Γ.eso e) = false) :
    (s.edges.getD (P.σ e) dE).a < s.nodes.length := by
  rw [P.ea e he hr]
  split
  · exact P.nlt _ (P.bnd e he).1 hr
  · exact P.nlt _ (P.bnd e he).2 (P.esp_real he)

theorem eb_lt {e : Nat} (he : e < Γ.ne) (hr : P.virt (Γ.eso e) = false) :
    (s.edges.getD (P.σ e) dE).b < s.nodes.length := by
  rw [P.eb e he hr]
  split
  · exact P.nlt _ (P.bnd e he).2 (P.esp_real he)
  · exact P.nlt _ (P.bnd e he).1 hr

/-- **Transport of a pattern along a skeleton embedding.** -/
def map : LPat t Γ where
  nV := P.nV
  τ v := M.ι (P.τ v)
  virt := P.virt
  σ e := M.κ (P.σ e)
  fwd := P.fwd
  ρ := P.ρ
  rep := P.rep
  wf := P.wf
  bnd := P.bnd
  vdim := P.vdim
  nlt v hv hr := M.nlt _ (P.nlt v hv hr)
  kind v hv hr := by rw [M.kind (P.nlt v hv hr)]; exact P.kind v hv hr
  sd := P.sd
  elt e he hr := M.elt _ (P.elt e he hr)
  eh e he hr := by rw [M.edge _ (P.elt e he hr)]; exact P.eh e he hr
  ea e he hr := by rw [M.edge _ (P.elt e he hr)]; show M.ι _ = _; rw [P.ea e he hr]
  eb e he hr := by rw [M.edge _ (P.elt e he hr)]; show M.ι _ = _; rw [P.eb e he hr]
  ra e he hr := by
    rw [M.edge _ (P.elt e he hr)]
    show ∃ ρ', roleOf (kindAt t (M.ι (s.edges.getD (P.σ e) dE).a)) (s.edges.getD (P.σ e) dE).ra = _ ∧ _
    rw [M.kind (P.ea_lt he hr)]; exact P.ra e he hr
  rb e he hr := by
    rw [M.edge _ (P.elt e he hr)]
    show ∃ ρ', roleOf (kindAt t (M.ι (s.edges.getD (P.σ e) dE).b)) (s.edges.getD (P.σ e) dE).rb = _ ∧ _
    rw [M.kind (P.eb_lt he hr)]; exact P.rb e he hr
  inj e he e' he' hr hr' h := P.inj e he e' he' hr hr' (M.κinj _ (P.elt e he hr) _ (P.elt e' he' hr') h)
  leaf e he hv := by
    have hn := P.nlt _ (P.bnd e he).2 (P.esp_real he)
    show leafRole (kindAt t (M.ι _)) = _ ∧ tk_leafOK (kindAt t (M.ι _))
      (t.nodes.getD (M.ι _) dfltNode).residual = true
    rw [M.kind hn, M.node _ hn]; exact P.leaf e he hv
  leaf_inj e he e' he' hv hv' h :=
    P.leaf_inj e he e' he' hv hv' (M.ιinj _ (P.nlt _ (P.bnd e he).2 (P.esp_real he)) _
      (P.nlt _ (P.bnd e' he').2 (P.esp_real he')) h)
  rep_lt := P.rep_lt

theorem map_single4 (h : P.Single4) : (P.map M).Single4 := by
  intro v hv e he e' he' hc
  apply h v hv e he e' he'
  have hvr : P.virt v = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.1.1.1.1
  have hk : kindAt t (M.ι (P.τ v)) = kindAt s (P.τ v) := M.kind (P.nlt v hv hvr)
  have hc' : (!(P.map M).virt v && kindAt t (M.ι (P.τ v)) == .fac (.D 4) &&
      !P.virt (Γ.eso e) && !P.virt (Γ.eso e') &&
      (Γ.eso e == v || Γ.esp e == v) && (Γ.eso e' == v || Γ.esp e' == v)) = true := hc
  rw [hk] at hc'
  exact hc'

theorem map_snOK {std : Nat → Bool} {sn : SNode} (h : P.SnOK std sn) : (P.map M).SnOK std sn := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := h
  have hc0 := c0_mem sn hne
  have hc0r := (hiff _ (hlt _ hc0)).mp hc0
  refine ⟨hne, hnd, hlt, fun v hv => ?_, ?_, hgen⟩
  · rw [hiff v hv]
    show _ ↔ (P.virt v = false ∧ std v = false ∧ M.ι (P.τ v) = M.ι (P.τ (sn.c 0)))
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, M.ιinj _ (P.nlt v hv h1) _ (P.nlt _ (hlt _ hc0) hc0r.1) h3⟩
  · show ∀ f ∈ kindFacs (kindAt t (M.ι (P.τ (sn.c 0)))), ng f ≤ sn.ng
    rw [M.kind (P.nlt _ (hlt _ hc0) hc0r.1)]; exact hng

end LPat

/-! ## The `USp(6)` end with the adjacent trunk `SO(8)` -/

/-- The end `eb` together with the adjacent trunk `SO(8)` (node `0`, edge `0`). -/
def tkX (eb : Skeleton) : Skeleton :=
  ⟨⟨.fac (.D 4), 6, 0⟩ :: eb.nodes, ⟨0, 1, .V, .F, true⟩ :: eb.edges.map (shiftE 1)⟩

/-- Node map of `tkX eb` into the trunk. -/
def tkι (n L : Nat) : Nat → Nat
  | 0 => cpos n L
  | i + 1 => n + L + i

/-- Edge map of `tkX eb` into the trunk. -/
def tkκ (m L : Nat) : Nat → Nat
  | 0 => m + L
  | k + 1 => m + (L + 1) + k

theorem tk_cpos_lt {n L : Nat} (hn : 0 < n) : cpos n L < n + L := by
  unfold cpos; split <;> omega

/-- `tkX eb` inside `trunk ea eb L` (`L` even, `ea` with an `SO(8)` node `0`). -/
def tkXMap (ea eb : Skeleton) (L : Nat) (hL : L % 2 = 0) (hn : 0 < ea.nodes.length)
    (h0 : ea.nodes.getD 0 dfltNode = ⟨.fac (.D 4), 6, 0⟩) : SkMap (tkX eb) (trunk ea eb L) where
  ι := tkι ea.nodes.length L
  κ := tkκ ea.edges.length L
  nlt i hi := by
    simp only [tkX, List.length_cons] at hi
    rw [trk_nodes_len]
    cases i with
    | zero => have := tk_cpos_lt (L := L) hn; simp only [tkι]; omega
    | succ i => simp only [tkι]; omega
  node i hi := by
    cases i with
    | zero =>
      show _ = (⟨.fac (.D 4), 6, 0⟩ : Node)
      simp only [tkι]
      unfold cpos
      by_cases hL0 : L = 0
      · subst hL0; simp only [if_true]; rw [← h0]; exact node_left ea eb 0 hn
      · rw [if_neg hL0]
        have := node_mid ea eb L (j := L - 1) (by omega)
        rw [show ea.nodes.length + (L - 1) = ea.nodes.length + L - 1 by omega] at this
        rw [dfltNode, this, if_neg (by omega)]
    | succ i =>
      show _ = (eb.nodes).getD i dfltNode
      simp only [tkι]
      exact node_right ea eb L i
  ιinj i hi j hj h := by
    have := tk_cpos_lt (L := L) hn
    cases i <;> cases j <;> simp only [tkι] at h <;> omega
  elt k hk := by
    simp only [tkX, List.length_cons, List.length_map] at hk
    rw [trk_edges_len]
    cases k <;> simp only [tkκ] <;> omega
  edge k hk := by
    simp only [tkX, List.length_cons, List.length_map] at hk
    cases k with
    | zero =>
      simp only [tkκ]
      rw [trk_edge_chain ea eb L (Nat.le_refl L)]
      unfold chainE; rw [if_pos hL]
      show (⟨cpos ea.nodes.length L, cpos ea.nodes.length (L + 1), .V, .F, true⟩ : Edge) =
        ⟨cpos ea.nodes.length L, ea.nodes.length + L + 0, .V, .F, true⟩
      rw [trk_cpos_succ]; rfl
    | succ j =>
      simp only [tkκ]
      rw [trk_edge_right ea eb L (by omega)]
      have e1 : (tkX eb).edges.getD (j + 1) dE = shiftE 1 (eb.edges.getD j dE) := by
        simp [tkX, List.getD_eq_getElem?_getD, show j < eb.edges.length by omega]
      rw [e1]
      simp only [shiftE, tkι]
      rw [Nat.add_comm (eb.edges.getD j dE).a, Nat.add_comm (eb.edges.getD j dE).b]
  κinj k hk k' hk' h := by
    cases k <;> cases k' <;> simp only [tkκ] at h <;> omega

/-- **An end witness**: an `ExWitness` placed (with leaves) on `tkX eb`; its `SO(8)` nodes carry at
most one pattern edge each, so it covers uniform and mixed members alike. -/
structure TkEnd (eb : Skeleton) where
  Γ : OSQ
  P : LPat (tkX eb) Γ
  std : Nat → Bool
  sns : List SNode
  W : ExWitness Γ std sns
  single : P.Single4
  hsn : ∀ sn ∈ sns, P.SnOK std sn
  hcov : ∀ v < P.nV, P.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs

/-- **Every trunk `trunk ea eb L` (`L` even, `SO(8)` node `0` of `ea`) with an end `eb` carrying a
`TkEnd` has a Higgs witness.** -/
theorem TkEnd.witness {eb : Skeleton} (T : TkEnd eb) {ea : Skeleton} {L : Nat} (hL : L % 2 = 0)
    (hn : 0 < ea.nodes.length) (h0 : ea.nodes.getD 0 dfltNode = ⟨.fac (.D 4), 6, 0⟩)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let M := tkXMap ea eb L hL hn h0
  exact (T.P.map M).exWitness D hfs hff hD ((T.P.map M).uni_of_single D (T.P.map_single4 M T.single))
    T.W (fun sn h => T.P.map_snOK M (T.hsn sn h)) T.hcov

end N2.HU
