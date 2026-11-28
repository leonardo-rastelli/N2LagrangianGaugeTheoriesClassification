import N2Classification.Higgsless.Cover.Basic

/-!
# Placing a pattern with padding on a skeleton (`ade_`)

`AdeSub s P` places an orthosymplectic pattern quiver `P` (with a witness at *small* ranks) on a
skeleton `s`: pattern nodes go to non-`so4` skeleton nodes (or are virtual `SO(1)` leaves),
non-leaf pattern edges go injectively to half skeleton edges, and every real pattern node `v`
carries a [BT] role `ρ v` played at both ends of all its skeleton edges, with
`P.dim v ≤ roleDim (ρ v)`.

`AdeSub.witness`: under `D4Uniform` (and flavor-freeness) a witness of `P` gives a Higgs witness
of every realisation of `s`. Proof: `P` embeds (identity maps) into `P.big`, the same quiver with
the actual role dimensions (`Witness.ofEmb`, padding), and `P.big` is placed by `SkPat`.

Roles: `ade_SD` is `cov_roleSD` plus `suF 2 ↦ USp(2)` (the [BT] role of the `SU(2)`
fundamental, which is how `roleOf` reads an `SU(2)` node of a skeleton).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Orthosymplectic roles with `SU(2) = USp(2)`. -/
def ade_SD : Role → Option (Bool × Nat)
  | .suF 2 => some (false, 2)
  | ρ => cov_roleSD ρ

/-- The dimension of a role (`0` if not orthosymplectic). -/
def roleDim (ρ : Role) : Nat := match ade_SD ρ with | some p => p.2 | none => 0
/-- The type of a role. -/
def roleSO (ρ : Role) : Bool := match ade_SD ρ with | some p => p.1 | none => true

theorem ade_SD_eq {ρ : Role} (h : (ade_SD ρ).isSome) : ade_SD ρ = some (roleSO ρ, roleDim ρ) := by
  unfold roleSO roleDim; revert h; cases ade_SD ρ <;> simp

theorem ade_role_model {f : Factor} (hf : f.Adm) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    {so : Bool} {d : Nat} (hsd : ade_SD ρ = some (so, d)) : RoleModel f w so d := by
  by_cases h2 : ρ = .suF 2
  · subst h2
    simp only [ade_SD, Option.some.injEq, Prod.mk.injEq] at hsd
    obtain ⟨rfl, rfl⟩ := hsd
    cases f <;> simp [roles] at hρ
    rename_i n
    rcases hρ with ⟨h3, h1⟩
    have : n = 1 := by omega
    subst this
    have : w = [1] := by rcases h3 with h | h <;> rw [h] <;> decide
    subst this; exact rm_A1_fund
  · have : ade_SD ρ = cov_roleSD ρ := by unfold ade_SD; split <;> simp_all
    rw [this] at hsd
    exact cov_role_model hf hρ hsd

theorem ade_role_uniq {f : Factor} (h4 : f ≠ .D 4) {w w' : List Nat} {ρ : Role}
    (h1 : ρ ∈ roles f w) (h2 : ρ ∈ roles f w') (hsd : (ade_SD ρ).isSome) : w = w' := by
  by_cases h : ρ = .suF 2
  · subst h
    cases f <;> simp [roles] at h1 h2
    rename_i n
    obtain ⟨h1, _⟩ := h1; obtain ⟨h2, _⟩ := h2
    have : n = 1 := by omega
    subst this
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> rw [h, h'] <;> decide
  · have : ade_SD ρ = cov_roleSD ρ := by unfold ade_SD; split <;> simp_all
    rw [this] at hsd
    exact cov_role_uniq h4 h1 h2 hsd

theorem ade_same_w {fs : List Factor} {c : List SHyper} (hU : D4Uniform fs c) {a : Nat}
    (ha : a < fs.length) {h h' : SHyper} (hm : h ∈ c) (hm' : h' ∈ c)
    (ht : ¬ TrivAt (gaugeOf fs) h a) (ht' : ¬ TrivAt (gaugeOf fs) h' a) {ρ : Role}
    (h1 : ρ ∈ roles (fs.getD a .G2) (wAt h a)) (h2 : ρ ∈ roles (fs.getD a .G2) (wAt h' a))
    (hsd : (ade_SD ρ).isSome) : wAt h a = wAt h' a := by
  by_cases h4 : fs.getD a .G2 = .D 4
  · exact hU a ha h4 h hm h' hm' ht ht'
  · exact ade_role_uniq h4 h1 h2 hsd

/-! ## Placement -/

/-- The roles at the two pattern ends of a skeleton edge, in the orientation `fwd`. -/
def EdgeOK (s : Skeleton) (E : Edge) (fwd : Bool) (i j : Nat) (ρi ρj : Role) : Prop :=
  if fwd then E.a = i ∧ E.b = j ∧ roleOf (kindAt s E.a) E.ra = some ρi ∧
      roleOf (kindAt s E.b) E.rb = some ρj
  else E.b = i ∧ E.a = j ∧ roleOf (kindAt s E.b) E.rb = some ρi ∧
      roleOf (kindAt s E.a) E.ra = some ρj

/-- **A pattern `P` placed (with padding) on a skeleton `s`.** -/
structure AdeSub (s : Skeleton) (P : OSQ) where
  nV : Nat
  node : Nat → Nat
  virt : Nat → Bool
  sk : Nat → Nat
  fwd : Nat → Bool
  ρ : Nat → Role
  /-- a non-leaf pattern edge at every real node -/
  inc : Nat → Nat
  wf : P.WF
  bnd : ∀ e < P.ne, P.eso e < nV ∧ P.esp e < nV
  vdim : ∀ v < nV, virt v = true → P.dim v = 1 ∧ P.so v = true
  node_lt : ∀ v < nV, virt v = false → node v < s.nodes.length ∧ kindAt s (node v) ≠ .so4
  sd : ∀ v < nV, virt v = false → (ade_SD (ρ v)).isSome ∧ roleSO (ρ v) = P.so v ∧
    P.dim v ≤ roleDim (ρ v)
  sk_lt : ∀ e < P.ne, virt (P.eso e) = false → sk e < s.edges.length ∧
    (s.edges.getD (sk e) dE).half = true ∧
    EdgeOK s (s.edges.getD (sk e) dE) (fwd e) (node (P.eso e)) (node (P.esp e))
      (ρ (P.eso e)) (ρ (P.esp e))
  sk_inj : ∀ e < P.ne, ∀ e' < P.ne, virt (P.eso e) = false → virt (P.eso e') = false →
    sk e = sk e' → e = e'
  leaf_inj : ∀ e < P.ne, ∀ e' < P.ne, virt (P.eso e) = true → virt (P.eso e') = true →
    node (P.esp e) = node (P.esp e') → e = e'
  inc_ok : ∀ v < nV, virt v = false → inc v < P.ne ∧ virt (P.eso (inc v)) = false ∧
    (P.eso (inc v) = v ∨ P.esp (inc v) = v)

namespace AdeSub
variable {s : Skeleton} {P : OSQ} (A : AdeSub s P)

/-- The same quiver with the actual role dimensions. -/
def big : OSQ where
  so := P.so
  dim := fun v => if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v
  edges := P.edges

theorem big_ne : A.big.ne = P.ne := rfl
theorem big_eso (e : Nat) : A.big.eso e = P.eso e := rfl
theorem big_esp (e : Nat) : A.big.esp e = P.esp e := rfl

theorem roleDim_even {ρ : Role} (h : (ade_SD ρ).isSome) (hso : roleSO ρ = false) :
    roleDim ρ % 2 = 0 := by
  unfold roleSO at hso; unfold roleDim
  cases hρ : ade_SD ρ with
  | none => rw [hρ] at h; exact absurd h (by decide)
  | some p =>
    rw [hρ] at hso; simp only at hso ⊢
    obtain ⟨b, d⟩ := p
    simp only at hso; subst hso
    cases ρ with
    | suF N =>
      unfold ade_SD at hρ; split at hρ
      · simp at hρ; omega
      · simp [cov_roleSD] at hρ
    | uspF m => simp [ade_SD, cov_roleSD] at hρ; omega
    | _ => simp [ade_SD, cov_roleSD] at hρ

theorem big_wf : A.big.WF where
  edge_types := A.wf.edge_types
  usp_even v hv := by
    show (if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v) % 2 = 0
    split
    · rename_i h
      obtain ⟨hs, hso, _⟩ := A.sd v h.1 h.2
      exact roleDim_even hs (hso.trans hv)
    · exact A.wf.usp_even v hv

/-- `P` embeds into `big` by the identity. -/
def emb : Emb P A.big where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    show P.dim v ≤ if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v
    split
    · rename_i h; exact (A.sd v h.1 h.2).2.2
    · exact Nat.le_refl _

/-- The placement of `big` on the skeleton. -/
def pat : SkPat s A.big where
  nV := A.nV
  node := A.node
  virt := A.virt
  sk := A.sk
  fwd := A.fwd
  wf := A.big_wf
  bnd := A.bnd
  vdim v hv h := by
    refine ⟨?_, (A.vdim v hv h).2⟩
    show (if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v) = 1
    rw [if_neg (by rw [h]; simp)]; exact (A.vdim v hv h).1
  node_lt := A.node_lt
  sk_lt e he hv := by
    obtain ⟨h1, h2, h3⟩ := A.sk_lt e he hv
    refine ⟨h1, h2, ?_⟩
    unfold EdgeOK at h3
    show if A.fwd e then _ else _
    split <;> simp_all [big_eso, big_esp]
  sk_inj := A.sk_inj
  leaf_inj := A.leaf_inj

theorem esp_real {e : Nat} (he : e < P.ne) : A.virt (P.esp e) = false := by
  cases h : A.virt (P.esp e)
  · rfl
  · have := (A.vdim _ (A.bnd e he).2 h).2
    have h2 := (A.wf.edge_types e he).2
    rw [this] at h2; exact absurd h2 (by decide)

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- Facts at a real end `v` of a non-leaf pattern edge `e`. -/
theorem endFacts {e : Nat} (he : e < P.ne) (hv : A.virt (P.eso e) = false) {v : Nat}
    (hve : v = P.eso e ∨ v = P.esp e) :
    D.hyp (A.sk e) ∈ c ∧ D.φ (A.node v) < fs.length ∧
    ¬ TrivAt (gaugeOf fs) (D.hyp (A.sk e)) (D.φ (A.node v)) ∧
    A.ρ v ∈ roles (fs.getD (D.φ (A.node v)) .G2) (wAt (D.hyp (A.sk e)) (D.φ (A.node v))) := by
  obtain ⟨hk, hh, hok⟩ := A.sk_lt e he hv
  have hmem := D.mem_c_of_flat (D.hyp_mem_flat hk hh)
  have hb1 := A.node_lt _ (A.bnd e he).1 hv
  have hb2 := A.node_lt _ (A.bnd e he).2 (A.esp_real he)
  unfold EdgeOK at hok
  split at hok
  · obtain ⟨ea, eb, ra, rb⟩ := hok
    have hkb : kindAt s (s.edges.getD (A.sk e) dE).b ≠ .so4 := by rw [eb]; exact hb2.2
    obtain ⟨g, ⟨ρ1, h1, m1⟩, ⟨ρ2, h2, m2⟩⟩ := cov_edge_roles D hk hh hkb
    rw [ra] at h1; rw [rb] at h2; cases h1; cases h2
    rw [ea, eb] at g; rw [ea] at m1; rw [eb] at m2
    rcases hve with rfl | rfl
    · exact ⟨hmem, D.φ_lt hb1.1, g.2.2.2.1, m1⟩
    · exact ⟨hmem, D.φ_lt hb2.1, g.2.2.2.2.1, m2⟩
  · obtain ⟨eb, ea, rb, ra⟩ := hok
    have hkb : kindAt s (s.edges.getD (A.sk e) dE).b ≠ .so4 := by rw [eb]; exact hb1.2
    obtain ⟨g, ⟨ρ1, h1, m1⟩, ⟨ρ2, h2, m2⟩⟩ := cov_edge_roles D hk hh hkb
    rw [ra] at h1; rw [rb] at h2; cases h1; cases h2
    rw [ea, eb] at g; rw [ea] at m1; rw [eb] at m2
    rcases hve with rfl | rfl
    · exact ⟨hmem, D.φ_lt hb1.1, g.2.2.2.2.1, m2⟩
    · exact ⟨hmem, D.φ_lt hb2.1, g.2.2.2.1, m1⟩

/-- The weight of a real pattern node. -/
def wt (v : Nat) : List Nat := wAt (D.hyp (A.sk (A.inc v))) (D.φ (A.node v))

theorem wt_eq (hU : D4Uniform fs c) {e : Nat} (he : e < P.ne) (hv : A.virt (P.eso e) = false)
    {v : Nat} (hve : v = P.eso e ∨ v = P.esp e) :
    wAt (D.hyp (A.sk e)) (D.φ (A.node v)) = A.wt D v := by
  have hvn : v < A.nV := by
    rcases hve with rfl | rfl
    · exact (A.bnd e he).1
    · exact (A.bnd e he).2
  have hvr : A.virt v = false := by
    rcases hve with rfl | rfl
    · exact hv
    · exact A.esp_real he
  obtain ⟨hi, hiv, hio⟩ := A.inc_ok v hvn hvr
  obtain ⟨m1, l1, t1, r1⟩ := A.endFacts D he hv hve
  obtain ⟨m2, _, t2, r2⟩ := A.endFacts D hi hiv (v := v) (by rcases hio with h | h <;> simp [h])
  exact ade_same_w hU l1 m1 m2 t1 t2 r1 r2 (A.sd v hvn hvr).1

/-- **A placed pattern with a witness gives a Higgs witness** (leaf hypers supplied by `hleaf`). -/
theorem witness (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hleaf : A.pat.Leaves D (A.wt D)) (W : Witness GI P) : HasHiggsWitness fs c := by
  refine A.pat.ofWitness D hff (A.wt D) hleaf ?_ ?_ (Witness.ofEmb A.wf A.big_wf A.emb W)
  · intro e he hv
    exact ⟨A.wt_eq D hU he hv (Or.inl rfl), A.wt_eq D hU he hv (Or.inr rfl)⟩
  · intro v hv hvr
    show RoleModel _ (A.wt D v) (P.so v)
      (if v < A.nV ∧ A.virt v = false then roleDim (A.ρ v) else P.dim v)
    rw [if_pos ⟨hv, hvr⟩]
    obtain ⟨hi, hiv, hio⟩ := A.inc_ok v hv hvr
    obtain ⟨_, l, _, r⟩ := A.endFacts D hi hiv (v := v) (by rcases hio with h | h <;> simp [h])
    obtain ⟨hs, hso, _⟩ := A.sd v hv hvr
    rw [← hso]
    exact ade_role_model (cov_adm hfs l) r (ade_SD_eq hs)

/-- Leaf-free patterns. -/
theorem witness_noleaf (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hnl : ∀ v < A.nV, A.virt v = false) (W : Witness GI P) : HasHiggsWitness fs c :=
  A.witness D hfs hff hU (fun e he hv => by
    have := hnl _ (A.bnd e he).1
    exact absurd (this.symm.trans hv) (by decide)) W

end AdeSub

end N2.HU
