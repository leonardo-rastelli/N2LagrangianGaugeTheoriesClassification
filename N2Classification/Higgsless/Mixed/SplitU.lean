import N2Classification.Higgsless.Mixed.SplitGen
import N2Classification.Higgsless.Cover.ADEDtilde

/-!
# Transport splitting at `SO(8)` and `SO(7)` nodes of a tree pattern (`mxu_`)

The transport principle of `Mixed/Core.lean` for any factor: at a split node every edge `e` has a
private copy carrying the irrep that the realisation uses on `e` (any `8` of `SO(8)`; the `7` or
the `8_s` of `SO(7)`), and its pairing with the factor's generators equals the **vector** pairing
of a reference block `Q₀ e` (`htr`).  Then the factor's F-term is the vector F-term of `Q₀`.

* `mxuQ Γ N sel cd`: the edges whose `SO` end `v` has `sel v` move to a private copy `N + e` of
  dimension `cd e` (`7` or `8` at an `SO(7)`).
* `mxu_witness` (content level): `mx_witness` with arbitrary reference generators `R a`
  (dimension `Rd a`) per factor and the copies' own generators (`QModel.Pi`).
* `TreeCtx.mxuPat`, `TreeCtx.mxu_split`: the split placement of `patQ P t dref` on a skeleton
  with a tree context `C`; the selected vertices (`SO(8)`, `SO(7)`) may use different irreps on
  different edges; every other vertex plays one role (`ρ0`).  With a reference witness `Q₀` (flat
  on `patQ P t dref`, every selected node a vector node), transports at the selected vertices and
  a single-edge invariant, every realisation has a Higgs witness.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The split quiver with copy dimensions -/

/-- Edges whose `SO` end `v` has `sel v` move to private copies `N + e` of dimension `cd e`. -/
def mxuQ (Γ : OSQ) (N : Nat) (sel : Nat → Bool) (cd : Nat → Nat) : OSQ where
  so v := if v < N then Γ.so v else true
  dim v := if v < N then Γ.dim v else cd (v - N)
  edges := (List.range Γ.ne).map (fun e => (if sel (Γ.eso e) then N + e else Γ.eso e, Γ.esp e))

section
variable (Γ : OSQ) (N : Nat) (sel : Nat → Bool) (cd : Nat → Nat)

theorem mxuQ_ne : (mxuQ Γ N sel cd).ne = Γ.ne := by simp [mxuQ, OSQ.ne]

theorem mxuQ_edge {e : Nat} (he : e < Γ.ne) :
    (mxuQ Γ N sel cd).eso e = mxSo Γ N sel e ∧ (mxuQ Γ N sel cd).esp e = Γ.esp e := by
  have : (mxuQ Γ N sel cd).edges.getD e (0, 0) = (mxSo Γ N sel e, Γ.esp e) := by
    simp [mxuQ, mxSo, List.getD_eq_getElem?_getD, he]
  exact ⟨by show ((mxuQ Γ N sel cd).edges.getD e (0, 0)).1 = _; rw [this],
    by show ((mxuQ Γ N sel cd).edges.getD e (0, 0)).2 = _; rw [this]⟩

theorem mxuQ_old {v : Nat} (hv : v < N) :
    (mxuQ Γ N sel cd).so v = Γ.so v ∧ (mxuQ Γ N sel cd).dim v = Γ.dim v := by
  simp [mxuQ, hv]

theorem mxuQ_copy (e : Nat) :
    (mxuQ Γ N sel cd).so (N + e) = true ∧ (mxuQ Γ N sel cd).dim (N + e) = cd e := by
  constructor <;> simp only [mxuQ, show ¬ (N + e < N) by omega, if_false,
    Nat.add_sub_cancel_left]

theorem mxuQ_wf (hΓ : Γ.WF) (hN : ∀ e < Γ.ne, Γ.eso e < N ∧ Γ.esp e < N) :
    (mxuQ Γ N sel cd).WF := by
  constructor
  · intro e he
    rw [mxuQ_ne] at he
    obtain ⟨h1, h2⟩ := mxuQ_edge Γ N sel cd he
    rw [h1, h2, (mxuQ_old Γ N sel cd (hN e he).2).1]
    refine ⟨?_, (hΓ.edge_types e he).2⟩
    unfold mxSo; split
    · exact (mxuQ_copy Γ N sel cd e).1
    · rw [(mxuQ_old Γ N sel cd (hN e he).1).1]; exact (hΓ.edge_types e he).1
  · intro v hv
    by_cases h : v < N
    · rw [(mxuQ_old Γ N sel cd h).1] at hv; rw [(mxuQ_old Γ N sel cd h).2]; exact hΓ.usp_even v hv
    · simp [mxuQ, h] at hv

end

/-! ## The transport theorem with arbitrary reference generators -/

/-- **Transport, general form.**  Non-`std` nodes are `SO`-type copies; at each factor `a` their
pairings reduce edge by edge (`htr`) to the pairing of `Q₀` with the reference generators `R a`
(dimension `Rd a`), whose sum over the copies at `a` vanishes (`hbase`). -/
theorem mxu_witness {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : CPat Γ fs c)
    (std : Nat → Bool) (Q Q0 : Config GI) (s : Step) (ss : List Step)
    (R : Nat → Nat → Mat GI) (Rd : Nat → Nat)
    (hso : ∀ v < P.nV, std v = false → Γ.so v = true)
    (hstd : ∀ v < P.nV, std v = true → ∀ r < Γ.dim v, ∀ t < Γ.dim v, mom Γ Q v r t = 0)
    (htr : ∀ e < Γ.ne, std (Γ.eso e) = false → ∀ A < ng (fs.getD (P.slot (Γ.eso e)) .G2),
      tr (Γ.dim (Γ.eso e)) (mmul (Γ.dim (Γ.eso e)) (P.toQModel.Pi (Γ.eso e) A)
        (soC (Γ.dim (Γ.esp e)) (Q e))) =
      tr (Rd (P.slot (Γ.eso e))) (mmul (Rd (P.slot (Γ.eso e))) (R (P.slot (Γ.eso e)) A)
        (soC (Γ.dim (Γ.esp e)) (Q0 e))))
    (hbase : ∀ a < fs.length, ∀ r < Rd a, ∀ t < Rd a, fsum Γ.ne (fun e =>
      if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then soC (Γ.dim (Γ.esp e)) (Q0 e) r t
      else 0) = 0)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) : HasHiggsWitness fs c := by
  refine P.hasWitness Q s ss hin hcl hne (P.toQModel.nodeFlat_of_tr std hstd ?_)
  intro a ha A hA
  let g : Nat → GI := fun e => tr (Rd a) (mmul (Rd a) (R a A) (soC (Γ.dim (Γ.esp e)) (Q0 e)))
  have key : ∀ v < P.toQModel.nV, (if P.toQModel.slot v = a ∧ std v = false then
      tr (Γ.dim v) (mmul (Γ.dim v) (P.toQModel.Pi v A) (mom Γ Q v)) else 0) =
      fsum Γ.ne (fun e => if Γ.eso e = v ∧ P.slot v = a ∧ std v = false then g e else 0) := by
    intro v hv
    change v < P.nV at hv
    by_cases hc : P.slot v = a ∧ std v = false
    · rw [if_pos (show P.toQModel.slot v = a ∧ std v = false from hc)]
      rw [mx_tr_mom_so P.wf Q (hso v hv hc.2)]
      refine HW.fsum_congr _ fun e he => ?_
      by_cases he' : Γ.eso e = v
      · rw [if_pos he', if_pos ⟨he', hc⟩]
        subst he'
        have := htr e he hc.2 A (by rw [hc.1]; exact hA)
        rw [hc.1] at this
        exact this
      · rw [if_neg he', if_neg (fun h => he' h.1)]
    · rw [if_neg (show ¬ (P.toQModel.slot v = a ∧ std v = false) from hc)]
      exact (HW.fsum_eq_zero _ fun e _ => if_neg (fun h => hc h.2)).symm
  rw [HW.fsum_congr _ key, HW.fsum_comm]
  have hsing : ∀ e < Γ.ne, fsum P.toQModel.nV (fun v =>
      if Γ.eso e = v ∧ P.slot v = a ∧ std v = false then g e else 0) =
      fsum Γ.ne (fun _ => 0) + (if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then g e else 0) := by
    intro e he
    change fsum P.nV _ = _
    rw [HW.fsum_const_zero, HW.fsum_single (p := Γ.eso e) (P.bnd e he).1 (fun v _ hv => if_neg
      (fun (h : Γ.eso e = v ∧ _) => hv h.1.symm))]
    by_cases h : P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false
    · rw [if_pos ⟨rfl, h⟩, if_pos h]; grind
    · rw [if_neg (fun h' => h h'.2), if_neg h]; grind
  rw [HW.fsum_congr _ hsing]
  have hz : (fsum Γ.ne fun e => fsum Γ.ne (fun _ => (0 : GI)) +
      (if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then g e else 0)) =
      tr (Rd a) (mmul (Rd a) (R a A) (fun r t => fsum Γ.ne (fun e =>
        (if P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false then soC (Γ.dim (Γ.esp e)) (Q0 e)
          else fun _ _ => 0) r t))) := by
    rw [mx_tr_fsum]
    refine HW.fsum_congr _ fun e _ => ?_
    rw [HW.fsum_const_zero]
    split
    · grind
    · rw [mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]; grind
  rw [hz]
  refine mx_tr_zero _ _ _ (fun r hr t ht => ?_)
  refine Eq.trans ?_ (hbase a ha r hr t ht)
  refine HW.fsum_congr _ fun e _ => ?_
  by_cases h : P.slot (Γ.eso e) = a ∧ std (Γ.eso e) = false
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-! ## Facts at the ends of a pattern edge -/

theorem mxu_fac {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c) {i : Nat}
    (hi : i < s.nodes.length) {g : Factor} (hg : kindAt s i = .fac g) (h2 : g ≠ .C 2) :
    fs.getD (D.φ i) .G2 = g := by
  have hK := D.kind i hi (D.φ i) (self_mem_nodeFacs i)
  rw [hg] at hK
  rcases hK.2 with h | ⟨h1, _⟩
  · exact h
  · exact absurd h1 h2

section
open Quiver

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P) {fs : List Factor} {c : List SHyper}
  (D : RealData s fs c)

theorem mxu_ends (t : Nat → Bool) (d : Nat → Nat) {e : Nat} (he : e < P.edges.length) :
    C.Ends e ((patQ P t d).eso e) ((patQ P t d).esp e) := by
  rw [patQ_eso P t d he, patQ_esp P t d he]
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem mxu_bso4 (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) {e : Nat} (he : e < P.edges.length) :
    kindAt s (s.edges.getD (C.ks e) dE).b ≠ .so4 := by
  show kindAt s (C.sE e).b ≠ .so4
  rcases C.sE_ends he with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact hso4 _ (C.rng e he).2
  · exact hso4 _ (C.rng e he).1

/-- The role of an edge at one of its ends is played by the hyper's weight there. -/
theorem mxu_mem (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) {e a b : Nat}
    (he : e < P.edges.length) (h : C.Ends e a b) {ρ : Role}
    (hρ : roleOf (C.K a) (C.Rp e a) = some ρ) :
    ρ ∈ roles (fs.getD (D.φ (C.vx a)) .G2) (wAt (D.hyp (C.ks e)) (D.φ (C.vx a))) := by
  obtain ⟨-, ⟨ρa, ha, ma⟩, ⟨ρb, hb, mb⟩⟩ :=
    cov_edge_roles D (C.ks_lt e he) (C.sE_half he) (C.mxu_bso4 hso4 he)
  rcases Ends.inc C he h with h1 | h1
  · rw [show C.Rp e a = (C.sE e).ra from C.crep_a he h1] at hρ
    have hk : C.K a = kindAt s (C.sE e).a := by unfold K; rw [h1]
    rw [hk] at hρ
    have : ρa = ρ := by
      have := ha; unfold sE at hρ; rw [hρ] at this; cases this; rfl
    subst this
    have h1' : (s.edges.getD (C.ks e) dE).a = C.vx a := h1
    rw [h1'] at ma; exact ma
  · rw [show C.Rp e a = (C.sE e).rb from C.crep_b he h1] at hρ
    have hk : C.K a = kindAt s (C.sE e).b := by unfold K; rw [h1]
    rw [hk] at hρ
    have : ρb = ρ := by
      have := hb; unfold sE at hρ; rw [hρ] at this; cases this; rfl
    subst this
    have h1' : (s.edges.getD (C.ks e) dE).b = C.vx a := h1
    rw [h1'] at mb; exact mb

theorem mxu_wuniq (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) {e e' a b b' : Nat} {ρ : Role}
    (he : e < P.edges.length) (h : C.Ends e a b) (he' : e' < P.edges.length) (h' : C.Ends e' a b')
    (r : roleOf (C.K a) (C.Rp e a) = some ρ) (r' : roleOf (C.K a) (C.Rp e' a) = some ρ)
    (h8 : ρ ≠ .soV 8) (hsd : (ade_SD ρ).isSome) :
    wAt (D.hyp (C.ks e)) (D.φ (C.vx a)) = wAt (D.hyp (C.ks e')) (D.φ (C.vx a)) := by
  have m1 := C.mxu_mem D hso4 he h r
  have m2 := C.mxu_mem D hso4 he' h' r'
  have h4 : fs.getD (D.φ (C.vx a)) .G2 ≠ .D 4 := by
    intro h4; rw [h4] at m1; exact h8 (mxd_D4_role m1)
  exact ade_role_uniq h4 m1 m2 hsd

/-! ## The split placement -/

section Split
variable (t : Nat → Bool) (dref : Nat → Nat) (sel : Nat → Bool) (cd : Nat → Nat)

/-- Reference generators of a factor: the vector `8` of `SO(8)`, else the `7`. -/
def mxuR (fs : List Factor) (a A : Nat) : Mat GI :=
  if fs.getD a .G2 = .D 4 then ml_so8Gen 0 A else (vecM 7).gen A
def mxuRd (fs : List Factor) (a : Nat) : Nat := if fs.getD a .G2 = .D 4 then 8 else 7

/-- The node of the split pattern. -/
def mxuNode (v : Nat) : Nat :=
  if v < P.m then C.vx v else C.vx ((patQ P t dref).eso (v - P.m))

theorem mxuNode_so {e : Nat} (he : e < P.edges.length) :
    C.mxuNode t dref (mxSo (patQ P t dref) P.m sel e) = C.vx ((patQ P t dref).eso e) := by
  have hlt : (patQ P t dref).eso e < P.m := by rw [patQ_eso P t dref he]; have := C.rng e he; split <;> omega
  unfold mxuNode mxSo
  split
  · simp only [show ¬ (P.m + e < P.m) by omega, if_false, Nat.add_sub_cancel_left]
  · simp [hlt]

include C in
theorem mxu_hN : ∀ e < (patQ P t dref).ne,
    (patQ P t dref).eso e < P.m ∧ (patQ P t dref).esp e < P.m := by
  intro e he
  rw [patQ_ne] at he
  rw [patQ_eso P t dref he, patQ_esp P t dref he]
  have := C.rng e he
  constructor <;> split <;> omega

/-- The split pattern on the skeleton. -/
def mxuPat (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) (hwf : (patQ P t dref).WF) :
    SkPat s (mxuQ (patQ P t dref) P.m sel cd) where
  nV := P.m + (patQ P t dref).ne
  node := C.mxuNode t dref
  virt _ := false
  sk := C.ks
  fwd e := decide ((C.sE e).a = C.vx ((patQ P t dref).eso e))
  wf := mxuQ_wf _ _ _ _ hwf (C.mxu_hN t dref)
  bnd e he := by
    rw [mxuQ_ne] at he
    obtain ⟨h1, h2⟩ := mxuQ_edge (patQ P t dref) P.m sel cd he
    have hN := C.mxu_hN t dref e he
    rw [h1, h2]; unfold mxSo
    refine ⟨?_, by omega⟩
    split <;> omega
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := by
    unfold mxuNode
    by_cases h : v < P.m
    · simp only [h, if_true]; exact ⟨C.vx_lt h, hso4 v h⟩
    · simp only [h, if_false]
      have he : v - P.m < (patQ P t dref).ne := by omega
      have := (C.mxu_hN t dref _ he).1
      exact ⟨C.vx_lt this, hso4 _ this⟩
  sk_lt e he _ := by
    rw [mxuQ_ne] at he
    obtain ⟨h1, h2⟩ := mxuQ_edge (patQ P t dref) P.m sel cd he
    rw [patQ_ne] at he
    refine ⟨C.ks_lt e he, C.sE_half he, ?_⟩
    rw [h1, h2, C.mxuNode_so t dref sel he]
    have hb : C.mxuNode t dref ((patQ P t dref).esp e) = C.vx ((patQ P t dref).esp e) := by
      unfold mxuNode; rw [if_pos (C.mxu_hN t dref e (by rw [patQ_ne]; exact he)).2]
    rw [hb]
    have hE := C.mxu_ends t dref he
    have hne : C.vx ((patQ P t dref).eso e) ≠ C.vx ((patQ P t dref).esp e) := fun h =>
      Ends.ne C he hE (C.vx_inj (Ends.lt C he hE).1 (Ends.lt C he hE).2 h)
    have hends : ((C.sE e).a = C.vx ((patQ P t dref).eso e) ∧
        (C.sE e).b = C.vx ((patQ P t dref).esp e)) ∨
        ((C.sE e).a = C.vx ((patQ P t dref).esp e) ∧
        (C.sE e).b = C.vx ((patQ P t dref).eso e)) := by
      rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · exact C.sE_ends he
      · rcases C.sE_ends he with h | h
        · exact Or.inr h
        · exact Or.inl h
    rcases hends with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rw [if_pos (by simpa using ha)]; exact ⟨ha, hb'⟩
    · rw [if_neg (by simp only [decide_eq_true_eq]; rw [ha]; exact Ne.symm hne)]; exact ⟨hb', ha⟩
  sk_inj e he e' he' _ _ h := by
    rw [mxuQ_ne, patQ_ne] at he he'
    exact C.ks_inj e he e' he' h
  leaf_inj _ _ _ _ h := absurd h (by decide)

/-- Weights: an unselected node reads its weight off `inc`; a selected old node (isolated) gets
the vector weight; a copy reads off its edge. -/
def mxuWt (inc : Nat → Nat) (v : Nat) : List Nat :=
  if v < P.m then
    (if sel v then (if C.K v = .fac (.D 4) then [1, 0, 0, 0] else [1, 0, 0])
     else wAt (D.hyp (C.ks (inc v))) (D.φ (C.vx v)))
  else wAt (D.hyp (C.ks (v - P.m))) (D.φ (C.vx ((patQ P t dref).eso (v - P.m))))

theorem mxu_vec8 (hf : Factor.Adm (.D 4)) : RoleModel (.D 4) [1, 0, 0, 0] true 8 :=
  cov_role_model (ρ := .soV 8) hf (by decide) rfl
theorem mxu_vec7 (hf : Factor.Adm (.B 3)) : RoleModel (.B 3) [1, 0, 0] true 7 :=
  cov_role_model (ρ := .soV 7) hf (by decide) rfl

variable (ρ0 : Nat → Role) (inc : Nat → Nat)

/-- **The split content placement.** -/
noncomputable def mxuCPat (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) (hwf : (patQ P t dref).WF)
    (hsel : ∀ a < P.m, sel a = true → t a = true ∧
      ((C.K a = .fac (.D 4) ∧ dref a = 8) ∨ (C.K a = .fac (.B 3) ∧ dref a = 7)))
    (hun : ∀ e < P.edges.length, ∀ a b, C.Ends e a b → sel a = false →
      roleOf (C.K a) (C.Rp e a) = some (ρ0 a))
    (h8 : ∀ a < P.m, sel a = false → ρ0 a ≠ .soV 8)
    (hsd0 : ∀ a < P.m, sel a = false → (ade_SD (ρ0 a)).isSome ∧ roleSO (ρ0 a) = t a ∧
      dref a = roleDim (ρ0 a))
    (hcd : ∀ e < P.edges.length, ∃ ρ,
      roleOf (C.K ((patQ P t dref).eso e)) (C.Rp e ((patQ P t dref).eso e)) = some ρ ∧
      cov_roleSD ρ = some (true, cd e))
    (hinc : ∀ a < P.m, inc a < P.edges.length ∧ ∃ b, C.Ends (inc a) a b) :
    CPat (mxuQ (patQ P t dref) P.m sel cd) fs c :=
  (C.mxuPat t dref sel cd hso4 hwf).toCPat D hff (C.mxuWt D t dref sel inc) (fun _ _ h => nomatch h)
    (fun e he _ => by
      rw [mxuQ_ne] at he
      obtain ⟨h1, h2⟩ := mxuQ_edge (patQ P t dref) P.m sel cd he
      have hN := C.mxu_hN t dref e he
      rw [patQ_ne] at he
      have hE := C.mxu_ends t dref he
      refine ⟨?_, ?_⟩
      · show wAt (D.hyp (C.ks e)) (D.φ (C.mxuNode t dref ((mxuQ (patQ P t dref) P.m sel cd).eso e))) = _
        rw [h1, C.mxuNode_so t dref sel he]
        unfold mxSo mxuWt
        cases hs : sel ((patQ P t dref).eso e)
        · simp only [Bool.false_eq_true, if_false, if_pos hN.1]
          rw [if_neg (by simp [hs])]
          obtain ⟨hi, b, hb⟩ := hinc _ hN.1
          exact C.mxu_wuniq D hso4 he hE hi hb (hun e he _ _ hE hs) (hun _ hi _ _ hb hs)
            (h8 _ hN.1 hs) (hsd0 _ hN.1 hs).1
        · simp only [if_true, show ¬ (P.m + e < P.m) by omega, if_false, Nat.add_sub_cancel_left]
      · show wAt (D.hyp (C.ks e)) (D.φ (C.mxuNode t dref ((mxuQ (patQ P t dref) P.m sel cd).esp e))) = _
        rw [h2]
        have hsp : sel ((patQ P t dref).esp e) = false := by
          cases h : sel ((patQ P t dref).esp e)
          · rfl
          · have := (hsel _ hN.2 h).1
            have := (hwf.edge_types e (by rw [patQ_ne]; exact he)).2
            simp_all [patQ]
        have hE' : C.Ends e ((patQ P t dref).esp e) ((patQ P t dref).eso e) := by
          rcases hE with ⟨x, y⟩ | ⟨x, y⟩
          · exact Or.inr ⟨y, x⟩
          · exact Or.inl ⟨y, x⟩
        simp only [mxuNode, mxuWt, hN.2, if_true, hsp, Bool.false_eq_true, if_false]
        obtain ⟨hi, b, hb⟩ := hinc _ hN.2
        exact C.mxu_wuniq D hso4 he hE' hi hb (hun e he _ _ hE' hsp) (hun _ hi _ _ hb hsp)
          (h8 _ hN.2 hsp) (hsd0 _ hN.2 hsp).1)
    (fun v hv _ => by
      by_cases h : v < P.m
      · show RoleModel (fs.getD (D.φ (C.mxuNode t dref v)) .G2) (C.mxuWt D t dref sel inc v)
          ((mxuQ (patQ P t dref) P.m sel cd).so v) ((mxuQ (patQ P t dref) P.m sel cd).dim v)
        rw [(mxuQ_old _ _ sel cd h).1, (mxuQ_old _ _ sel cd h).2]
        have hadm := cov_adm hfs (D.φ_lt (C.vx_lt h))
        simp only [mxuNode, mxuWt, h, if_true]
        show RoleModel _ _ (t v) (dref v)
        cases hs : sel v
        · simp only [Bool.false_eq_true, if_false]
          obtain ⟨hi, b, hb⟩ := hinc v h
          have m := C.mxu_mem D hso4 hi hb (hun _ hi _ _ hb hs)
          obtain ⟨s1, s2, s3⟩ := hsd0 v h hs
          rw [s3, ← s2]
          exact ade_role_model hadm m (ade_SD_eq s1)
        · simp only [if_true]
          obtain ⟨ht, hk⟩ := hsel v h hs
          rw [ht]
          rcases hk with ⟨hk, hd⟩ | ⟨hk, hd⟩
          · rw [if_pos hk, hd, mxu_fac D (C.vx_lt h) hk (by decide)]
            rw [mxu_fac D (C.vx_lt h) hk (by decide)] at hadm
            exact mxu_vec8 hadm
          · rw [if_neg (by rw [hk]; decide), hd, mxu_fac D (C.vx_lt h) hk (by decide)]
            rw [mxu_fac D (C.vx_lt h) hk (by decide)] at hadm
            exact mxu_vec7 hadm
      · obtain ⟨e, rfl⟩ : ∃ e, v = P.m + e := ⟨v - P.m, by omega⟩
        have he : e < P.edges.length := by
          have : P.m + e < P.m + (patQ P t dref).ne := hv
          rw [patQ_ne] at this; omega
        show RoleModel (fs.getD (D.φ (C.mxuNode t dref (P.m + e))) .G2) (C.mxuWt D t dref sel inc (P.m + e))
          ((mxuQ (patQ P t dref) P.m sel cd).so (P.m + e)) ((mxuQ (patQ P t dref) P.m sel cd).dim (P.m + e))
        rw [(mxuQ_copy _ _ sel cd e).1, (mxuQ_copy _ _ sel cd e).2]
        simp only [mxuNode, mxuWt, show ¬ (P.m + e < P.m) by omega, if_false, Nat.add_sub_cancel_left]
        have hN := C.mxu_hN t dref e (by rw [patQ_ne]; exact he)
        have hadm := cov_adm hfs (D.φ_lt (C.vx_lt hN.1))
        obtain ⟨ρ, r, hsd⟩ := hcd e he
        exact cov_role_model hadm (C.mxu_mem D hso4 he (C.mxu_ends t dref he) r) hsd)

include D in
/-- **Split witness on a tree pattern**: the selected (`SO(8)`, `SO(7)`) vertices may use
different irreps on different edges. -/
theorem mxu_split (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) (hwf : (patQ P t dref).WF)
    (hsel : ∀ a < P.m, sel a = true → t a = true ∧
      ((C.K a = .fac (.D 4) ∧ dref a = 8) ∨ (C.K a = .fac (.B 3) ∧ dref a = 7)))
    (hun : ∀ e < P.edges.length, ∀ a b, C.Ends e a b → sel a = false →
      roleOf (C.K a) (C.Rp e a) = some (ρ0 a))
    (h8 : ∀ a < P.m, sel a = false → ρ0 a ≠ .soV 8)
    (hsd0 : ∀ a < P.m, sel a = false → (ade_SD (ρ0 a)).isSome ∧ roleSO (ρ0 a) = t a ∧
      dref a = roleDim (ρ0 a))
    (hcd : ∀ e < P.edges.length, ∃ ρ,
      roleOf (C.K ((patQ P t dref).eso e)) (C.Rp e ((patQ P t dref).eso e)) = some ρ ∧
      cov_roleSD ρ = some (true, cd e))
    (hinc : ∀ a < P.m, inc a < P.edges.length ∧ ∃ b, C.Ends (inc a) a b)
    (Q0 : Config GI) (hflat : FFlat (patQ P t dref) Q0) (T : Nat → List Nat → Mat GI)
    (htr : ∀ e < P.edges.length, sel ((patQ P t dref).eso e) = true →
      ∀ A < ng (fs.getD (D.φ (C.vx ((patQ P t dref).eso e))) .G2),
      tr (cd e) (mmul (cd e) ((nodeM fs (D.φ (C.vx ((patQ P t dref).eso e)))
          (wAt (D.hyp (C.ks e)) (D.φ (C.vx ((patQ P t dref).eso e))))).gen A)
        (soC (dref ((patQ P t dref).esp e))
          (T e (wAt (D.hyp (C.ks e)) (D.φ (C.vx ((patQ P t dref).eso e))))))) =
      tr (mxuRd fs (D.φ (C.vx ((patQ P t dref).eso e))))
        (mmul (mxuRd fs (D.φ (C.vx ((patQ P t dref).eso e))))
          (mxuR fs (D.φ (C.vx ((patQ P t dref).eso e))) A)
          (soC (dref ((patQ P t dref).esp e)) (Q0 e))))
    (hsp : ∀ e < P.edges.length, sel ((patQ P t dref).eso e) = true → ∀ w,
      ∀ a < dref ((patQ P t dref).esp e), ∀ b < dref ((patQ P t dref).esp e),
      spC (cd e) (T e w) a b = spC (dref ((patQ P t dref).eso e)) (Q0 e) a b)
    {e₀ : Nat} (he₀ : e₀ < P.edges.length)
    (hinv : wtrace (patQ P t dref) Q0 ⟨e₀, true⟩ (mxdW1 e₀) ≠ 0) : HasHiggsWitness fs c := by
  let Pc := C.mxuCPat D t dref sel cd ρ0 inc hfs hff hso4 hwf hsel hun h8 hsd0 hcd hinc
  let wc : Nat → List Nat := fun e => wAt (D.hyp (C.ks e)) (D.φ (C.vx ((patQ P t dref).eso e)))
  let Q : Config GI := fun e => if sel ((patQ P t dref).eso e) then T e (wc e) else Q0 e
  let std : Nat → Bool := fun v => decide (v < P.m) || !sel ((patQ P t dref).eso (v - P.m))
  have hN := C.mxu_hN t dref
  have hne' : (patQ P t dref).ne = P.edges.length := patQ_ne P t dref
  have hstd_copy : ∀ e, std (P.m + e) = !sel ((patQ P t dref).eso e) := fun e => by
    simp only [std, Nat.add_sub_cancel_left, show ¬ (P.m + e < P.m) by omega, decide_false,
      Bool.false_or]
  have hed : ∀ e < (mxuQ (patQ P t dref) P.m sel cd).ne, e < P.edges.length ∧ (mxuQ (patQ P t dref) P.m sel cd).eso e = mxSo (patQ P t dref) P.m sel e ∧ (mxuQ (patQ P t dref) P.m sel cd).esp e = (patQ P t dref).esp e :=
    fun e he => by
      rw [mxuQ_ne] at he
      exact ⟨by rw [← hne']; exact he, mxuQ_edge (patQ P t dref) P.m sel cd he⟩
  have hdimso : ∀ e < P.edges.length, (mxuQ (patQ P t dref) P.m sel cd).dim (mxSo (patQ P t dref) P.m sel e) =
      if sel ((patQ P t dref).eso e) then cd e else (patQ P t dref).dim ((patQ P t dref).eso e) := by
    intro e he
    unfold mxSo; split
    · exact (mxuQ_copy (patQ P t dref) P.m sel cd e).2
    · exact (mxuQ_old (patQ P t dref) P.m sel cd (hN e (by rw [hne']; exact he)).1).2
  have hRd : ∀ v < P.m, sel v = true → mxuRd fs (D.φ (C.vx v)) = dref v := by
    intro v hv hs
    rcases (hsel v hv hs).2 with ⟨hk, hd⟩ | ⟨hk, hd⟩
    · unfold mxuRd; rw [mxu_fac D (C.vx_lt hv) hk (by decide), if_pos rfl, hd]
    · unfold mxuRd; rw [mxu_fac D (C.vx_lt hv) hk (by decide), if_neg (by decide), hd]
  refine mxu_witness Pc std Q Q0 ⟨e₀, true⟩ (mxdW1 e₀) (mxuR fs) (mxuRd fs) ?_ ?_ ?_ ?_ ?_
    (mx_closed1 _ _) ?_
  · intro v _ hs
    have hvN : ¬ v < P.m := by intro h; simp [std, h] at hs
    obtain ⟨e, rfl⟩ : ∃ e, v = P.m + e := ⟨v - P.m, by omega⟩
    exact (mxuQ_copy (patQ P t dref) P.m sel cd e).1
  · -- ordinary nodes
    intro v hv hs r hr t' ht
    by_cases hvN : v < P.m
    · rw [(mxuQ_old (patQ P t dref) P.m sel cd hvN).2] at hr ht
      by_cases hso : (patQ P t dref).so v
      · by_cases hsv : sel v
        · unfold mom
          refine HW.fsum_eq_zero _ fun e he => ?_
          obtain ⟨he', h1, h2⟩ := hed e he
          rw [emom_eq, h1, h2]
          have : mxSo (patQ P t dref) P.m sel e ≠ v := by
            unfold mxSo; split
            · omega
            · rename_i h; intro h'; rw [h'] at h; exact h hsv
          rw [if_neg this]
          have : (patQ P t dref).esp e ≠ v := fun h => by
            have := (hwf.edge_types e (by rw [hne']; exact he')).2
            rw [h, hso] at this; exact absurd this (by decide)
          rw [if_neg this]; grind
        · have hso' : (mxuQ (patQ P t dref) P.m sel cd).so v = true := by rw [(mxuQ_old (patQ P t dref) P.m sel cd hvN).1]; exact hso
          rw [mx_mom_so (mxuQ_wf (patQ P t dref) P.m sel cd hwf hN) Q hso']
          refine Eq.trans ?_ (hflat v r hr t' ht)
          rw [mx_mom_so hwf Q0 hso, mxuQ_ne]
          refine HW.fsum_congr _ fun e he => ?_
          obtain ⟨h1, h2⟩ := mxuQ_edge (patQ P t dref) P.m sel cd he
          rw [h1, h2, (mxuQ_old (patQ P t dref) P.m sel cd (hN e he).2).2]
          by_cases hh : (patQ P t dref).eso e = v
          · have hmv : mxSo (patQ P t dref) P.m sel e = v := by unfold mxSo; rw [hh, if_neg hsv]
            rw [if_pos hmv, if_pos hh]
            show soC _ (if sel ((patQ P t dref).eso e) then _ else Q0 e) r t' = _
            rw [hh, if_neg hsv]
          · have hmv : mxSo (patQ P t dref) P.m sel e ≠ v := by
              unfold mxSo; split
              · omega
              · exact hh
            rw [if_neg hmv, if_neg hh]
      · have hso' : (mxuQ (patQ P t dref) P.m sel cd).so v = false := by
          rw [(mxuQ_old (patQ P t dref) P.m sel cd hvN).1]; simpa using hso
        rw [mx_mom_sp (mxuQ_wf (patQ P t dref) P.m sel cd hwf hN) Q hso']
        refine Eq.trans ?_ (hflat v r hr t' ht)
        rw [mx_mom_sp hwf Q0 (by simpa using hso), mxuQ_ne]
        refine HW.fsum_congr _ fun e he => ?_
        obtain ⟨h1, h2⟩ := mxuQ_edge (patQ P t dref) P.m sel cd he
        rw [h2, h1, hdimso e (by rw [← hne']; exact he)]
        by_cases hh : (patQ P t dref).esp e = v
        · rw [if_pos hh, if_pos hh]
          subst hh
          show spC _ (if sel ((patQ P t dref).eso e) then _ else Q0 e) r t' = _
          split
          · rename_i hs'
            exact hsp e (by rw [← hne']; exact he) hs' _ r hr t' ht
          · rfl
        · rw [if_neg hh, if_neg hh]
    · obtain ⟨e, rfl⟩ : ∃ e, v = P.m + e := ⟨v - P.m, by omega⟩
      have hns : sel ((patQ P t dref).eso e) = false := by
        have := hs; rw [hstd_copy] at this; simpa using this
      unfold mom
      refine HW.fsum_eq_zero _ fun e' he' => ?_
      obtain ⟨he'', h1, h2⟩ := hed e' he'
      rw [emom_eq, h1, h2]
      have : mxSo (patQ P t dref) P.m sel e' ≠ P.m + e := by
        unfold mxSo; split
        · rename_i hs'; intro h
          have : e' = e := by omega
          subst this; rw [hns] at hs'; exact absurd hs' (by decide)
        · have := (hN e' (by rw [hne']; exact he'')).1; omega
      rw [if_neg this]
      have : (patQ P t dref).esp e' ≠ P.m + e := by have := (hN e' (by rw [hne']; exact he'')).2; omega
      rw [if_neg this]; grind
  · -- transport
    intro e he hs A hA
    obtain ⟨he', h1, h2⟩ := hed e he
    by_cases hsel' : sel ((patQ P t dref).eso e) = true
    · have hso : (mxuQ (patQ P t dref) P.m sel cd).eso e = P.m + e := by rw [h1]; unfold mxSo; rw [if_pos hsel']
      have hQ : Q e = T e (wc e) := if_pos hsel'
      rw [hso] at hA ⊢
      rw [h2, (mxuQ_old (patQ P t dref) P.m sel cd (hN e (by rw [hne']; exact he')).2).2, hQ,
        (mxuQ_copy (patQ P t dref) P.m sel cd e).2]
      have hPi : Pc.toQModel.Pi (P.m + e) A = (nodeM fs (D.φ (C.vx ((patQ P t dref).eso e))) (wc e)).gen A := by
        unfold QModel.Pi; rw [if_pos (mxuQ_copy (patQ P t dref) P.m sel cd e).1]
        show (nodeM fs (D.φ (C.mxuNode t dref (P.m + e))) (C.mxuWt D t dref sel inc (P.m + e))).gen A = _
        simp only [mxuNode, mxuWt, show ¬ (P.m + e < P.m) by omega, if_false, Nat.add_sub_cancel_left]
        rfl
      have hslot : Pc.slot (P.m + e) = D.φ (C.vx ((patQ P t dref).eso e)) := by
        show D.φ (C.mxuNode t dref (P.m + e)) = _
        simp only [mxuNode, show ¬ (P.m + e < P.m) by omega, if_false, Nat.add_sub_cancel_left]
      rw [hPi, hslot]
      rw [hslot] at hA
      exact htr e he' hsel' A hA
    · have hso : (mxuQ (patQ P t dref) P.m sel cd).eso e = (patQ P t dref).eso e := by rw [h1]; unfold mxSo; rw [if_neg hsel']
      have : std ((patQ P t dref).eso e) = true := by simp [std, (hN e (by rw [hne']; exact he')).1]
      rw [hso, this] at hs; exact absurd hs (by decide)
  · -- the reference is flat at each split factor
    intro a _ r hr t' ht
    have step1 : ∀ e < (mxuQ (patQ P t dref) P.m sel cd).ne, (if Pc.slot ((mxuQ (patQ P t dref) P.m sel cd).eso e) = a ∧ std ((mxuQ (patQ P t dref) P.m sel cd).eso e) = false then
        soC ((mxuQ (patQ P t dref) P.m sel cd).dim ((mxuQ (patQ P t dref) P.m sel cd).esp e)) (Q0 e) r t' else 0) =
        fsum P.m (fun v => if (patQ P t dref).eso e = v ∧ sel v = true ∧ D.φ (C.vx v) = a then
          soC ((patQ P t dref).dim ((patQ P t dref).esp e)) (Q0 e) r t' else 0) := by
      intro e he
      obtain ⟨he', h1, h2⟩ := hed e he
      have hNe := hN e (by rw [hne']; exact he')
      rw [h1, h2, (mxuQ_old (patQ P t dref) P.m sel cd hNe.2).2]
      have hsl : Pc.slot (mxSo (patQ P t dref) P.m sel e) = D.φ (C.vx ((patQ P t dref).eso e)) := by
        show D.φ (C.mxuNode t dref _) = _; rw [C.mxuNode_so t dref sel he']
      rw [hsl, HW.fsum_single (p := (patQ P t dref).eso e) hNe.1 (fun v _ hv => if_neg
        (fun (h : (patQ P t dref).eso e = v ∧ _) => hv h.1.symm))]
      have hstd' : std (mxSo (patQ P t dref) P.m sel e) = !sel ((patQ P t dref).eso e) := by
        unfold mxSo; split
        · rename_i h; rw [hstd_copy, h]
        · rename_i h; simp [std, hNe.1, h]
      rw [hstd']
      by_cases hh : sel ((patQ P t dref).eso e) = true ∧ D.φ (C.vx ((patQ P t dref).eso e)) = a
      · rw [if_pos ⟨hh.2, by rw [hh.1]; rfl⟩, if_pos ⟨rfl, hh⟩]
      · rw [if_neg (fun h => hh ⟨by simpa using h.2, h.1⟩), if_neg (fun h => hh h.2)]
    rw [HW.fsum_congr _ step1, mxuQ_ne, HW.fsum_comm]
    refine HW.fsum_eq_zero _ fun v hv => ?_
    by_cases hva : sel v = true ∧ D.φ (C.vx v) = a
    · have hso : (patQ P t dref).so v = true := by
        show t v = true; exact (hsel v hv hva.1).1
      have hRd' := hRd v hv hva.1
      rw [hva.2] at hRd'
      have hm := hflat v r (by show r < dref v; rw [← hRd']; exact hr) t'
        (by show t' < dref v; rw [← hRd']; exact ht)
      rw [mx_mom_so hwf Q0 hso] at hm
      refine Eq.trans ?_ hm
      refine HW.fsum_congr _ fun e _ => ?_
      by_cases hh : (patQ P t dref).eso e = v
      · rw [if_pos ⟨hh, hva⟩, if_pos hh]
      · rw [if_neg (fun h => hh h.1), if_neg hh]
    · exact HW.fsum_eq_zero _ fun e _ => if_neg (fun h => hva h.2)
  · refine ⟨by rw [mxuQ_ne, hne']; exact he₀, fun t ht => ?_⟩
    simp only [mxdW1, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rw [mxuQ_ne, hne']; rcases ht with rfl | rfl | rfl <;> exact he₀
  · -- the invariant
    have he0 : e₀ < (patQ P t dref).ne := by rw [hne']; exact he₀
    obtain ⟨h1, h2⟩ := mxuQ_edge (patQ P t dref) P.m sel cd he0
    have ety := hwf.edge_types e₀ he0
    have ety' := (mxuQ_wf (patQ P t dref) P.m sel cd hwf hN).edge_types e₀ (by rw [mxuQ_ne]; exact he0)
    rw [mxd_wtrace1_eq (mxuQ (patQ P t dref) P.m sel cd) Q ety'.1 ety'.2]
    rw [mxd_wtrace1_eq (patQ P t dref) Q0 ety.1 ety.2] at hinv
    rw [h2, (mxuQ_old (patQ P t dref) P.m sel cd (hN e₀ he0).2).2, h1, hdimso e₀ he₀]
    have hS : MEq ((patQ P t dref).dim ((patQ P t dref).esp e₀)) ((patQ P t dref).dim ((patQ P t dref).esp e₀))
        (spC (if sel ((patQ P t dref).eso e₀) then cd e₀ else (patQ P t dref).dim ((patQ P t dref).eso e₀)) (Q e₀))
        (spC ((patQ P t dref).dim ((patQ P t dref).eso e₀)) (Q0 e₀)) := by
      intro a ha b hb
      show spC _ (if sel ((patQ P t dref).eso e₀) then _ else Q0 e₀) a b = _
      split
      · rename_i hs; exact hsp e₀ he₀ hs _ a ha b hb
      · rfl
    rw [tr_congr (mmul_congr (MEq.refl _ _ _) (mmul_congr hS
      (mmul_congr (MEq.refl _ _ _) hS)))]
    exact hinv

end Split

end TreeCtx

end

end N2.HU
