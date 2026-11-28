import N2Classification.Higgsless.Cover.ADEPlace
import N2Classification.Higgsless.Witness.D4
import N2Classification.Higgsless.Edges

/-!
# Four-valent nodes (`ade_`): the `D̃₄` star at every rank

* `ade_edge_types`: the two ends of a half skeleton edge of a realisation play orthosymplectic
  roles of opposite types (pseudoreality of the half-hyper).
* `ade_roleDim_ge`: an orthosymplectic role of an admissible factor has dimension `≥ 2`
  (`≥ 3` for `SO` type).
* `ade_star_witness`: a node `i` joined by four half edges, all through the **same** role `ρ`
  at `i`, to four distinct non-`so4` nodes, has a Higgs witness (`USp(2)[SO(1)⁴]` for a `USp`
  centre, `SO(4)[USp(2)⁴]` for an `SO` centre of dimension `≥ 4`), under `D4Uniform`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem ade_sd_of_pr {ρ : Role} (h : ρ.sdR = true) (hr : ∃ k r, roleOf k r = some ρ) :
    (ade_SD ρ).isSome ∧ roleSO ρ = !ρ.prR := by
  obtain ⟨k, r, hk⟩ := hr
  cases ρ with
  | suF N =>
    simp [Role.sdR] at h; subst h
    simp [ade_SD, roleSO, Role.prR]
  | uspF m => simp [ade_SD, cov_roleSD, roleSO, Role.prR]
  | soV N => simp [ade_SD, cov_roleSD, roleSO, Role.prR]
  | so7S => simp [ade_SD, cov_roleSD, roleSO, Role.prR]
  | g2F => simp [ade_SD, cov_roleSD, roleSO, Role.prR]
  | so9S =>
    exfalso; unfold roleOf at hk; split at hk <;> simp at hk
  | su3Adj =>
    exfalso; unfold roleOf at hk; split at hk <;> simp at hk

/-- **Types at the ends of a half edge.** -/
theorem ade_edge_types {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) {k : Nat} (hk : k < s.edges.length)
    (hh : (s.edges.getD k dE).half = true) (hb : kindAt s (s.edges.getD k dE).b ≠ .so4)
    {ρa ρb : Role}
    (ha : roleOf (kindAt s (s.edges.getD k dE).a) (s.edges.getD k dE).ra = some ρa)
    (hb' : roleOf (kindAt s (s.edges.getD k dE).b) (s.edges.getD k dE).rb = some ρb) :
    (ade_SD ρa).isSome ∧ (ade_SD ρb).isSome ∧ roleSO ρa = !roleSO ρb := by
  obtain ⟨_, hE⟩ := D.half_edge hk hh
  have hv := hE.1
  have hmem := D.mem_c_of_flat (D.hyp_mem_flat hk hh)
  have hhalf := hff.1 _ hmem
  obtain ⟨g, ⟨ρ1, h1, m1⟩, ⟨ρ2, h2, m2⟩⟩ := cov_edge_roles D hk hh hb
  rw [ha] at h1; rw [hb'] at h2; cases h1; cases h2
  have hl := len_gaugeOf fs
  have hpr := (c7b_pseudoreal_gon2 g).mp (hv.2.2.2 hhalf)
  obtain ⟨sa, pa⟩ := role_sd_pr hfs (hl ▸ g.2.1) hv ha m1
  obtain ⟨sb, pb⟩ := role_sd_pr hfs (hl ▸ g.2.2.1) hv hb' m2
  rw [sa, sb, pa, pb] at hpr
  obtain ⟨ea1, ea2⟩ := c7b_role_sd ha
  obtain ⟨eb1, eb2⟩ := c7b_role_sd hb'
  rw [ea1, eb1, ea2, eb2] at hpr
  obtain ⟨⟨s1, s2⟩, hp⟩ := hpr
  obtain ⟨A1, A2⟩ := ade_sd_of_pr s1 ⟨_, _, ha⟩
  obtain ⟨B1, B2⟩ := ade_sd_of_pr s2 ⟨_, _, hb'⟩
  refine ⟨A1, B1, ?_⟩
  rw [A2, B2]
  revert hp
  generalize ρa.prR = x; generalize ρb.prR = y
  cases x <;> cases y <;> simp

/-- Dimensions of orthosymplectic roles of admissible factors. -/
theorem ade_roleDim_ge {f : Factor} (hf : f.Adm) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    (hs : (ade_SD ρ).isSome) : 2 ≤ roleDim ρ ∧ (roleSO ρ = true → 3 ≤ roleDim ρ) := by
  cases ρ with
  | suF N =>
    by_cases h2 : N = 2
    · subst h2; simp [roleDim, roleSO, ade_SD]
    · have : ade_SD (.suF N) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  | uspF m =>
    have : 1 ≤ m := by
      cases f <;> simp [roles] at hρ <;> simp [Factor.Adm] at hf <;> omega
    simp [roleDim, roleSO, ade_SD, cov_roleSD]; omega
  | soV N =>
    have : 3 ≤ N := by
      cases f <;> simp [roles] at hρ <;> simp [Factor.Adm] at hf <;> omega
    simp [roleDim, roleSO, ade_SD, cov_roleSD]; omega
  | so7S => simp [roleDim, roleSO, ade_SD, cov_roleSD]
  | g2F => simp [roleDim, roleSO, ade_SD, cov_roleSD]
  | so9S => simp [ade_SD, cov_roleSD] at hs
  | su3Adj => simp [ade_SD, cov_roleSD] at hs

/-! ## The star pattern -/

/-- The `D̃₄` star: centre `0` of type `so` and dimension `dc`, leaves `1..4` of dimension `dl`. -/
def ade_starQ (so : Bool) (dc dl : Nat) : OSQ :=
  mkQ [so, !so, !so, !so, !so] [dc, dl, dl, dl, dl]
    (if so then [(0, 1), (0, 2), (0, 3), (0, 4)] else [(1, 0), (2, 0), (3, 0), (4, 0)])

theorem ade_starQ_u : ade_starQ false 2 1 = wD4uQ := rfl
theorem ade_starQ_o : ade_starQ true 4 2 = wD4oQ := rfl

theorem ade_starQ_ne (so : Bool) (dc dl : Nat) : (ade_starQ so dc dl).ne = 4 := by
  cases so <;> rfl

theorem ade_starQ_ends (so : Bool) (dc dl : Nat) {e : Nat} (he : e < 4) :
    (ade_starQ so dc dl).eso e = (if so then 0 else e + 1) ∧
    (ade_starQ so dc dl).esp e = (if so then e + 1 else 0) := by
  have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> cases so <;> exact ⟨rfl, rfl⟩

theorem ade_starQ_so (so : Bool) (dc dl v : Nat) (hv : v < 5) :
    (ade_starQ so dc dl).so v = (if v = 0 then so else !so) ∧
    (ade_starQ so dc dl).dim v = (if v = 0 then dc else dl) := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

section Star
variable {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c)

/-- Hypotheses of a star at `i` through the role `ρ`. -/
structure StarAt (s : Skeleton) (i : Nat) (ρ : Role) (ks js : Nat → Nat) : Prop where
  hi : i < s.nodes.length ∧ kindAt s i ≠ .so4
  hk : ∀ t < 4, ks t < s.edges.length ∧ (s.edges.getD (ks t) dE).half = true
  hend : ∀ t < 4,
    ((s.edges.getD (ks t) dE).a = i ∧ (s.edges.getD (ks t) dE).b = js t ∧
      roleOf (kindAt s (s.edges.getD (ks t) dE).a) (s.edges.getD (ks t) dE).ra = some ρ) ∨
    ((s.edges.getD (ks t) dE).b = i ∧ (s.edges.getD (ks t) dE).a = js t ∧
      roleOf (kindAt s (s.edges.getD (ks t) dE).b) (s.edges.getD (ks t) dE).rb = some ρ)
  hj : ∀ t < 4, js t < s.nodes.length ∧ kindAt s (js t) ≠ .so4
  hjinj : ∀ t < 4, ∀ t' < 4, js t = js t' → t = t'

/-- The facts at the leaf end of a star edge. -/
theorem star_leaf (D : RealData s fs c) {i : Nat} {ρ : Role} {ks js : Nat → Nat} (H : StarAt s i ρ ks js)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) {t : Nat} (ht : t < 4) :
    js t ≠ i ∧ ∃ σ, ((s.edges.getD (ks t) dE).a = js t →
        roleOf (kindAt s (s.edges.getD (ks t) dE).a) (s.edges.getD (ks t) dE).ra = some σ) ∧
      ((s.edges.getD (ks t) dE).b = js t →
        roleOf (kindAt s (s.edges.getD (ks t) dE).b) (s.edges.getD (ks t) dE).rb = some σ) ∧
      (ade_SD σ).isSome ∧ (ade_SD ρ).isSome ∧ roleSO σ = !roleSO ρ ∧ 2 ≤ roleDim σ ∧
      2 ≤ roleDim ρ ∧ (roleSO ρ = true → 3 ≤ roleDim ρ) := by
  obtain ⟨hk, hh⟩ := H.hk t ht
  have hbso : kindAt s (s.edges.getD (ks t) dE).b ≠ .so4 := by
    rcases H.hend t ht with ⟨_, hb, _⟩ | ⟨hb, _, _⟩
    · rw [hb]; exact (H.hj t ht).2
    · rw [hb]; exact H.hi.2
  obtain ⟨g, ⟨ρa, ha, ma⟩, ⟨ρb, hb, mb⟩⟩ := cov_edge_roles D hk hh hbso
  obtain ⟨sa, sb, hab⟩ := ade_edge_types D hfs hff hk hh hbso ha hb
  have hne : (s.edges.getD (ks t) dE).a ≠ (s.edges.getD (ks t) dE).b := fun h => g.1 (by rw [h])
  have la := g.2.1; have lb := g.2.2.1
  rw [len_gaugeOf] at la lb
  have da := ade_roleDim_ge (cov_adm hfs la) ma sa
  have db := ade_roleDim_ge (cov_adm hfs lb) mb sb
  have hij : js t ≠ i := by
    rcases H.hend t ht with ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩
    · intro h; apply hne; rw [e1, e2, h]
    · intro h; apply hne; rw [e1, e2, h]
  rcases H.hend t ht with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · rw [ha] at e3; cases e3
    refine ⟨hij, ρb, fun h => absurd (e1.symm.trans h) (Ne.symm hij), fun _ => hb, sb, sa, ?_,
      db.1, da.1, da.2⟩
    rw [hab]; cases roleSO ρb <;> rfl
  · rw [hb] at e3; cases e3
    refine ⟨hij, ρa, fun _ => ha, fun h => absurd (e1.symm.trans h) (Ne.symm hij), sa, sb, hab,
      da.1, db.1, db.2⟩

/-- The leaf roles of a star. -/
def LeafRoles (s : Skeleton) (ρ : Role) (ks js : Nat → Nat) (σ : Nat → Role) : Prop :=
  ∀ t < 4, ((s.edges.getD (ks t) dE).a = js t →
        roleOf (kindAt s (s.edges.getD (ks t) dE).a) (s.edges.getD (ks t) dE).ra = some (σ t)) ∧
      ((s.edges.getD (ks t) dE).b = js t →
        roleOf (kindAt s (s.edges.getD (ks t) dE).b) (s.edges.getD (ks t) dE).rb = some (σ t)) ∧
      (ade_SD (σ t)).isSome ∧ (ade_SD ρ).isSome ∧ roleSO (σ t) = !roleSO ρ ∧
      2 ≤ roleDim (σ t) ∧ 2 ≤ roleDim ρ ∧ (roleSO ρ = true → 3 ≤ roleDim ρ)

theorem leafRoles_exist (D : RealData s fs c) {i : Nat} {ρ : Role} {ks js : Nat → Nat}
    (H : StarAt s i ρ ks js) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) :
    ∃ σ, LeafRoles s ρ ks js σ := by
  have : ∀ t, ∃ σ : Role, t < 4 → ((s.edges.getD (ks t) dE).a = js t →
        roleOf (kindAt s (s.edges.getD (ks t) dE).a) (s.edges.getD (ks t) dE).ra = some σ) ∧
      ((s.edges.getD (ks t) dE).b = js t →
        roleOf (kindAt s (s.edges.getD (ks t) dE).b) (s.edges.getD (ks t) dE).rb = some σ) ∧
      (ade_SD σ).isSome ∧ (ade_SD ρ).isSome ∧ roleSO σ = !roleSO ρ ∧ 2 ≤ roleDim σ ∧
      2 ≤ roleDim ρ ∧ (roleSO ρ = true → 3 ≤ roleDim ρ) := by
    intro t
    by_cases ht : t < 4
    · obtain ⟨_, σ, hσ⟩ := star_leaf D H hfs hff ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨.g2F, fun h => absurd h ht⟩
  exact ⟨fun t => Classical.choose (this t), fun t ht => Classical.choose_spec (this t) ht⟩

theorem star_ne (D : RealData s fs c) {i : Nat} {ρ : Role} {ks js : Nat → Nat}
    (H : StarAt s i ρ ks js) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) {t : Nat}
    (ht : t < 4) : js t ≠ i := (star_leaf D H hfs hff ht).1

/-- The star placed on the skeleton. -/
def starSub {i : Nat} {ρ : Role} {ks js : Nat → Nat} (H : StarAt s i ρ ks js) (σ : Nat → Role)
    (hσ : LeafRoles s ρ ks js σ) (hne : ∀ t < 4, js t ≠ i) (so : Bool) (dc dl : Nat)
    (hso : roleSO ρ = so) (hdc : dc ≤ roleDim ρ) (hdl : ∀ t < 4, dl ≤ roleDim (σ t))
    (hwf : (ade_starQ so dc dl).WF) : AdeSub s (ade_starQ so dc dl) where
  nV := 5
  node v := if v = 0 then i else js (v - 1)
  virt _ := false
  sk := ks
  fwd e := if so then decide ((s.edges.getD (ks e) dE).a = i)
    else decide ((s.edges.getD (ks e) dE).a = js e)
  ρ v := if v = 0 then ρ else σ (v - 1)
  inc v := if v = 0 then 0 else v - 1
  wf := hwf
  bnd e he := by
    rw [ade_starQ_ne] at he
    obtain ⟨h1, h2⟩ := ade_starQ_ends so dc dl he
    rw [h1, h2]; cases so <;> simp <;> omega
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := by
    by_cases h : v = 0
    · simp only [h, if_true]; exact H.hi
    · simp only [h, if_false]; exact H.hj _ (by omega)
  sd v hv _ := by
    obtain ⟨hs, hd⟩ := ade_starQ_so so dc dl v hv
    rw [hs, hd]
    by_cases h : v = 0
    · simp only [h, if_true]
      exact ⟨(hσ 0 (by omega)).2.2.2.1, hso, hdc⟩
    · simp only [h, if_false]
      refine ⟨(hσ _ (by omega)).2.2.1, by rw [(hσ _ (by omega)).2.2.2.2.1, hso], hdl _ (by omega)⟩
  sk_lt e he _ := by
    rw [ade_starQ_ne] at he
    refine ⟨(H.hk e he).1, (H.hk e he).2, ?_⟩
    obtain ⟨h1, h2⟩ := ade_starQ_ends so dc dl he
    rw [h1, h2]
    have hn := hne e he
    obtain ⟨σa, σb, -⟩ := hσ e he
    unfold EdgeOK
    cases so
    · simp only [Bool.false_eq_true, if_false, Nat.add_sub_cancel, if_true,
        Nat.succ_ne_zero]
      rcases H.hend e he with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · rw [if_neg (by rw [e1]; simpa using Ne.symm hn)]
        exact ⟨e2, e1, σb e2, e3⟩
      · rw [if_pos (by simpa using e2)]
        exact ⟨e2, e1, σa e2, e3⟩
    · simp only [if_true, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
      rcases H.hend e he with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · rw [if_pos (by simpa using e1)]
        exact ⟨e1, e2, e3, σb e2⟩
      · rw [if_neg (by rw [e2]; simpa using hn)]
        exact ⟨e1, e2, e3, σa e2⟩
  sk_inj e he e' he' _ _ h := by
    rw [ade_starQ_ne] at he he'
    apply H.hjinj e he e' he'
    have hn := hne e he; have hn' := hne e' he'
    rcases H.hend e he with ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩ <;>
      rcases H.hend e' he' with ⟨a2, b2, -⟩ | ⟨a2, b2, -⟩ <;> rw [h] at a1 b1 <;> omega
  leaf_inj _ _ _ _ h := absurd h (by decide)
  inc_ok v hv _ := by
    have hv5 : v < 5 := hv
    refine ⟨?_, rfl, ?_⟩
    · rw [ade_starQ_ne]; split <;> omega
    · by_cases h : v = 0
      · rw [if_pos h]
        obtain ⟨h1, h2⟩ := ade_starQ_ends so dc dl (e := 0) (by omega)
        rw [h1, h2]; cases so <;> simp [h]
      · rw [if_neg h]
        obtain ⟨h1, h2⟩ := ade_starQ_ends so dc dl (e := v - 1) (by omega)
        rw [h1, h2]; cases so <;> simp <;> omega

/-- **The `D̃₄` star at every rank.** -/
theorem ade_star_witness (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) {i : Nat} {ρ : Role} {ks js : Nat → Nat} (H : StarAt s i ρ ks js)
    (hdim : roleSO ρ = true → 4 ≤ roleDim ρ) : HasHiggsWitness fs c := by
  obtain ⟨σ, hσ⟩ := leafRoles_exist D H hfs hff
  have hne := fun t (ht : t < 4) => star_ne D H hfs hff ht
  cases hso : roleSO ρ
  · exact (starSub H σ hσ hne false 2 1 hso (hσ 0 (by omega)).2.2.2.2.2.2.1
      (fun t ht => by have := (hσ t ht).2.2.2.2.2.1; omega) wD4u_wf).witness_noleaf D hfs hff hU
      (fun _ _ => rfl) wD4u
  · exact (starSub H σ hσ hne true 4 2 hso (hdim hso)
      (fun t ht => (hσ t ht).2.2.2.2.2.1) wD4o_wf).witness_noleaf D hfs hff hU
      (fun _ _ => rfl) wD4o

end Star

end N2.HU
