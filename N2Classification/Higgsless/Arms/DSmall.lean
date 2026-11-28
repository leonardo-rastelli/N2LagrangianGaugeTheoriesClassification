import N2Classification.Higgsless.Arms.DSmallChk
import N2Classification.Higgsless.Arms.DLarge

/-!
# `D` shapes with all labels `≤ 21` (`armD_`)

For a `D`-shaped member with all clean labels `≤ 21`: its centre configuration `C.fork` is in
`armD_forks` (`armD_fork_mem`), and the long arm is a run of the path automaton from the state
`forkSt C.fork` at the centre (`Arms/SegRunG.lean`).

* A `D̃` detected at the centre is a placed `D̃₄` star (`armD_starG`); the flag after the first
  step means a left end at the centre (`armD_I1`: its two leaves, or a leaf and a `½□`), so a
  `D̃` detected later is placed (`ArmSeg.grun_dt`).
* Otherwise the run stays in the good states (`armD_closed_ok`) and is a walk of the check
  `armD_dfs_ok`: it enters the `USp(6) – SO(8)` plateau through a listed prefix, or the skeleton
  `armD_wsk` of the fork and the walk (isomorphic to the member, `armD_wsk_skmap`) has
  `n_h > n_v` or is isomorphic to a target of `armD_tgt` (**`armD_small`**).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem armC_leafRole {K : Kind} (hC : arm_isC K = true) : leafRole K = roleOf K .F := by
  rcases K with (m | m | m | m | _ | _ | _ | _ | _) | _ <;> simp [arm_isC] at hC
  rcases m with _ | _ | _ | m <;> rfl

theorem armC_ne_so4 {K : Kind} (hC : arm_isC K = true) : K ≠ .so4 := by
  intro h; rw [h] at hC; simp [arm_isC] at hC

theorem armSk_node {k : Nat} (K : Nat → Kind) (res : Nat → Nat) (rp : Nat → Rep × Rep) {a : Nat}
    (ha : a < k) : (armSk k K res rp).nodes.getD a dfltNode = ⟨K a, 0, res a⟩ := by
  unfold armSk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl

theorem armSk_edge {k : Nat} (K : Nat → Kind) (res : Nat → Nat) (rp : Nat → Rep × Rep) {e : Nat}
    (he : e < k - 1) : (armSk k K res rp).edges.getD e dE =
      (if K e = .so4 then ⟨e + 1, e, (rp e).2, (rp e).1, true⟩
        else ⟨e, e + 1, (rp e).1, (rp e).2, true⟩) := by
  unfold armSk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]; rfl

theorem armD_cov_sound {certs : List AffCert} {f : Fork} {P : Skeleton} {fs : List Factor}
    {c : List SHyper} (h : armD_cov certs f P = true) (hR : Realizes (armD_wsk f P) fs c) :
    (∃ T, Realizes T fs c ∧ clGT T = true) ∨ ∃ t ∈ armD_tgt, Realizes t fs c := by
  unfold armD_cov at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨cc, -, hlt, hsk⟩
  · exact Or.inl ⟨_, hR, h⟩
  · have hR' := N2.Catalogue.realizes_map (aff_skB_sound hsk) (aff_realizes_b2c2 hR)
    have hmem : armD_tgt.getD cc.1 ⟨[], []⟩ ∈ armD_tgt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem _
    exact Or.inr ⟨_, hmem, hR'⟩

namespace TreeCtx
variable {s : Skeleton} {r : Nat} (C : TreeCtx s (tri 1 1 r))

/-- The centre configuration of a member. -/
def fork : Fork := ⟨C.K 0, C.Rp 0 0, C.K 1, C.Rp 0 1, C.Rp 1 0, C.K 2, C.Rp 1 2⟩

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hR : Realizes s fs c)
  (hsurj : ∀ j < s.edges.length, ∃ e < (tri 1 1 r).edges.length, C.ks e = j)
include D hfs hff hb hR hsurj

omit hR in
/-- The centre is not an `so4` node. -/
theorem armD_K0_ne (hr : 1 ≤ r) : C.K 0 ≠ .so4 := by
  intro h4
  have eq := C.armD_node0 hb hsurj hr
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  have v0 := (C.view D hfs hff (hlen 0 (by omega)) (C.armD_ends0 hr (e := 0) (by omega))).1 h4
  have v1 := (C.view D hfs hff (hlen 1 (by omega)) (C.armD_ends0 hr (e := 1) (by omega))).1 h4
  rw [h4] at eq; simp only [budget] at eq; omega

/-- A leaf is a candidate of `armD_leafCands`. -/
theorem armD_leaf_cand (hr : 1 ≤ r) (hf : ffB s = true)
    (hlab : ∀ a < r + 3, aff_lab (C.K a) ≤ 21) {l : Nat} (hl : l = 1 ∨ l = 2) :
    (C.Rp (l - 1) 0, C.K l, C.Rp (l - 1) l) ∈ armD_leafCands (C.K 0) := by
  have he : l - 1 < (tri 1 1 r).edges.length := by rw [armD_len hr]; omega
  have hE := C.armD_endsL hr hl
  have hE' := C.gen_ends_symm hE
  have hv : C.vx l < s.nodes.length := C.vx_lt (by rw [armD_m]; omega)
  have eq := C.armD_nodeL hb hsurj hr hl
  rw [C.aff_cn he hE'] at eq
  have heok : aff_eok (C.K 0) (C.Rp (l - 1) 0) (C.K l) (C.Rp (l - 1) l) = true := by
    have := C.aff_eok_pat D hfs hff he
    rw [armD_pE hr (by omega)] at this
    rcases hl with rfl | rfl <;> exact this
  have hok : armD_leafOK (C.K 0) (C.Rp (l - 1) 0) (C.K l) (C.Rp (l - 1) l) = true := by
    unfold armD_leafOK
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hres : budget (C.K l) - ell (C.K l) (C.Rp (l - 1) l) * dim (C.K 0) (C.Rp (l - 1) 0) =
        C.gres l := by omega
    refine ⟨⟨⟨heok, by omega⟩, ?_⟩, ?_⟩
    · rw [hres]; exact arm_clResOK hfs hff hb hf hR hv
    · rw [hres]; exact arm_ff_res hfs hR hff hb _ hv
  unfold armD_leafCands
  simp only [List.mem_flatMap, List.mem_filterMap]
  exact ⟨C.Rp (l - 1) 0, (C.aff_edge_lab D hfs hff he hE).2.1, C.K l,
    aff_kinds_of (hlab l (by omega)) (C.aff_edge_lab D hfs hff he hE').1, C.Rp (l - 1) l,
    (C.aff_edge_lab D hfs hff he hE').2.1, by rw [if_pos hok]⟩

/-- **The centre configuration is a listed fork.** -/
theorem armD_fork_mem (hr : 1 ≤ r) (hf : ffB s = true)
    (hlab : ∀ a < r + 3, aff_lab (C.K a) ≤ 21) : C.fork ∈ armD_forks := by
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  have eq := C.armD_node0 hb hsurj hr
  rw [C.aff_cn (hlen 0 (by omega)) (C.armD_ends0 hr (e := 0) (by omega)),
    C.aff_cn (hlen 1 (by omega)) (C.armD_ends0 hr (e := 1) (by omega))] at eq
  have c1 := C.armD_leaf_cand D hfs hff hb hR hsurj hr hf hlab (l := 1) (Or.inl rfl)
  have c2 := C.armD_leaf_cand D hfs hff hb hR hsurj hr hf hlab (l := 2) (Or.inr rfl)
  simp only [Nat.reduceAdd, Nat.reduceSub] at eq c1 c2
  have hsum : ell (C.K 0) (C.Rp 0 0) * dim (C.K 1) (C.Rp 0 1) +
      ell (C.K 0) (C.Rp 1 0) * dim (C.K 2) (C.Rp 1 2) ≤ budget (C.K 0) := by omega
  unfold armD_forks
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨C.K 0, aff_kinds_of (hlab 0 (by omega))
    (C.aff_edge_lab D hfs hff (hlen 0 (by omega)) (C.armD_ends0 hr (e := 0) (by omega))).1,
    _, c1, _, c2, ?_⟩
  dsimp only
  rw [if_pos hsum]
  rfl

omit D hfs hff hR in
/-- The state at the centre: kind and budget. -/
theorem armD_fork_R (hr : 1 ≤ r) :
    (forkSt C.fork).R = C.gres 0 + C.Cn 2 0 := by
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  have eq := C.armD_node0 hb hsurj hr
  rw [C.aff_cn (hlen 0 (by omega)) (C.armD_ends0 hr (e := 0) (by omega)),
    C.aff_cn (hlen 1 (by omega)) (C.armD_ends0 hr (e := 1) (by omega))] at eq
  simp only [Nat.reduceAdd] at eq
  show budget (C.K 0) - ell (C.K 0) (C.Rp 0 0) * dim (C.K 1) (C.Rp 0 1) -
    ell (C.K 0) (C.Rp 1 0) * dim (C.K 2) (C.Rp 1 2) = _
  omega

omit hb hR hsurj in
/-- **A `USp` centre with a leaf `½□` and three `□` edges** is a placed `D̃₄` star. -/
def armD_starG (hr : 1 ≤ r) (h0 : C.K 0 ≠ .so4)
    (hG : ∀ e, e < 3 → C.K (e + 1) ≠ .so4 ∧ C.grl e 0 = roleOf (C.K 0) .F)
    (hl : leafRole (C.K 0) = roleOf (C.K 0) .F)
    (hok : clLeafOK (C.K 0) (C.gres 0) = true) : ArmDt C 0 :=
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  have hS : ∀ e, e < 3 → (∃ ρ, C.grl e 0 = some ρ) ∧ (∃ σ, C.grl e (e + 1) = some σ) :=
    fun e he => by
      obtain ⟨ρ, σ, r1, r2, -⟩ := C.gen_role_some D hfs hff (hlen e he) (C.armD_ends0 hr he) h0
        (hG e he).1
      exact ⟨⟨ρ, r1⟩, ⟨σ, r2⟩⟩
  have h0s : C.grl 0 0 = some ((C.grl 0 0).getD (.uspF 1)) := seg_some_getD (hS 0 (by omega)).1
  have hc : ∀ e, e < 3 → C.grl e 0 = some ((C.grl 0 0).getD (.uspF 1)) := fun e he => by
    rw [(hG e he).2, ← (hG 0 (by omega)).2]; exact h0s
  { p := fun v => if v = 1 then 1 else if v = 3 then 2 else if v = 4 then 3 else 0
    pe := fun e => if e = 0 then 0 else if e = 2 then 1 else 2
    virt := fun v => decide (v = 2)
    ρ := fun v => (if v = 1 then C.grl 0 1 else if v = 3 then C.grl 1 2
      else if v = 4 then C.grl 2 3 else C.grl 0 0).getD (.uspF 1)
    hM := rfl
    vv := fun v _ h => by simp only [decide_eq_true_eq] at h; exact Or.inl (by omega)
    v1 := fun _ _ => by decide
    vp := fun _ => rfl
    vp' := fun h => absurd h (by decide)
    hp := fun v hv => by rw [armD_m]; (repeat' split) <;> omega
    inj := fun v hv v' hv' h h' heq => by
      simp only [decide_eq_false_iff_not] at h h'
      revert heq; (repeat' split) <;> omega
    so4 := fun v hv h => by
      simp only [decide_eq_false_iff_not] at h
      rcases (show v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl
      · exact h0
      · exact (hG 0 (by omega)).1
      · exact (hG 1 (by omega)).1
      · exact (hG 2 (by omega)).1
    he := fun e he h1 h2 => by
      rcases fir_dt_ends 0 he with ⟨he4, hpE⟩ | ⟨he4, -⟩
      · rw [hpE] at h1 h2 ⊢
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
        · exact ⟨hlen 0 (by decide), C.gen_ends_symm (C.armD_ends0 hr (e := 0) (by decide)),
            seg_some_getD (hS 0 (by decide)).2, hc 0 (by decide)⟩
        · exact absurd h1 (by decide)
        · exact ⟨hlen 1 (by decide), C.gen_ends_symm (C.armD_ends0 hr (e := 1) (by decide)),
            seg_some_getD (hS 1 (by decide)).2, hc 1 (by decide)⟩
        · exact ⟨hlen 2 (by decide), C.gen_ends_symm (C.armD_ends0 hr (e := 2) (by decide)),
            seg_some_getD (hS 2 (by decide)).2, hc 2 (by decide)⟩
      · omega
    t0 := seg_leafRole_usp (by
      show leafRole (C.K 0) = some ((C.grl 0 0).getD (.uspF 1))
      rw [hl, ← (hG 0 (by omega)).2]; exact h0s)
    lf0 := fun _ => ⟨by
      show leafRole (C.K 0) = some ((C.grl 0 0).getD (.uspF 1))
      rw [hl, ← (hG 0 (by omega)).2]; exact h0s, hok⟩
    lfM := fun h => absurd h (by decide) }

omit D hfs hff hR in
/-- The facts read off the first transition from the centre. -/
theorem armD_first_facts (hr : 1 ≤ r) :
    (forkSt C.fork).R - ell (C.K 0) (C.Rp 2 0) * dim (C.K 3) (C.Rp 2 3) = C.gres 0 ∧
    ((forkSt C.fork).fl = true → arm_isC (C.K 0) = true ∧ C.Rp 0 0 = .F ∧ C.Rp 1 0 = .F ∧
      C.K 1 ≠ .so4 ∧ C.K 2 ≠ .so4) ∧
    (arm_nm (C.K 0) (forkSt C.fork).rl (C.Rp 2 0) = true →
      roleOf (C.K 0) (C.Rp 0 0) = roleOf (C.K 0) (C.Rp 2 0)) ∧
    ((forkSt C.fork).pso4 = false → C.K 1 ≠ .so4) := by
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  have hR0 := C.armD_fork_R hb hsurj hr
  have hc := C.aff_cn (hlen 2 (by omega)) (C.armD_ends0 hr (e := 2) (by omega))
  simp only [Nat.reduceAdd] at hc
  refine ⟨by rw [hR0, hc]; omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : (arm_isC (C.K 0) && C.Rp 0 0 == .F && C.Rp 1 0 == .F && !aff_isSo4 (C.K 1) &&
        !aff_isSo4 (C.K 2)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h'
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h'
    exact ⟨a1, a2, a3, fun h4 => by rw [h4] at a4; simp [aff_isSo4] at a4,
      fun h4 => by rw [h4] at a5; simp [aff_isSo4] at a5⟩
  · have h' : (roleOf (C.K 0) (C.Rp 0 0) == roleOf (C.K 0) (C.Rp 2 0)) = true := h
    simpa using h'
  · have h' : aff_isSo4 (C.K 1) = false := h
    intro h4; rw [h4] at h'; simp [aff_isSo4] at h'

omit D hfs hff hR in
/-- **The `D̃` flag after the first step** means a left end at the centre. -/
theorem armD_I1 (hr : 1 ≤ r) :
    (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) 0 ≠ none →
    ((C.armD_seg hb hsurj hr).run 0 (forkSt C.fork) 1).fl = true →
    (C.armD_seg hb hsurj hr).Inv (0 + 1) := by
  intro hn hfl
  have hlen : ∀ e, e < 3 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; omega
  obtain ⟨hres, f1, f2, f3⟩ := C.armD_first_facts hb hsurj hr
  obtain ⟨u, hu⟩ : ∃ u, (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) 0 = some u := by
    cases h : (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) 0
    · exact absurd h hn
    · exact ⟨_, rfl⟩
  rw [(C.armD_seg hb hsurj hr).run_of_nxt hu] at hfl
  have hu' : arm_next (forkSt C.fork) (C.Rp 2 0) (C.K 3) (C.Rp 2 3) = some u := hu
  have hav0 : ∀ i, (C.armD_seg hb hsurj hr).av i = dV i := fun i => rfl
  have hae0 : ∀ i, (C.armD_seg hb hsurj hr).ae i = i + 2 := fun i => rfl
  generalize C.armD_seg hb hsurj hr = T at hav0 hae0 ⊢
  dsimp only [arm_next] at hu'
  split at hu'
  · exact absurd hu' (by simp)
  injection hu' with hu'
  subst hu'
  have hK0 : (forkSt C.fork).K = C.K 0 := rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfl
  rw [hK0] at hfl
  have hE0 : C.Ends 0 1 (T.av 0) := by
    rw [hav0]; exact C.gen_ends_symm (C.armD_ends0 hr (e := 0) (by omega))
  have hE1 : C.Ends 1 2 (T.av 0) := by
    rw [hav0]; exact C.gen_ends_symm (C.armD_ends0 hr (e := 1) (by omega))
  have hout : ∀ l, l = 1 ∨ l = 2 → ∀ i, 0 ≤ i → i ≤ r → T.av i ≠ l := fun l hl i _ _ => by
    rw [hav0]; unfold dV; split <;> omega
  have hgl : ∀ e, C.grl e (T.av 0) = roleOf (C.K 0) (C.Rp e 0) := fun e => by rw [hav0]; rfl
  rcases hfl with ⟨⟨⟨⟨hfa, hnm⟩, hs4a⟩, hs4b⟩, hd4⟩ | hleaf
  · obtain ⟨a1, a2, a3, a4, a5⟩ := f1 hfa
    have hrole := f2 hnm
    refine ⟨0, by omega, ⟨1, 0, 2, 1, false, (fun h => by cases h), ⟨hlen 0 (by omega), hE0, a4, ?_⟩,
      (fun _ => ⟨hlen 1 (by omega), hE1, a5, ?_, by decide⟩), (fun h => by cases h),
      hout 1 (Or.inl rfl), (fun _ => hout 2 (Or.inr rfl)), ?_⟩, fun b h1 h2 => by omega, ?_, ?_⟩
    · rw [hgl, hae0, hgl]; exact hrole
    · rw [hgl, hae0, hgl, a3, ← a2]; exact hrole
    · intro ρ hρ
      rw [hae0, hgl, ← hrole, a2, ← armC_leafRole a1] at hρ
      exact seg_leafRole_usp hρ
    · intro b _ hb1
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · rw [hav0]; exact armC_ne_so4 a1
      · rw [hav0]; intro h4
        have : C.K 3 = .so4 := h4
        rw [this] at hs4b; simp [aff_isSo4] at hs4b
    · intro b _ hb1
      have hb0 : b = 0 := by omega
      subst hb0
      rw [hav0]; intro h4
      have : C.K 0 = .fac (.D 4) := h4
      rw [this] at a1; simp [arm_isC] at a1
  · unfold arm_leaf at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
    obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hok⟩, hnm⟩, -⟩, hp4⟩, hK4⟩ := hleaf
    rw [hK0] at hC hok hnm
    rw [hres] at hok
    have hrole := f2 hnm
    have a4 := f3 hp4
    refine ⟨0, by omega, ⟨1, 0, T.av 0, 0, true, (fun _ => rfl), ⟨hlen 0 (by omega), hE0, a4, ?_⟩,
      (fun h => by cases h), (fun _ => ⟨?_, ?_⟩), hout 1 (Or.inl rfl), (fun h => by cases h), ?_⟩,
      fun b h1 h2 => by omega, ?_, ?_⟩
    · rw [hgl, hae0, hgl]; exact hrole
    · rw [hae0, hgl, hav0, hF]; exact armC_leafRole hC
    · rw [hav0]; exact hok
    · intro ρ hρ
      rw [hae0, hgl, hF, ← armC_leafRole hC] at hρ
      exact seg_leafRole_usp hρ
    · intro b _ hb1
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · rw [hav0]; exact armC_ne_so4 hC
      · rw [hav0]; intro h4
        have : C.K 3 = .so4 := h4
        rw [this] at hK4; simp [aff_isSo4] at hK4
    · intro b _ hb1
      have hb0 : b = 0 := by omega
      subst hb0
      rw [hav0]; intro h4
      have : C.K 0 = .fac (.D 4) := h4
      rw [this] at hC; simp [arm_isC] at hC

omit hR in
/-- **A `D̃` detected at the centre** is a placed `D̃₄` star. -/
theorem armD_det0 (hr : 1 ≤ r) (hD : D.ResEq)
    (hdt : (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) 0 = none) : HasHiggsWitness fs c := by
  obtain ⟨hres, f1, f2, f3⟩ := C.armD_first_facts hb hsurj hr
  have hdt' : arm_next (forkSt C.fork) (C.Rp 2 0) (C.K 3) (C.Rp 2 3) = none := hdt
  dsimp only [arm_next] at hdt'
  split at hdt'
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hfl, hleaf⟩ := hc
    obtain ⟨a1, a2, a3, a4, a5⟩ := f1 hfl
    unfold arm_leaf at hleaf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hleaf
    obtain ⟨⟨⟨⟨⟨⟨-, hF⟩, hok⟩, -⟩, -⟩, -⟩, hK4⟩ := hleaf
    have hK0 : (forkSt C.fork).K = C.K 0 := rfl
    rw [hK0, hres] at hok
    have h3 : C.K 3 ≠ .so4 := fun h4 => by rw [h4] at hK4; simp [aff_isSo4] at hK4
    refine (C.armD_starG D hfs hff hr (armC_ne_so4 a1) (fun e he => ?_) (armC_leafRole a1)
      hok).witness' D hfs hff hD (fun v hv => ?_)
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
    · exact ⟨a4, by show roleOf (C.K 0) (C.Rp 0 0) = _; rw [a2]⟩
    · exact ⟨a5, by show roleOf (C.K 0) (C.Rp 1 0) = _; rw [a3]⟩
    · exact ⟨h3, by show roleOf (C.K 0) (C.Rp 2 0) = _; rw [hF]⟩
    · have hv0 : v = 0 := by omega
      subst hv0
      show C.K 0 ≠ _
      intro h4; rw [h4] at a1; simp [arm_isC] at a1
  · exact absurd hdt' (by simp)

omit hR in
/-- **The skeleton of the fork and the run is the member.** -/
theorem armD_wsk_skmap (hr : 1 ≤ r) :
    ∃ σ τ fl, N2.Catalogue.SkMap s (armD_wsk C.fork
      (armWSk ((C.armD_seg hb hsurj hr).pre 0 (forkSt C.fork) r)
        ((C.armD_seg hb hsurj hr).run 0 (forkSt C.fork) r))) σ τ fl := by
  have hlen : ∀ e, e < r + 2 → e < (tri 1 1 r).edges.length := fun e he => by
    rw [armD_len hr]; exact he
  have h0K : (forkSt C.fork).K = C.K ((C.armD_seg hb hsurj hr).av 0) := rfl
  have h0R : (forkSt C.fork).R = C.gres ((C.armD_seg hb hsurj hr).av 0) +
      C.Cn ((C.armD_seg hb hsurj hr).ae 0) ((C.armD_seg hb hsurj hr).av 0) :=
    C.armD_fork_R hb hsurj hr
  have hN : C.gres ((C.armD_seg hb hsurj hr).av r) +
      C.Cn ((C.armD_seg hb hsurj hr).ae (r - 1)) ((C.armD_seg hb hsurj hr).av r) =
      budget (C.K ((C.armD_seg hb hsurj hr).av r)) := by
    show C.gres (dV r) + C.Cn (r - 1 + 2) (dV r) = budget (C.K (dV r))
    rw [show r - 1 + 2 = r + 1 by omega]; exact C.armD_nodeN hb hsurj hr
  have hav0 : ∀ i, (C.armD_seg hb hsurj hr).av i = dV i := fun i => rfl
  have hae0 : ∀ i, (C.armD_seg hb hsurj hr).ae i = i + 2 := fun i => rfl
  generalize C.armD_seg hb hsurj hr = T at h0K h0R hN hav0 hae0 ⊢
  -- the path skeleton of the run
  have hP : armWSk (T.pre 0 (forkSt C.fork) r) (T.run 0 (forkSt C.fork) r) =
      armSk (r + 1) (fun a => C.K (dV a)) (fun a => C.gres (dV a))
        (fun e => (C.Rp (e + 2) (dV e), C.Rp (e + 2) (dV (e + 1)))) := by
    have hlet : ∀ a, a < r → (T.pre 0 (forkSt C.fork) r).getD a armLd =
        T.letter 0 (forkSt C.fork) a := fun a ha => by
      unfold ArmSeg.pre
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha]; rfl
    have hKr : ∀ a, (T.run 0 (forkSt C.fork) a).K = C.K (dV a) := fun a => by
      rw [T.run_K h0K a, Nat.zero_add, hav0]
    unfold armWSk
    rw [T.pre_len]
    unfold armSk
    congr 1
    · apply List.map_congr_left
      intro a ha
      have ha' := List.mem_range.mp ha
      dsimp only
      by_cases h : a < r
      · rw [if_pos h, if_pos h, hlet a h]
        obtain ⟨hres, -⟩ := T.gres' h0K h0R (t := a) (by omega)
        rw [Nat.zero_add, hav0, hav0, hae0] at hres
        show (⟨(T.run 0 (forkSt C.fork) a).K, 0, (T.run 0 (forkSt C.fork) a).R -
          ell (T.run 0 (forkSt C.fork) a).K (C.Rp (T.ae (0 + a)) (T.av (0 + a))) *
            dim (C.K (T.av (0 + a + 1))) (C.Rp (T.ae (0 + a)) (T.av (0 + a + 1)))⟩ : Node) = _
        rw [hKr, Nat.zero_add, hav0, hav0, hae0, hres]
      · have har : a = r := by omega
        subst har
        rw [if_neg h, if_neg h, hKr]
        have hs := (T.gstate h0K (a - 1) (by omega)).1
        rw [Nat.zero_add, show a - 1 + 1 = a by omega] at hs
        have hres : budget (C.K (T.av a)) - C.Cn (T.ae (a - 1)) (T.av a) = C.gres (dV a) := by
          rw [← hav0 a]; omega
        rw [hs, hres]
    · apply List.map_congr_left
      intro e he
      have he' := List.mem_range.mp he
      have her : e < r := by omega
      dsimp only
      simp only [if_pos her, hlet e her]
      show (if (T.run 0 (forkSt C.fork) e).K = Kind.so4 then
          (⟨e + 1, e, C.Rp (T.ae (0 + e)) (T.av (0 + e + 1)),
            C.Rp (T.ae (0 + e)) (T.av (0 + e)), true⟩ : Edge)
        else ⟨e, e + 1, C.Rp (T.ae (0 + e)) (T.av (0 + e)),
          C.Rp (T.ae (0 + e)) (T.av (0 + e + 1)), true⟩) = _
      rw [hKr, Nat.zero_add, hav0, hav0, hae0]
  rw [hP]
  have hK0n := C.armD_K0_ne D hfs hff hb hsurj hr
  generalize hPd : armSk (r + 1) (fun a => C.K (dV a)) (fun a => C.gres (dV a))
    (fun e => (C.Rp (e + 2) (dV e), C.Rp (e + 2) (dV (e + 1)))) = P'
  have hPn : ∀ a, a < r + 1 → P'.nodes.getD a dfltNode = ⟨C.K (dV a), 0, C.gres (dV a)⟩ :=
    fun a ha => by rw [← hPd]; exact armSk_node _ _ _ ha
  have hPe : ∀ e, e < r → P'.edges.getD e dE =
      (if C.K (dV e) = .so4 then ⟨e + 1, e, C.Rp (e + 2) (dV (e + 1)), C.Rp (e + 2) (dV e), true⟩
        else ⟨e, e + 1, C.Rp (e + 2) (dV e), C.Rp (e + 2) (dV (e + 1)), true⟩) :=
    fun e he => by rw [← hPd]; exact armSk_edge _ _ _ (by omega)
  have hPnl : P'.nodes.length = r + 1 := by rw [← hPd]; simp [armSk]
  have hPel : P'.edges.length = r := by rw [← hPd]; simp [armSk]
  have hnode : ∀ a, 3 ≤ a → a < r + 3 →
      (armD_wsk C.fork P').nodes.getD a dfltNode = ⟨C.K a, 0, C.gres a⟩ := by
    intro a h3 ha
    show ([P'.nodes.getD 0 dfltNode, _, _] ++ P'.nodes.drop 1).getD a dfltNode = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.getElem?_drop]
    simp only [List.length_cons, List.length_nil]
    rw [show 1 + (a - (0 + 1 + 1 + 1)) = a - 2 by omega, ← List.getD_eq_getElem?_getD,
      hPn (a - 2) (by omega), dV_pos (by omega), show a - 2 + 2 = a by omega]
  have hedge : ∀ i, i < r → (armD_wsk C.fork P').edges.getD (i + 2) dE =
      (if C.K (dV i) = .so4 then
        ⟨i + 3, dV i, C.Rp (i + 2) (dV (i + 1)), C.Rp (i + 2) (dV i), true⟩
        else ⟨dV i, i + 3, C.Rp (i + 2) (dV i), C.Rp (i + 2) (dV (i + 1)), true⟩) := by
    intro i hi
    show ([(⟨0, 1, _, _, true⟩ : Edge), ⟨0, 2, _, _, true⟩] ++ P'.edges.map _).getD (i + 2) dE = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_map]
    simp only [List.length_cons, List.length_nil]
    rw [show i + 2 - (0 + 1 + 1) = i by omega, List.getElem?_eq_getElem (by omega)]
    have := hPe i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    simp only [Option.map_some, Option.getD_some]
    rw [this]
    have hd : (if i = 0 then 0 else i + 2) = dV i := rfl
    by_cases h4 : C.K (dV i) = .so4
    · rw [if_pos h4, if_pos h4]
      show (⟨if i + 1 = 0 then 0 else i + 1 + 2, if i = 0 then 0 else i + 2, _, _, _⟩ : Edge) = _
      rw [if_neg (show ¬ (i + 1 = 0) by omega), hd]
    · rw [if_neg h4, if_neg h4]
      show (⟨if i = 0 then 0 else i + 2, if i + 1 = 0 then 0 else i + 1 + 2, _, _, _⟩ : Edge) = _
      rw [if_neg (show ¬ (i + 1 = 0) by omega), hd]
  have hKall : ∀ a, a < r + 3 → kindAt (armD_wsk C.fork P') a = C.K a := by
    intro a ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | h3
    · show (P'.nodes.getD 0 dfltNode).k = C.K 0
      rw [hPn 0 (by omega)]; rfl
    · rfl
    · rfl
    · show ((armD_wsk C.fork P').nodes.getD a dfltNode).k = _
      rw [hnode a h3 ha]
  refine C.armD_skmap_to D hfs hff hr hsurj _ ?_ hKall ?_ ?_ ?_ ?_
  · show ([P'.nodes.getD 0 dfltNode, _, _] ++ P'.nodes.drop 1).length = r + 3
    simp [hPnl]
  · intro a ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | h3
    · show (P'.nodes.getD 0 dfltNode).residual = C.gres 0
      rw [hPn 0 (by omega)]; rfl
    · have eq := C.armD_nodeL hb hsurj hr (l := 1) (Or.inl rfl)
      rw [C.aff_cn (hlen 0 (by omega)) (C.gen_ends_symm (C.armD_ends0 hr (e := 0) (by omega)))] at eq
      simp only [Nat.reduceAdd] at eq
      show budget (C.K 1) - ell (C.K 1) (C.Rp 0 1) * dim (C.K 0) (C.Rp 0 0) = C.gres 1
      omega
    · have eq := C.armD_nodeL hb hsurj hr (l := 2) (Or.inr rfl)
      rw [C.aff_cn (hlen 1 (by omega)) (C.gen_ends_symm (C.armD_ends0 hr (e := 1) (by omega)))] at eq
      simp only [Nat.reduceAdd] at eq
      show budget (C.K 2) - ell (C.K 2) (C.Rp 1 2) * dim (C.K 0) (C.Rp 1 0) = C.gres 2
      omega
    · rw [hnode a h3 ha]
  · show ([(⟨0, 1, _, _, true⟩ : Edge), ⟨0, 2, _, _, true⟩] ++ P'.edges.map _).length = r + 2
    simp [hPel]
  · intro e he
    rcases (show e = 0 ∨ e = 1 ∨ 2 ≤ e by omega) with rfl | rfl | h2
    · exact Or.inl rfl
    · exact Or.inl rfl
    · have := hedge (e - 2) (by omega)
      rw [show e - 2 + 2 = e by omega, show e - 2 + 3 = e + 1 by omega,
        show e - 2 + 1 = e - 1 by omega] at this
      have hd := dLo_dV (e - 2)
      rw [show e - 2 + 2 = e by omega] at hd
      have hd1 : dV (e - 1) = e + 1 := by rw [dV_pos (by omega)]; omega
      rw [this, ← hd, hd1]
      by_cases h4 : C.K (dLo e) = .so4
      · right; rw [if_pos h4]
      · left; rw [if_neg h4]
  · intro e he
    rcases (show e = 0 ∨ e = 1 ∨ 2 ≤ e by omega) with rfl | rfl | h2
    · show kindAt _ 0 ≠ .so4
      rw [hKall 0 (by omega)]; exact hK0n
    · show kindAt _ 0 ≠ .so4
      rw [hKall 0 (by omega)]; exact hK0n
    · have := hedge (e - 2) (by omega)
      rw [show e - 2 + 2 = e by omega, show e - 2 + 3 = e + 1 by omega] at this
      have hd := dLo_dV (e - 2)
      rw [show e - 2 + 2 = e by omega] at hd
      rw [this, ← hd]
      by_cases h4 : C.K (dLo e) = .so4
      · rw [if_pos h4]
        show kindAt _ (e + 1) ≠ .so4
        rw [hKall _ (by omega)]
        intro h5
        have := C.aff_no_so4_so4 D hfs hff (hlen e he)
        rw [armD_pE hr he] at this
        exact this ⟨h4, h5⟩
      · rw [if_neg h4]
        show kindAt _ (dLo e) ≠ .so4
        rw [hKall _ (by unfold dLo; split <;> omega)]; exact h4

/-- **`D` shapes with all labels `≤ 21`**: a Higgs witness, or the run from the centre enters
the plateau through a listed prefix, or the member has `n_h > n_v` or realises a target. -/
theorem armD_small (hr : 1 ≤ r) (hf : ffB s = true) (hD : D.ResEq)
    (hlab : ∀ a < r + 3, aff_lab (C.K a) ≤ 21) :
    HasHiggsWitness fs c ∨
    ((∀ t, t < r → (C.armD_seg hb hsurj hr).nxt 0 (forkSt C.fork) t ≠ none) ∧
      ∃ t, t ≤ r ∧ armIsPlat ((C.armD_seg hb hsurj hr).run 0 (forkSt C.fork) t) = true ∧
        armD_pref.contains ((C.armD_seg hb hsurj hr).pre 0 (forkSt C.fork) t) = true) ∨
    ((∃ T, Realizes T fs c ∧ clGT T = true) ∨ ∃ t ∈ armD_tgt, Realizes t fs c) := by
  have hmem := C.armD_fork_mem D hfs hff hb hR hsurj hr hf hlab
  obtain ⟨σ, τ, fl, hmap⟩ := C.armD_wsk_skmap D hfs hff hb hsurj hr
  have hI1 := C.armD_I1 hb hsurj hr
  have hdet := C.armD_det0 D hfs hff hb hsurj hr hD
  have h0K : (forkSt C.fork).K = C.K ((C.armD_seg hb hsurj hr).av 0) := rfl
  have h0R : (forkSt C.fork).R = C.gres ((C.armD_seg hb hsurj hr).av 0) +
      C.Cn ((C.armD_seg hb hsurj hr).ae 0) ((C.armD_seg hb hsurj hr).av 0) :=
    C.armD_fork_R hb hsurj hr
  have hN : C.gres ((C.armD_seg hb hsurj hr).av r) +
      C.Cn ((C.armD_seg hb hsurj hr).ae (r - 1)) ((C.armD_seg hb hsurj hr).av r) =
      budget (C.K ((C.armD_seg hb hsurj hr).av r)) := by
    show C.gres (dV r) + C.Cn (r - 1 + 2) (dV r) = budget (C.K (dV r))
    rw [show r - 1 + 2 = r + 1 by omega]; exact C.armD_nodeN hb hsurj hr
  have hlab' : ∀ a, 0 < a → a ≤ r → aff_lab (C.K ((C.armD_seg hb hsurj hr).av a)) ≤ 21 :=
    fun a h1 h2 => by
      show aff_lab (C.K (dV a)) ≤ 21
      rw [dV_pos h1]; exact hlab _ (by omega)
  generalize C.armD_seg hb hsurj hr = T at hmap hI1 hdet h0K h0R hN hlab' ⊢
  by_cases hd0 : T.nxt 0 (forkSt C.fork) 0 = none
  · exact Or.inl (hdet hd0)
  by_cases hdt : ∃ t, 0 + t + 1 < r ∧ T.nxt 0 (forkSt C.fork) (t + 1) = none
  · left
    obtain ⟨t0, ht0, h0⟩ := hdt
    obtain ⟨t, -, ⟨ht, hdt'⟩, hmin⟩ := armD_first
      (P := fun t => 0 + t + 1 < r ∧ T.nxt 0 (forkSt C.fork) (t + 1) = none) t0 ⟨ht0, h0⟩
    refine T.grun_dt h0K h0R D hfs hff hI1 hD ht (fun u hu => ?_) hdt'
    rcases u with _ | u
    · exact hd0
    · exact fun hn' => hmin u (by omega) ⟨by omega, hn'⟩
  have hno : ∀ t, 0 + t < r → T.nxt 0 (forkSt C.fork) t ≠ none := by
    intro t ht
    rcases t with _ | t
    · exact hd0
    · exact fun hn' => hdt ⟨t, by omega, hn'⟩
  right
  have h0reach : forkSt C.fork ∈ armD_reach := by
    have := List.all_eq_true.mp armD_start_ok _ hmem
    simpa using this
  have hgood := T.grun_good (by omega) h0K h0R D hfs hff hb hf hR hlab' hN hno armD_closed_ok
    h0reach
  have hdfs : armDfs (armD_good.contains ·) armIsPlat armD_pref (armD_cov armD_ct C.fork)
      armD_fuel [] (forkSt C.fork) = true := by
    have := List.all_eq_true.mp armD_dfs_ok _ hmem
    have hg0 := hgood 0 (by omega)
    have h0' : T.run 0 (forkSt C.fork) 0 = forkSt C.fork := rfl
    rw [h0'] at hg0
    rw [hg0] at this
    simpa using this
  rcases T.grun_dfs (by omega) h0K h0R D hfs hff hb hf hR hlab' hN hno hdfs
    (fun t ht => hgood t ht) with ⟨t, ht, hp, hpre⟩ | hcov
  · exact Or.inl ⟨fun t ht => hno t (by omega), t, by omega, hp, hpre⟩
  · right
    rw [show r - 0 = r by omega] at hcov
    exact armD_cov_sound hcov (N2.Catalogue.realizes_map hmap hR)

end TreeCtx

end N2.HU
