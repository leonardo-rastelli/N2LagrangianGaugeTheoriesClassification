import N2Classification.Higgsless.Cover.Basic
import N2Classification.Higgsless.Cover.CycleComb
import N2Classification.Higgsless.Witness.Loop

/-!
# `HL_cycle_cover` (`cov_`)

* `cov_soUsp_witness`: every realisation of an `SO(2n+2) – USp(2n)` loop of length `2k ≥ 4`
  with uniform `SO(8)` colourings has a Higgs witness (`loop_witness`, placed by `SkPat`).
* the alternating `SO(6) – USp(4)` loops are realisations of the same loops, up to rotation.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem cov_soUsp_len (n k : Nat) (hk : 2 ≤ k) : (soUspLoop n k).edges.length = 2 * k := by
  simp [soUspLoop, show k ≠ 1 by omega]

theorem cov_soUsp_nlen (n k : Nat) : (soUspLoop n k).nodes.length = 2 * k := by
  simp [soUspLoop]

theorem cov_soUsp_edge (n : Nat) {k e : Nat} (hk : 2 ≤ k) (he : e < 2 * k) :
    (soUspLoop n k).edges.getD e dE =
      if e % 2 = 0 then ⟨e, (e + 1) % (2 * k), soRep n, .F, true⟩
      else ⟨e, (e + 1) % (2 * k), .F, soRep n, true⟩ := by
  simp [soUspLoop, show k ≠ 1 by omega, List.getD_eq_getElem?_getD, he]

theorem cov_soUsp_kind (n k i : Nat) (hi : i < 2 * k) :
    kindAt (soUspLoop n k) i = if i % 2 = 0 then (soNode n).k else .fac (.C n) := by
  rw [Catalogue.kindAt_eq, soUsp_node n k i hi]; split <;> rfl

theorem cov_soNode_role (n : Nat) (hn : 2 ≤ n) :
    roleOf (soNode n).k (soRep n) = some (.soV (2 * n + 2)) := by
  unfold soNode soRep
  by_cases h : n = 2
  · subst h; rfl
  · simp only [h, if_false]
    unfold roleOf
    split <;> simp_all <;> omega

theorem cov_soUsp_role (n k i : Nat) (hn : 2 ≤ n) (hi : i < 2 * k) (r : Rep)
    (hr : r = if i % 2 = 0 then soRep n else .F) :
    roleOf (kindAt (soUspLoop n k) i) r =
      some (if i % 2 = 0 then .soV (2 * n + 2) else .uspF n) := by
  rw [cov_soUsp_kind n k i hi, hr]
  by_cases h : i % 2 = 0
  · simp only [h, if_true]; exact cov_soNode_role n hn
  · simp only [h, if_false]; unfold roleOf; split <;> simp_all

theorem cov_soUsp_kind_ne (n k i : Nat) (hi : i < 2 * k) : kindAt (soUspLoop n k) i ≠ .so4 := by
  rw [cov_soUsp_kind n k i hi]; unfold soNode; split <;> (try split) <;> simp

theorem cov_succ_mod_par {k e : Nat} (hk : 1 ≤ k) (he : e < 2 * k) :
    (e + 1) % (2 * k) % 2 = 1 - e % 2 := by
  rw [parity_succ (by omega)]; omega

theorem cov_succ_mod_even {k e : Nat} (he : e < 2 * k) (h : e % 2 = 0) : (e + 1) % (2 * k) = e + 1 :=
  Nat.mod_eq_of_lt (by omega)

/-- The role at node `i` of the loop. -/
def cov_loopRole (n i : Nat) : Role := if i % 2 = 0 then .soV (2 * n + 2) else .uspF n

/-- Edge `e` of the loop: its ends, half, and the roles at both ends. -/
theorem cov_soUsp_edge_facts (n : Nat) {k e : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k) (he : e < 2 * k) :
    ((soUspLoop n k).edges.getD e dE).a = e ∧
    ((soUspLoop n k).edges.getD e dE).b = (e + 1) % (2 * k) ∧
    ((soUspLoop n k).edges.getD e dE).half = true ∧
    roleOf (kindAt (soUspLoop n k) e) ((soUspLoop n k).edges.getD e dE).ra =
      some (cov_loopRole n e) ∧
    roleOf (kindAt (soUspLoop n k) ((e + 1) % (2 * k))) ((soUspLoop n k).edges.getD e dE).rb =
      some (cov_loopRole n ((e + 1) % (2 * k))) := by
  have hx := cov_succ_mod_par (k := k) (by omega) he
  have hxl : (e + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
  rw [cov_soUsp_edge n hk he]
  by_cases h : e % 2 = 0
  · simp only [h, if_true]
    refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    · rw [cov_soUsp_role n k e hn he _ (by simp [h])]; simp [cov_loopRole, h]
    · rw [cov_soUsp_role n k _ hn hxl _ (by rw [hx, h]; simp)]; simp [cov_loopRole, hx, h]
  · simp only [h, if_false]
    refine ⟨by simp, by simp, by simp, ?_, ?_⟩
    · rw [cov_soUsp_role n k e hn he _ (by simp [h])]; simp [cov_loopRole, h]
    · rw [cov_soUsp_role n k _ hn hxl _ (by rw [hx]; simp; omega)]
      simp [cov_loopRole, hx]

/-- **A loop placed on a skeleton**: pattern node/edge `v ↦ τ v`, edge `τ e` joins `τ e` to
`τ (e + 1)` with the loop roles. -/
structure CovLoop (s : Skeleton) (n k : Nat) where
  τ : Nat → Nat
  hk : 2 ≤ k
  hn : 2 ≤ n
  nlt : ∀ v < 2 * k, τ v < s.nodes.length
  elt : ∀ v < 2 * k, τ v < s.edges.length
  inj : ∀ v < 2 * k, ∀ v' < 2 * k, τ v = τ v' → v = v'
  ea : ∀ e < 2 * k, (s.edges.getD (τ e) dE).a = τ e
  eb : ∀ e < 2 * k, (s.edges.getD (τ e) dE).b = τ ((e + 1) % (2 * k))
  eh : ∀ e < 2 * k, (s.edges.getD (τ e) dE).half = true
  era : ∀ e < 2 * k, roleOf (kindAt s (τ e)) (s.edges.getD (τ e) dE).ra = some (cov_loopRole n e)
  erb : ∀ e < 2 * k, roleOf (kindAt s (τ ((e + 1) % (2 * k)))) (s.edges.getD (τ e) dE).rb =
    some (cov_loopRole n ((e + 1) % (2 * k)))
  kind : ∀ v < 2 * k, kindAt s (τ v) ≠ .so4

/-- The loop as a pattern on the skeleton. -/
def CovLoop.pat {s : Skeleton} {n k : Nat} (L : CovLoop s n k) :
    SkPat s (loopQ k (2 * n + 2) (2 * n + 2 - 2)) where
  nV := 2 * k
  node := L.τ
  virt _ := false
  sk := L.τ
  fwd e := e % 2 == 0
  wf := loopQ_wf k _ _ (by omega)
  bnd e he := by
    rw [loopQ_ne] at he
    rw [loopQ_eso _ _ _ he, loopQ_esp _ _ _ he]
    unfold loopEdge; split
    · simp only; omega
    · exact ⟨Nat.mod_lt _ (by have := L.hk; omega), he⟩
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := ⟨L.nlt v hv, L.kind v hv⟩
  sk_lt e he _ := by
    rw [loopQ_ne] at he
    refine ⟨L.elt e he, L.eh e he, ?_⟩
    rw [loopQ_eso _ _ _ he, loopQ_esp _ _ _ he]
    unfold loopEdge
    by_cases h : e % 2 = 0
    · simp only [h, if_true, beq_self_eq_true]
      exact ⟨L.ea e he, by rw [L.eb e he, cov_succ_mod_even he h]⟩
    · simp only [h, if_false]
      have : (e % 2 == 0) = false := by simp [h]
      rw [this]
      exact ⟨L.eb e he, L.ea e he⟩
  sk_inj e he e' he' _ _ h := L.inj e (by simpa [loopQ_ne] using he) e' (by simpa [loopQ_ne] using he') h
  leaf_inj _ _ _ _ h := absurd h (by decide)

/-- **A placed uniform loop has a Higgs witness.** -/
theorem CovLoop.witness {s : Skeleton} {n k : Nat} (L : CovLoop s n k) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  have hk := L.hk
  have hn := L.hn
  have key : ∀ e < 2 * k, wAt (D.hyp (L.τ e)) (D.φ (L.τ ((e + 1) % (2 * k)))) =
      wAt (D.hyp (L.τ ((e + 1) % (2 * k)))) (D.φ (L.τ ((e + 1) % (2 * k)))) := by
    intro e he
    have hxl : (e + 1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hkb : kindAt s (s.edges.getD (L.τ e) dE).b ≠ .so4 := by
      rw [L.eb e he]; exact L.kind _ hxl
    have hxb : kindAt s (s.edges.getD (L.τ ((e + 1) % (2 * k))) dE).b ≠ .so4 := by
      rw [L.eb _ hxl]; exact L.kind _ (Nat.mod_lt _ (by omega))
    obtain ⟨g1, -, ρ1, hρ1, m1⟩ := cov_edge_roles D (L.elt e he) (L.eh e he) hkb
    obtain ⟨g2, ⟨ρ2, hρ2, m2⟩, -⟩ := cov_edge_roles D (L.elt _ hxl) (L.eh _ hxl) hxb
    rw [L.eb e he] at g1 hρ1 m1
    rw [L.ea _ hxl] at g2 hρ2 m2
    rw [L.erb e he] at hρ1; rw [L.era _ hxl] at hρ2
    cases hρ1; cases hρ2
    exact cov_same_w hU (D.φ_lt (L.nlt _ hxl))
      (D.mem_c_of_flat (D.hyp_mem_flat (L.elt e he) (L.eh e he)))
      (D.mem_c_of_flat (D.hyp_mem_flat (L.elt _ hxl) (L.eh _ hxl))) g1.2.2.2.2.1 g2.2.2.2.1 m1 m2
      (by unfold cov_loopRole; split <;> rfl)
  refine L.pat.ofWitness D hff (fun v => wAt (D.hyp (L.τ v)) (D.φ (L.τ v)))
    (fun _ _ h => absurd h (by simp [CovLoop.pat])) ?_ ?_
    (loop_witness k (2 * n + 2) (by omega) (by omega) (by omega))
  · intro e he _
    rw [loopQ_ne] at he
    show wAt (D.hyp (L.τ e)) (D.φ (L.τ ((loopQ k _ _).eso e))) =
        wAt (D.hyp (L.τ ((loopQ k _ _).eso e))) _ ∧
      wAt (D.hyp (L.τ e)) (D.φ (L.τ ((loopQ k _ _).esp e))) =
        wAt (D.hyp (L.τ ((loopQ k _ _).esp e))) _
    rw [loopQ_eso _ _ _ he, loopQ_esp _ _ _ he]
    unfold loopEdge
    by_cases h : e % 2 = 0
    · simp only [h, if_true, true_and]
      have := key e he; rw [cov_succ_mod_even he h] at this; exact this
    · simp only [h, if_false, and_true]; exact key e he
  · intro v hv _
    replace hv : v < 2 * k := hv
    show RoleModel _ (wAt (D.hyp (L.τ v)) (D.φ (L.τ v))) ((loopQ k _ _).so v) ((loopQ k _ _).dim v)
    have hkb : kindAt s (s.edges.getD (L.τ v) dE).b ≠ .so4 := by
      rw [L.eb v hv]; exact L.kind _ (Nat.mod_lt _ (by omega))
    obtain ⟨-, ⟨ρ, hρ, m⟩, -⟩ := cov_edge_roles D (L.elt v hv) (L.eh v hv) hkb
    rw [L.ea v hv] at hρ m; rw [L.era v hv] at hρ; cases hρ
    refine cov_role_model (cov_adm hfs (D.φ_lt (L.nlt v hv))) m ?_
    unfold cov_loopRole loopQ
    by_cases h : v % 2 = 0 <;> simp [h, cov_roleSD] <;> omega

/-- The `SO(2n+2) – USp(2n)` loop skeleton itself. -/
def cov_soUspLoopL (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k) : CovLoop (soUspLoop n k) n k where
  τ v := v
  hk := hk
  hn := hn
  nlt v hv := by rw [cov_soUsp_nlen]; exact hv
  elt v hv := by rw [cov_soUsp_len n k hk]; exact hv
  inj _ _ _ _ h := h
  ea e he := (cov_soUsp_edge_facts n hn hk he).1
  eb e he := (cov_soUsp_edge_facts n hn hk he).2.1
  eh e he := (cov_soUsp_edge_facts n hn hk he).2.2.1
  era e he := (cov_soUsp_edge_facts n hn hk he).2.2.2.1
  erb e he := (cov_soUsp_edge_facts n hn hk he).2.2.2.2
  kind v hv := cov_soUsp_kind_ne n k v hv

theorem cov_soUsp_witness {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes (soUspLoop n k) fs c) : HasHiggsWitness fs c :=
  (cov_soUspLoopL n k hn hk).witness hfs hff hU hR

/-! ## Alternating `SO(6) – USp(4)` loops -/

theorem cov_mod_succ (a m : Nat) : (a % m + 1) % m = (a + 1) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem cov_mod_shift (e sh m : Nat) : ((e + 1) % m + sh) % m = ((e + sh) % m + 1) % m := by
  rw [cov_mod_succ, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega

theorem cov_mix_shift_succ (e sh m : Nat) : ((e + sh) % m + 1) % m = (e + 1 + sh) % m := by
  rw [cov_mod_succ]; congr 1; omega

theorem cov_mE_a (x y : Bool) (i j : Nat) (h : Bool) : (mixEdge x y i j h).a = i := by
  cases x <;> cases y <;> rfl
theorem cov_mE_b (x y : Bool) (i j : Nat) (h : Bool) : (mixEdge x y i j h).b = j := by
  cases x <;> cases y <;> rfl
theorem cov_mE_h (x y : Bool) (i j : Nat) (hxy : ¬ (x = true ∧ y = true)) :
    (mixEdge x y i j true).half = true := by
  cases x <;> cases y <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hxy
theorem cov_mE_ra (y : Bool) (i j : Nat) (h : Bool) (hy : y = false) :
    (mixEdge true y i j h).ra = .L2 := by subst hy; rfl
theorem cov_mE_ra' (y : Bool) (i j : Nat) (h : Bool) (hy : y = true) :
    (mixEdge false y i j h).ra = .F := by subst hy; rfl
theorem cov_mE_rb (y : Bool) (i j : Nat) (h : Bool) (hy : y = false) :
    (mixEdge true y i j h).rb = .F := by subst hy; rfl
theorem cov_mE_rb' (y : Bool) (i j : Nat) (h : Bool) (hy : y = true) :
    (mixEdge false y i j h).rb = .L2 := by subst hy; rfl

/-- The alternating mixed loop, rotated by `sh` so that pattern node `0` is an `SU(4)`. -/
def cov_mixLoopL (w : List Bool) (sh : Nat) (h3 : 3 ≤ w.length) (hev : w.length % 2 = 0)
    (hτ : ∀ e, w.getD ((e + sh) % w.length) true = (e % 2 == 0)) :
    CovLoop (mixLoop w) 2 (w.length / 2) :=
  have hl : 2 * (w.length / 2) = w.length := by omega
  have hsp : ¬ (w.length = 2 ∧ w ≠ [true, true]) := by omega
  have hE : ∀ j < w.length, (mixLoop w).edges.getD j dE =
      mixEdge (w.getD j true) (w.getD ((j + 1) % w.length) true) j ((j + 1) % w.length) true :=
    fun j hj => by simp [mixLoop, hsp, List.getD_eq_getElem?_getD, hj]
  have hK : ∀ x < w.length, kindAt (mixLoop w) x =
      if w.getD x true then .fac (.A 3) else .fac (.C 2) := fun x hx => by
    rw [Catalogue.kindAt_eq, mix_node w x hx]; split <;> rfl
  have hlt : ∀ e, (e + sh) % w.length < w.length := fun _ => Nat.mod_lt _ (by omega)
  have hτ1 : ∀ e, w.getD (((e + sh) % w.length + 1) % w.length) true = ((e + 1) % 2 == 0) :=
    fun e => by rw [cov_mix_shift_succ]; exact hτ (e + 1)
  have hEe : ∀ e, (mixLoop w).edges.getD ((e + sh) % w.length) dE =
      mixEdge (e % 2 == 0) ((e + 1) % 2 == 0) ((e + sh) % w.length)
        (((e + sh) % w.length + 1) % w.length) true := fun e => by
    rw [hE _ (hlt e), hτ e, hτ1 e]
  have hrole : ∀ e x, w.getD x true = (e % 2 == 0) → x < w.length →
      ∀ r, r = (if e % 2 = 0 then Rep.L2 else Rep.F) →
      roleOf (kindAt (mixLoop w) x) r = some (cov_loopRole 2 e) := by
    intro e x hx hxl r hr
    rw [hK x hxl, hx, hr]
    by_cases h : e % 2 = 0 <;> simp [h, cov_loopRole] <;> (unfold roleOf; split <;> simp_all)
  have hpar : ∀ e, e % 2 = 0 ∨ (e % 2 = 1 ∧ (e + 1) % 2 = 0) := fun e => by omega
  { τ := fun v => (v + sh) % w.length
    hk := by omega
    hn := by omega
    nlt := fun v _ => by simp [mixLoop]; exact hlt v
    elt := fun v _ => by
      rw [show (mixLoop w).edges.length = w.length by simp [mixLoop, hsp]]; exact hlt v
    inj := fun v hv v' hv' h => by
      rw [hl] at hv hv'
      have hL : 0 < w.length := by omega
      have ht := Nat.mod_lt sh hL
      change (v + sh) % w.length = (v' + sh) % w.length at h
      rw [Nat.add_mod v, Nat.add_mod v', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] at h
      have r : ∀ x < w.length, (x + sh % w.length) % w.length =
          if x + sh % w.length < w.length then x + sh % w.length
          else x + sh % w.length - w.length := fun x hx => by
        split
        · exact Nat.mod_eq_of_lt ‹_›
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [r v hv, r v' hv'] at h
      split at h <;> split at h <;> omega
    ea := fun e _ => by rw [hEe, cov_mE_a]
    eb := fun e _ => by rw [hEe, hl, cov_mod_shift, cov_mE_b]
    eh := fun e _ => by
      rw [hEe, cov_mE_h]; intro ⟨h1, h2⟩; simp at h1 h2; omega
    era := fun e _ => by
      refine hrole e _ (hτ e) (hlt e) _ ?_
      rw [hEe]; rcases hpar e with h | ⟨h, h'⟩
      · have : (e + 1) % 2 = 1 := by omega
        rw [show (e % 2 == 0) = true by simp [h], cov_mE_ra _ _ _ _ (by simp [this]), if_pos h]
      · rw [show (e % 2 == 0) = false by simp [h], cov_mE_ra' _ _ _ _ (by simp [h']),
          if_neg (by omega)]
    erb := fun e he => by
      show roleOf (kindAt _ (((e + 1) % (2 * (w.length / 2)) + sh) % w.length)) _ =
        some (cov_loopRole 2 ((e + 1) % (2 * (w.length / 2))))
      rw [hl]
      have hx : ((e + 1) % w.length + sh) % w.length = ((e + sh) % w.length + 1) % w.length := by
        rw [cov_mod_shift]
      have hp : (e + 1) % w.length % 2 = (e + 1) % 2 := Nat.mod_mod_of_dvd _ (by omega)
      refine hrole _ _ ?_ (Nat.mod_lt _ (by omega)) _ ?_
      · rw [hx, hτ1, hp]
      · rw [hEe, hp]; rcases hpar e with h | ⟨h, h'⟩
        · have : (e + 1) % 2 = 1 := by omega
          rw [show (e % 2 == 0) = true by simp [h], cov_mE_rb _ _ _ _ (by simp [this]),
            if_neg (by omega)]
        · rw [show (e % 2 == 0) = false by simp [h], cov_mE_rb' _ _ _ _ (by simp [h']), if_pos h']
    kind := fun v _ => by rw [hK _ (hlt v)]; split <;> simp }

theorem cov_mix_sh {w : List Bool} (hm : MixOK w) (ht : NoTT w) (h3 : 3 ≤ w.length) :
    ∃ sh, ∀ e, w.getD ((e + sh) % w.length) true = (e % 2 == 0) := by
  have hev := cov_mix_even hm ht (by omega)
  have hp : ∀ x, x % w.length % 2 = x % 2 := fun x => Nat.mod_mod_of_dvd _ (by omega)
  cases h0 : w.getD 0 true
  · refine ⟨1, fun e => ?_⟩
    rw [cov_mix_par hm ht _ (Nat.mod_lt _ (by omega)), h0, hp]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have : (e + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (e + 1) % 2 = 0 := by omega
      simp [h, this]
  · refine ⟨0, fun e => ?_⟩
    rw [cov_mix_par hm ht _ (Nat.mod_lt _ (by omega)), h0, Nat.add_zero, hp]
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]

/-- **The double edge `SO(8) × USp(6)` is never `D4Uniform`** (its two half-hypers differ). -/
theorem cov_loop31_not_uniform {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes (soUspLoop 3 1) fs c) (hff : FlavorFree fs c) (hU : D4Uniform fs c) : False := by
  obtain ⟨φ, ψ, _, hK, hrange, R, Lc, hRe, hRr, hc, _, _⟩ := hR
  have he : (⟨0, 1, soRep 3, .F, false⟩ : Edge) ∈ (soUspLoop 3 1).edges := by simp [soUspLoop]
  have he' := he
  rw [← hRe] at he'
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp he'
  have hmem := edge_hypers_mem (fs := fs) (s := soUspLoop 3 1) hc hp
  have ka : kindAt (soUspLoop 3 1) 0 = .fac (.D 4) := by
    rw [Catalogue.kindAt_eq, soUsp_node 3 1 0 (by omega)]; rfl
  have kb : kindAt (soUspLoop 3 1) 1 = .fac (.C 3) := by
    rw [Catalogue.kindAt_eq, soUsp_node 3 1 1 (by omega)]; rfl
  rcases hRr p hp with ⟨h, hs, hh, _⟩ | ⟨h₁, h₂, hs, _, hh₁, hh₂, hE₁, hE₂⟩
  · have := hff.1 h (hmem h (by rw [hs]; exact List.mem_singleton_self _))
    rw [hh, hpe] at this; exact absurd this (by decide)
  · have hnd := edge_hypers_nodup hc hff.2 hp
    rw [hs] at hnd
    have hne : h₁ ≠ h₂ := by intro e; subst e; simp at hnd
    apply hne
    have m1 := hmem h₁ (by rw [hs]; simp)
    have m2 := hmem h₂ (by rw [hs]; simp)
    rw [hpe] at hE₁ hE₂
    obtain ⟨v1, hE₁⟩ := hE₁
    obtain ⟨v2, hE₂⟩ := hE₂
    simp only [kb] at hE₁ hE₂
    rw [if_neg (by decide)] at hE₁ hE₂
    obtain ⟨g1, ⟨ρa, hka, hra⟩, ⟨ρb, hkb, hrb⟩⟩ := hE₁
    obtain ⟨g2, ⟨ρa', hka', hra'⟩, ⟨ρb', hkb', hrb'⟩⟩ := hE₂
    try simp only at hka hkb hka' hkb' g1 g2 hra hrb hra' hrb'
    rw [ka] at hka hka'
    rw [hka] at hka'; cases hka'
    rw [hkb] at hkb'; cases hkb'
    have hφ0 : φ 0 < fs.length := by simpa [gaugeOf] using g1.2.1
    have hφ1 : φ 1 < fs.length := by simpa [gaugeOf] using g1.2.2.1
    have kOK0 := hK 0 (by simp [soUspLoop]) (φ 0) (by unfold nodeFacs; split <;> simp)
    have kOK1 := hK 1 (by simp [soUspLoop]) (φ 1) (by unfold nodeFacs; split <;> simp)
    rw [ka] at kOK0; rw [kb] at kOK1
    have f0 : fs.getD (φ 0) .G2 = .D 4 := by
      rcases kOK0.2 with h | ⟨h, _⟩
      · exact h
      · cases h
    have f1 : fs.getD (φ 1) .G2 = .C 3 := by
      rcases kOK1.2 with h | ⟨h, _⟩
      · exact h
      · cases h
    have wa : wAt h₁ (φ 0) = wAt h₂ (φ 0) := hU (φ 0) hφ0 f0 h₁ m1 h₂ m2 g1.2.2.2.1 g2.2.2.2.1
    have wb : wAt h₁ (φ 1) = wAt h₂ (φ 1) :=
      cov_role_uniq (by rw [f1]; decide) hrb hrb' (by
        have : ρb = .uspF 3 := by unfold roleOf at hkb; simp at hkb; exact hkb.symm
        subst this; rfl)
    refine shyper_eq v1 v2 (by rw [hh₁, hh₂]) fun x hx => ?_
    by_cases xa : x = φ 0
    · subst xa; exact wa
    by_cases xb : x = φ 1
    · subst xb; exact wb
    have t1 := g1.2.2.2.2.2 x hx xa xb
    have t2 := g2.2.2.2.2.2 x hx xa xb
    unfold TrivAt at t1 t2; rw [t1, t2]

end N2.HU
