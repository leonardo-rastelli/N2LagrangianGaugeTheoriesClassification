import N2Classification.Higgsless.Affine.Split
import N2Classification.Higgsless.Classify.Res

/-!
# A search with completion checks (`cl_`)

`clRunN sp dn k`: the growth search `affStep` of `Affine/Enum.lean`, where after step `k` every
vertex of `dn[k]` (vertices whose edges are all placed by then) must pass the residual test
`clResOK` (the flavor-free test `resOK` and the large-rank bound `cl_res_large`).  On finite
shapes this keeps the search small: rooted at a leaf, each completed vertex fixes its next
neighbour up to a few choices.

`cl_run_complete`: the true configuration is found, provided it passes the tests (`clDnOK`: the
vertices of `dn[k]` are complete after step `k`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The residual test at a completed vertex. -/
def clResOK (K : Kind) (r : Nat) : Bool :=
  resOK K r && match K with
    | .fac (.C n) => decide (n < 11) || decide (r ≤ 1)
    | .fac (.B n) => decide (n < 11) || r == 0
    | .fac (.D n) => decide (n < 11) || r == 0
    | _ => true

section
variable (sp : AffSpec) (dn : List (List Nat))

def clChk (k : Nat) (st : AffSt) : Bool :=
  (dn.getD k []).all fun a => clResOK (aff_K st a) (budget (aff_K st a) - aff_pl sp st a)

def clStep (k : Nat) (st : AffSt) : List AffSt := (affStep sp k st).filter (clChk sp dn k)

def clRunN : Nat → List AffSt
  | 0 => [AffSt.empty]
  | k + 1 => (clRunN k).flatMap (clStep sp dn k)

def clRun : List AffSt := clRunN sp dn sp.m

/-- The vertices of `dn[k]` are complete after step `k`. -/
def clDnOK : Bool :=
  dn.length ≤ sp.m &&
  (List.range sp.m).all fun k => (dn.getD k []).all fun a =>
    decide (a < sp.m) && (sp.ord.take (k + 1)).contains a &&
    (sp.adj.getD a []).all fun e => ((sp.pe.take (k + 1)).drop 1).contains e &&
      (sp.ord.take (k + 1)).contains (sp.eE e).1 && (sp.ord.take (k + 1)).contains (sp.eE e).2

end

section
variable (sp : AffSpec)

/-- **One step of the search** (the inductive step of `aff_run_complete`). -/
theorem cl_step_mem (hsp : sp.okB = true) (xk : Nat → Kind) (xr : Nat → Rep × Rep)
    (hK : ∀ k < sp.m, xk (sp.ord.getD k 0) ∈ aff_kinds (sp.bnd.getD (sp.ord.getD k 0) 0))
    (hE : ∀ k < sp.m, k ≠ 0 →
      let e := sp.pe.getD k 0; let v := sp.ord.getD k 0; let p := sp.par.getD k 0
      let rv := if (sp.eE e).2 = v then (xr e).2 else (xr e).1
      let rp := if (sp.eE e).2 = v then (xr e).1 else (xr e).2
      rv ∈ aff_reps (xk v) ∧ rp ∈ aff_reps (xk p) ∧
      (if (sp.eE e).2 = v then aff_eok (xk p) rp (xk v) rv else aff_eok (xk v) rv (xk p) rp) = true)
    (hL : ∀ a < sp.m, aff_fl sp xk xr a ≤ budget (xk a))
    (hord : ∀ a ∈ sp.ord, a < sp.m)
    {k : Nat} (hk : k < sp.m) :
    affProj sp (k + 1) xk xr ∈ affStep sp k (affProj sp k xk xr) := by
  obtain ⟨l1, l2, l3, hnew, hpar, hnd, hinc⟩ := sp.ok_of hsp
  have hko : k < sp.ord.length := by omega
  have htk := aff_take_succ sp.ord 0 hko
  have hkK := hK k (by omega)
  have hvm : sp.ord.getD k 0 < sp.m := hord _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hko]; exact List.getElem_mem _)
  have hnk := hnew k (by omega)
  unfold affStep
  generalize hvd : sp.ord.getD k 0 = v at htk hkK hvm hnk ⊢
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true, List.mem_map]
    refine ⟨_, hkK, ?_⟩
    unfold affProj AffSt.setK
    simp only [AffSt.mk.injEq]
    constructor
    · funext a
      rw [htk]
      by_cases h : a = v
      · subst h; simp
      · simp [h]
    · funext e; simp
  · rw [if_neg hk0]
    have hP := hpar k (by omega) hk0
    have hEk := hE k (by omega) hk0
    have hkp : k < sp.pe.length := by omega
    have hpk1 : (sp.pe.take (k + 1)).drop 1 = (sp.pe.take k).drop 1 ++ [sp.pe.getD k 0] := by
      rw [aff_take_succ sp.pe 0 hkp, List.drop_append_of_le_length (by simp; omega)]
    have hpm : ∀ p, p ∈ sp.ord.take k → p < sp.m := fun p hp => hord _ (List.mem_of_mem_take hp)
    dsimp only at hEk
    rw [hvd] at hP hEk
    generalize sp.par.getD k 0 = p at hP hEk ⊢
    generalize sp.pe.getD k 0 = e at hP hEk hpk1 ⊢
    obtain ⟨hp, hpe, hends, hadj, hadjv⟩ := hP
    obtain ⟨r1, r2, r3⟩ := hEk
    have hpk : (affProj sp k xk xr).ks p = some (xk p) := by
      simp only [affProj, if_pos hp]
    have hpm' := hpm p hp
    have hv : v ≠ p := fun h => hnk (h ▸ hp)
    generalize hrv : (if (sp.eE e).2 = v then (xr e).2 else (xr e).1) = rv at r1 r2 r3
    generalize hrp : (if (sp.eE e).2 = v then (xr e).1 else (xr e).2) = rp at r1 r2 r3
    have hc : aff_fc sp xk xr e p = ell (xk p) rp * dim (xk v) rv ∧
        aff_fc sp xk xr e v = ell (xk v) rv * dim (xk p) rp := by
      unfold aff_fc; rw [← hrv, ← hrp]
      rcases hends with h | h <;> rw [h] <;> simp [hv, Ne.symm hv]
    have hload : aff_pl sp (affProj sp k xk xr) p + ell (xk p) rp * dim (xk v) rv ≤
        aff_fl sp xk xr p := by
      unfold aff_pl aff_fl
      apply aff_lsum_le_ins _ _ _ e _ (hnd _ hpm') hadj
      · intro e' _ _
        unfold aff_ca aff_fc affProj
        dsimp only
        split
        · rename_i ku kv r h1 h2 h3
          by_cases ha : (sp.eE e').1 ∈ sp.ord.take k <;> simp only [ha, if_true, if_false,
            reduceCtorEq, Option.some.injEq] at h1
          by_cases hb : (sp.eE e').2 ∈ sp.ord.take k <;> simp only [hb, if_true, if_false,
            reduceCtorEq, Option.some.injEq] at h2
          by_cases hc : e' ∈ (sp.pe.take k).drop 1 <;> simp only [hc, if_true, if_false,
            reduceCtorEq, Option.some.injEq] at h3
          subst h1 h2 h3
          exact Nat.le_refl _
        · exact Nat.zero_le _
      · unfold aff_ca affProj
        dsimp only
        split
        · rename_i h1 h2 h3
          simp only [hpe, if_false, reduceCtorEq] at h3
        · rfl
      · rw [hc.1]; exact Nat.le_refl _
    have hloadv : ell (xk v) rv * dim (xk p) rp ≤ aff_fl sp xk xr v := by
      unfold aff_fl
      rw [← hc.2]
      exact le_lsum_map (f := fun e => aff_fc sp xk xr e v) hadjv
    have hok : aff_ok sp e v (xk v) rv (xk p) rp (aff_pl sp (affProj sp k xk xr) p) = true := by
      unfold aff_ok
      simp only [r3, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_trans hload (hL _ hpm'), Nat.le_trans hloadv (hL _ hvm)⟩
    simp only [hpk, List.mem_flatMap, List.mem_filterMap]
    refine ⟨_, r2, _, ?_, _, r1, ?_⟩
    rotate_left
    rw [if_pos hok]
    congr 1
    unfold affProj AffSt.setK AffSt.setR
    simp only [AffSt.mk.injEq]
    constructor
    · funext a
      rw [htk]
      by_cases h : a = v
      · subst h; simp
      · simp [h]
    · funext e'
      rw [hpk1]
      by_cases h : e' = e
      · subst h
        simp only [if_true, List.mem_append, List.mem_singleton, or_true, Option.some.injEq]
        unfold aff_or; rw [← hrv, ← hrp]
        split <;> rfl
      · simp [h]
    · apply aff_kinds_mono hkK
      refine Nat.le_min.mpr ⟨(aff_kinds_mem hkK).1, ?_⟩
      have hpos : 0 < ell (xk p) rp := by unfold ell; split <;> omega
      refine Nat.le_trans (aff_lab_le_dim r1) ((Nat.le_div_iff_mul_le hpos).mpr ?_)
      have := Nat.le_trans hload (hL _ hpm')
      rw [Nat.mul_comm]; omega

theorem cl_proj_full {k : Nat} (xk : Nat → Kind) (xr : Nat → Rep × Rep) {a : Nat}
    (ha : a ∈ sp.ord.take k)
    (he : ∀ e ∈ sp.adj.getD a [], e ∈ (sp.pe.take k).drop 1 ∧ (sp.eE e).1 ∈ sp.ord.take k ∧
      (sp.eE e).2 ∈ sp.ord.take k) :
    aff_K (affProj sp k xk xr) a = xk a ∧ aff_pl sp (affProj sp k xk xr) a = aff_fl sp xk xr a := by
  refine ⟨by unfold aff_K affProj; simp [ha], ?_⟩
  unfold aff_pl aff_fl
  apply lsum_map_congr
  intro e hm
  obtain ⟨h1, h2, h3⟩ := he e hm
  unfold aff_ca aff_fc affProj
  simp only [if_pos h1, if_pos h2, if_pos h3]

theorem clDnOK_of {dn : List (List Nat)} (h : clDnOK sp dn = true) {k : Nat} (hk : k < sp.m)
    {a : Nat} (ha : a ∈ dn.getD k []) :
    a < sp.m ∧ a ∈ sp.ord.take (k + 1) ∧ ∀ e ∈ sp.adj.getD a [],
      e ∈ (sp.pe.take (k + 1)).drop 1 ∧ (sp.eE e).1 ∈ sp.ord.take (k + 1) ∧
      (sp.eE e).2 ∈ sp.ord.take (k + 1) := by
  unfold clDnOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    List.contains_eq_mem] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h.2 k hk a ha
  exact ⟨h1, h2, fun e he => ⟨(h4 e he).1.1, (h4 e he).1.2, (h4 e he).2⟩⟩

/-- **Completeness of the search with completion checks.** -/
theorem cl_run_complete (dn : List (List Nat)) (hsp : sp.okB = true) (hdn : clDnOK sp dn = true)
    (xk : Nat → Kind) (xr : Nat → Rep × Rep)
    (hK : ∀ k < sp.m, xk (sp.ord.getD k 0) ∈ aff_kinds (sp.bnd.getD (sp.ord.getD k 0) 0))
    (hE : ∀ k < sp.m, k ≠ 0 →
      let e := sp.pe.getD k 0; let v := sp.ord.getD k 0; let p := sp.par.getD k 0
      let rv := if (sp.eE e).2 = v then (xr e).2 else (xr e).1
      let rp := if (sp.eE e).2 = v then (xr e).1 else (xr e).2
      rv ∈ aff_reps (xk v) ∧ rp ∈ aff_reps (xk p) ∧
      (if (sp.eE e).2 = v then aff_eok (xk p) rp (xk v) rv else aff_eok (xk v) rv (xk p) rp) = true)
    (hL : ∀ a < sp.m, aff_fl sp xk xr a ≤ budget (xk a))
    (hord : ∀ a ∈ sp.ord, a < sp.m)
    (hRes : ∀ a < sp.m, clResOK (xk a) (budget (xk a) - aff_fl sp xk xr a) = true) :
    ∀ k ≤ sp.m, affProj sp k xk xr ∈ clRunN sp dn k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [clRunN, List.mem_singleton]
    unfold affProj AffSt.empty
    simp
  | succ k ih =>
    intro hk
    simp only [clRunN, List.mem_flatMap]
    refine ⟨_, ih (by omega), ?_⟩
    unfold clStep
    refine List.mem_filter.mpr ⟨cl_step_mem sp hsp xk xr hK hE hL hord (by omega), ?_⟩
    unfold clChk
    refine List.all_eq_true.mpr fun a ha => ?_
    obtain ⟨ham, hao, hae⟩ := clDnOK_of sp hdn (by omega) ha
    obtain ⟨e1, e2⟩ := cl_proj_full sp xk xr hao hae
    rw [e1, e2]
    exact hRes a ham

end

/-! ## Splitting the kernel check by the first vertex -/

def clRunFrom (sp : AffSpec) (dn : List (List Nat)) (k : Nat) : Nat → AffSt → List AffSt
  | 0, st => [st]
  | n + 1, st => (clRunFrom sp dn k n st).flatMap (clStep sp dn (k + n))

theorem cl_runN_split (sp : AffSpec) (dn : List (List Nat)) (k : Nat) :
    ∀ n, clRunN sp dn (k + n) = (clRunN sp dn k).flatMap (clRunFrom sp dn k n)
  | 0 => by simp [clRunFrom]
  | n + 1 => by
    rw [show k + (n + 1) = (k + n) + 1 by omega, clRunN, cl_runN_split sp dn k n, List.flatMap_assoc]
    rfl

/-- The first states of the search. -/
def clFirst (sp : AffSpec) (dn : List (List Nat)) : List AffSt := clStep sp dn 0 AffSt.empty

/-- A chunk of the check: from the first states `a, …, a + c − 1`. -/
def clChunk (sp : AffSpec) (dn : List (List Nat)) (f : AffSt → Bool) (n a c : Nat) : Bool :=
  (List.range' a c).all fun j => (clRunFrom sp dn 1 n ((clFirst sp dn).getD j AffSt.empty)).all f

theorem cl_all_split (sp : AffSpec) (dn : List (List Nat)) (f : AffSt → Bool) {n : Nat}
    (hm : sp.m = 1 + n)
    (H : ∀ j < (clFirst sp dn).length,
      (clRunFrom sp dn 1 n ((clFirst sp dn).getD j AffSt.empty)).all f = true) :
    (clRun sp dn).all f = true := by
  unfold clRun
  rw [hm, cl_runN_split sp dn 1 n]
  simp only [clRunN, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_flatMap,
    List.all_eq_true]
  intro st hst
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hst
  have := H j hj
  unfold clFirst at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  exact List.all_eq_true.mp this

theorem cl_chunk_of {sp : AffSpec} {dn : List (List Nat)} {f : AffSt → Bool} {n a c : Nat}
    (h : clChunk sp dn f n a c = true) {j : Nat} (h1 : a ≤ j) (h2 : j < a + c) :
    (clRunFrom sp dn 1 n ((clFirst sp dn).getD j AffSt.empty)).all f = true := by
  unfold clChunk at h
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩)

end N2.HU
