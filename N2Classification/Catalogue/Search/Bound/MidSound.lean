import N2Classification.Catalogue.Search.Bound.MidMat

/-!
# Soundness of the summary oracle `bnd_T` on `bnd_dom`

* `bnd_T_sound`: every tree of `Br` at a state of `bnd_dom` has its summary in `bnd_T`
  (`tab14`: `memo_sound`; low child of a generic parent: one step at the canonical state;
  generic child: `bnd_main`, the invariant with `n ≤ yp + 2`).
* `bnd_dom_closed`: `bnd_dom` is closed under children; `bnd_closed_gen`: so is every state of a
  generic kind (in particular the root states of label `≥ 11`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

theorem bnd_genE_some {st : St} {kp : Kind} {ra rb : Rep} (h : bnd_genE st = some (kp, ra, rb)) :
    st.up = [(rb, kp, ra)] ∧ st.root = false ∧ KAdm kp = true ∧ 11 ≤ minLabel kp ∧
      st.yp = minLabel kp ∧ ∃ hh : Bool, edgeOK kp st.k ra rb hh = true ∧ st.pc = cost st.k rb kp ra hh := by
  obtain ⟨k, pc, up, yp, root, strict⟩ := st
  unfold bnd_genE at h
  simp only at h ⊢
  match up, h with
  | [(rb', kp', ra')], h =>
    simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨hr, ha⟩, hg⟩, hy⟩, (⟨he, hp⟩ | ⟨he, hp⟩)⟩ := hc
      · exact ⟨rfl, hr, ha, hg, hy, true, he, hp⟩
      · exact ⟨rfl, hr, ha, hg, hy, false, he, hp⟩
    · simp at h

theorem bnd_genE_of {kp kc : Kind} {ra rb : Rep} {h : Bool} (s : Bool) (ha : KAdm kp = true)
    (hg : 11 ≤ minLabel kp) (he : edgeOK kp kc ra rb h = true) :
    bnd_genE ⟨kc, cost kc rb kp ra h, [(rb, kp, ra)], minLabel kp, false, s⟩ = some (kp, ra, rb) := by
  unfold bnd_genE
  simp only
  rw [if_pos]
  cases h <;> simp [ha, hg, he]

theorem bnd_st_eta {st : St} {kp : Kind} {ra rb : Rep} (h : bnd_genE st = some (kp, ra, rb)) :
    ∃ hh : Bool, edgeOK kp st.k ra rb hh = true ∧
      st = ⟨st.k, cost st.k rb kp ra hh, [(rb, kp, ra)], minLabel kp, false, st.strict⟩ := by
  obtain ⟨hup, hr, -, -, hy, hh, he, hp⟩ := bnd_genE_some h
  refine ⟨hh, he, ?_⟩
  obtain ⟨k, pc, up, yp, root, strict⟩ := st
  simp only at hup hr hy hp ⊢
  subst hup hr hy hp; rfl

/-- The low entry data from the kernel check (no tree needed). -/
theorem bnd_low_data {kp kc : Kind} {ra rb : Rep} {h : Bool}
    (hkp : KAdm kp = true) (hg : 11 ≤ minLabel kp) (he : edgeOK kp kc ra rb h = true)
    (hl : minLabel kc ≤ 10) (hpc : cost kc rb kp ra h ≤ budget kc) :
    closedAt tab14.dom (bnd_cst kc (cost kc rb kp ra h) rb (uspGe2 kp ra)) = true := by
  have hkc := (edgeOK_adm he).2
  obtain ⟨-, hbud⟩ := bnd_low_kind hkc hl
  have hdim := dim_ge_of_generic hkp (by omega) (edgeOK_dim he).1
  have hcost := bnd_cost_ge kc rb kp ra h
  have hpar : kp ∈ bnd_par :=
    List.mem_filter.mpr ⟨mem_kindsUpTo hkp (by omega), by simp; omega⟩
  have hchk := List.all_eq_true.mp bnd_low_chk kp hpar
  unfold bnd_chkP at hchk
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk kc (mem_kindsUpTo hkc hl))
    (ra, rb, h) (mem_edgeOpts he)
  simp only [hpc, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
  exact h2.1

theorem bnd_low_br {f : Nat} {kp kc : Kind} {ra rb : Rep} {h strict : Bool} {t : RT}
    (hg : 11 ≤ minLabel kp) (he : edgeOK kp kc ra rb h = true) (hl : minLabel kc ≤ 10)
    (hb : Br f ⟨kc, cost kc rb kp ra h, [(rb, kp, ra)], minLabel kp, false, strict⟩ t) :
    Br f (bnd_cst kc (cost kc rb kp ra h) rb (uspGe2 kp ra)) t := by
  have hkc := (edgeOK_adm he).2
  obtain ⟨hlabs, -⟩ := bnd_low_kind hkc hl
  have hne : kp ≠ .so4 := by intro e; subst e; simp [minLabel] at hg
  have h1 : (kp != .so4) = ((if uspGe2 kp ra then Kind.fac (.C 6) else .fac (.D 7)) != .so4) := by
    rw [show (kp != Kind.so4) = true from bne_iff_ne.mpr hne]
    cases uspGe2 kp ra <;> rfl
  have h2 : uspGe2 kp ra = uspGe2 (if uspGe2 kp ra then Kind.fac (.C 6) else .fac (.D 7)) .F := by
    cases uspGe2 kp ra <;> simp [uspGe2]
  refine br_congr (st := ⟨kc, cost kc rb kp ra h, [(rb, kp, ra)], minLabel kp, false, strict⟩)
    (st' := bnd_cst kc (cost kc rb kp ra h) rb (uspGe2 kp ra))
    rfl rfl rfl rfl (fun y hy => ?_) (fun u => ?_) hb
  · have := hlabs y hy; simp only [bnd_cst]; omega
  · simp only [bnd_cst, List.cons_append, List.nil_append]
    exact labelOf_cons_eq kc h1 h2 u

theorem bnd_closedAt_mono {d1 d2 : St → Bool} (hd : ∀ s, d1 s = true → d2 s = true) {st : St}
    (h : closedAt d1 st = true) : closedAt d2 st = true := by
  unfold closedAt at h ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · refine .inr fun y hy kc hkc e he => ?_
    rcases h y hy kc hkc e he with h | h
    · exact .inl h
    · exact .inr (hd _ h)

theorem bnd_closedAt_congr {d : St → Bool} {st st' : St} (hk : st.k = st'.k) (hpc : st.pc = st'.pc)
    (hr : st.root = false) (hr' : st'.root = false)
    (hy : ∀ y ∈ labsOf st.k, y < st.yp ∧ y < st'.yp) (h : closedAt d st = true) :
    closedAt d st' = true := by
  unfold closedAt at h ⊢
  rw [← hk, ← hpc]
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_filter] at h ⊢
  rcases h with h | h
  · exact .inl h
  · refine .inr fun y ⟨hy1, _⟩ kc hkc e he => ?_
    obtain ⟨a1, a2⟩ := hy y hy1
    have hl : labOK st y = true := by
      unfold labOK; simp only [hr, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, Bool.not_eq_true']; omega
    have hc : ∀ kc ra rb h, cst st y st.k kc ra rb h = cst st' y st.k kc ra rb h := by
      intro kc ra rb h
      simp only [cst, hr, hr', Bool.false_or]
      have e1 : (y != st.yp) = true := by simp; omega
      have e2 : (y != st'.yp) = true := by simp; omega
      rw [e1, e2]
    rw [← hc]; exact h y ⟨hy1, hl⟩ kc hkc e he

/-- Every state of a generic kind has all its child states in the domain. -/
theorem bnd_closed_gen {st : St} (ha : KAdm st.k = true) (hg : 11 ≤ minLabel st.k) :
    closedAt bnd_dom st = true := by
  obtain ⟨hlk, -, -⟩ := bnd_gen_kind ha hg
  unfold closedAt
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_filter]
  refine .inr fun y ⟨hy, _⟩ kc _ e he => .inr ?_
  have hym : y = minLabel st.k := by
    rcases bnd_labsOf st.k with h | h
    · have := h _ (labelOf_mem ha []).1
      rw [hlk] at this; omega
    · rw [h] at hy; simpa using hy
  have hed : edgeOK st.k kc e.1 e.2.1 e.2.2 = true := (List.mem_filter.mp he).2
  unfold bnd_dom
  simp only [Bool.or_eq_true]
  right
  simp only [cst]
  rw [hym, bnd_genE_of _ ha hg hed]; rfl

/-- **Closure of the domain.** -/
theorem bnd_dom_closed (st : St) (hd : bnd_dom st = true) : closedAt bnd_dom st = true := by
  unfold bnd_dom at hd
  simp only [Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · exact bnd_closedAt_mono (fun s h => by simp [bnd_dom, h]) (tab14_memo.clos st hd)
  · obtain ⟨⟨kp, ra, rb⟩, hE⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨hh, he, heq⟩ := bnd_st_eta hE
    obtain ⟨-, -, hkp, hg, -⟩ := bnd_genE_some hE
    have hkc := (edgeOK_adm he).2
    by_cases hl : minLabel st.k ≤ 10
    · by_cases hpc : st.pc ≤ budget st.k
      · rw [heq] at hpc
        have h1 := bnd_low_data hkp hg he hl hpc
        refine bnd_closedAt_mono (d1 := tab14.dom) (fun s h => by simp [bnd_dom, h]) ?_
        rw [heq]
        refine bnd_closedAt_congr (st := bnd_cst st.k (cost st.k rb kp ra hh) rb (uspGe2 kp ra))
          rfl rfl rfl rfl (fun y hy => ?_) h1
        have := (bnd_low_kind hkc hl).1 y hy
        simp only [bnd_cst]; omega
      · unfold closedAt
        simp [hkc, hpc]
    · exact bnd_closed_gen hkc (by omega)

/-- **Soundness of the oracle.** -/
theorem bnd_T_sound (f : Nat) (st : St) (t : RT) (hd : bnd_dom st = true) (hb : Br f st t) :
    smT st.root f t ∈ bnd_T st := by
  unfold bnd_T
  by_cases h14 : tab14.dom st = true
  · rw [if_pos h14]; exact memo_sound tab14_memo f st t h14 hb
  rw [if_neg h14]
  unfold bnd_dom at hd
  simp only [h14, Bool.false_or] at hd
  obtain ⟨⟨kp, ra, rb⟩, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [hE]
  simp only
  obtain ⟨hh, he, heq⟩ := bnd_st_eta hE
  obtain ⟨-, hr, hkp, hg, -⟩ := bnd_genE_some hE
  rw [hr]
  rw [heq] at hb
  by_cases hl : minLabel st.k ≤ 10
  · rw [if_pos hl]
    have hb' := bnd_low_br hg he hl hb
    have hpc : cost st.k rb kp ra hh ≤ budget st.k := by
      match f, t, hb with
      | _ + 1, .node _ _ _ _, hb =>
        obtain ⟨hk, -, -, -, hbud', -⟩ := hb
        simp only at hk hbud'; rw [hk] at hbud'; omega
    have hcl := bnd_low_data hkp hg he hl hpc
    have := bnd_memo_step tab14_memo f _ t hcl hb'
    have e : st.pc = cost st.k rb kp ra hh := by
      conv => lhs; rw [heq]
    rw [e]; exact this
  · rw [if_neg hl]
    obtain ⟨hinv, -⟩ := bnd_main f hkp hg he hb
    have hkc := (edgeOK_adm he).2
    obtain ⟨hlk, -, -⟩ := bnd_gen_kind hkc (by omega)
    have hy : (smT false f t).y = minLabel st.k := by
      match f, t, hb with
      | g + 1, t, hb =>
        rw [smT_y (Nat.succ_pos g)]
        exact bnd_br_y hb hlk
    have hyp : st.yp = minLabel kp := by rw [heq]
    rw [hyp]
    have hinvB := (bnd_inv_iff _ _ _).mpr hinv
    generalize smT false f t = s at *
    obtain ⟨hok, ⟨n, ⟨hn1, hn2⟩, hD, hP, -⟩ | ⟨hD, hP, -⟩⟩ := hinv
    · unfold bnd_pred
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      refine ⟨n, List.mem_range.mpr (by omega), ?_⟩
      have e : s = ⟨minLabel st.k, true, (n : Int) + 1, n⟩ := by
        obtain ⟨a, b, c, d⟩ := s
        simp only at hy hok hD hP; subst hy hok hD hP; rfl
      rw [← e, if_pos hinvB]
    · unfold bnd_pred
      apply List.mem_append_right
      have e : s = ⟨minLabel st.k, true, 4, 4⟩ := by
        obtain ⟨a, b, c, d⟩ := s
        simp only at hy hok hD hP; subst hy hok hD hP; rfl
      rw [← e, if_pos hinvB]; simp

end Search
end Catalogue
end N2
