import N2Classification.Catalogue.Search.Bound.Edge
import N2Classification.Catalogue.Search.Bound.Root
import N2Classification.Catalogue.Search.Bound.LowChk

/-!
# Root labels `≥ 43`: every search tree is ADE

* **`bnd_main`**: every subtree hanging from a generic vertex of label `≥ 11` satisfies the
  invariant `bnd_invP` (`Bound/Defs.lean`): it is of finite type, of type `A(n)` (with
  `E ≤ ε(parent, n)`) or `D` (with `E ≤ 8`). Child label `≤ 10`: the kernel check
  `bnd_low_chk` on the canonical entry states (`br_congr`, `bnd_memo_step` over `tab14`); child
  label `≥ 11`: the edge bounds `bnd_edge_gen` and `bnd_node`.
* **`bnd_adeT`**: a tree of `Br` at a root of label `M ≥ 43` passes the ADE test (`bnd_root`).
* **`p6_large`**: `P6FinAt M` for all `M ≥ 43`.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

theorem bnd_labsOf (k : Kind) : (∀ y ∈ labsOf k, y ≤ 4) ∨ labsOf k = [minLabel k] := by
  unfold labsOf; split <;> simp

theorem bnd_low_kind {k : Kind} (ha : KAdm k = true) (hl : minLabel k ≤ 10) :
    (∀ y ∈ labsOf k, y ≤ 10) ∧ budget k ≤ 40 := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases bnd_labsOf k with h | h
    · have := h y hy; omega
    · rw [h] at hy; simp at hy; omega
  · match k, ha with
    | .fac (.A n), _ => simp only [minLabel] at hl; simp only [budget]; split at hl <;> omega
    | .fac (.B n), _ => simp only [minLabel] at hl; simp only [budget]; omega
    | .fac (.C n), _ => simp only [minLabel] at hl; simp only [budget]; split at hl <;> omega
    | .fac (.D n), _ => simp only [minLabel] at hl; simp only [budget]; omega
    | .fac .G2, _ => decide
    | .so4, _ => decide

theorem bnd_gen_kind {k : Kind} (ha : KAdm k = true) (hg : 11 ≤ minLabel k) :
    (∀ u, labelOf k u = minLabel k) ∧ bnd_ty k < 3 ∧
      budget k = (if bnd_ty k = 2 then 2 * minLabel k + 4 else 4 * minLabel k) := by
  refine ⟨fun u => ?_, ?_⟩
  · have hm := (labelOf_mem ha u).1
    rcases bnd_labsOf k with h | h
    · have := h _ hm; have := (labelOf_mem ha u).2; omega
    · rw [h] at hm; simpa using hm
  · match k, ha with
    | .fac (.A n), _ =>
      simp only [minLabel] at hg ⊢; split at hg
      · omega
      · rename_i e; simp [bnd_ty, budget, e] <;> omega
    | .fac (.B n), _ => simp only [minLabel] at hg ⊢; simp [bnd_ty, budget] <;> omega
    | .fac (.C n), _ =>
      simp only [minLabel] at hg ⊢; split at hg
      · omega
      · rename_i e; simp [bnd_ty, budget, e] <;> omega
    | .fac (.D n), _ => simp only [minLabel] at hg ⊢; simp [bnd_ty, budget] <;> omega
    | .fac .G2, _ => simp [minLabel] at hg
    | .so4, _ => simp [minLabel] at hg

theorem bnd_br_y {f : Nat} {st : St} {t : RT} {r : Nat} (hb : Br f st t)
    (hl : ∀ u, labelOf st.k u = r) : t.y = r := by
  match f, t, hb with
  | _ + 1, .node k y res ch, hb =>
    obtain ⟨hk, -, hy, -⟩ := hb
    show y = r
    rw [hy, hk]; exact hl _

theorem bnd_lsum2 {α : Type} {a g : α → Nat} :
    ∀ {l : List α}, (∀ c ∈ l, 2 * a c ≤ g c) → 2 * lsum (l.map a) ≤ lsum (l.map g)
  | [], _ => by simp [lsum]
  | c :: l, h => by
    have := h c (by simp)
    have := bnd_lsum2 (l := l) (fun d hd => h d (by simp [hd]))
    simp only [List.map_cons, lsum]; omega

theorem bnd_lsum3 {α : Type} {a g : α → Nat} :
    ∀ {l : List α}, (∀ c ∈ l, a c + 2 ≤ g c) → lsum (l.map a) + 2 * l.length ≤ lsum (l.map g)
  | [], _ => by simp [lsum]
  | c :: l, h => by
    have := h c (by simp)
    have := bnd_lsum3 (l := l) (fun d hd => h d (by simp [hd]))
    simp only [List.map_cons, lsum, List.length_cons]; omega

theorem bnd_cost_ge (kc : Kind) (rb : Rep) (kp : Kind) (ra : Rep) (h : Bool) :
    dim kp ra ≤ cost kc rb kp ra h := by
  unfold cost
  have := ell_pos kc rb
  have h1 : 1 ≤ (if h = true then 1 else 2) * ell kc rb :=
    Nat.mul_pos (by split <;> omega) this
  have := Nat.mul_le_mul_right (dim kp ra) h1
  omega

/-- **The low part**: child label `≤ 10` below a generic parent. -/
theorem bnd_low {f : Nat} {kp kc : Kind} {ra rb : Rep} {h strict : Bool} {t : RT}
    (hkp : KAdm kp = true) (hg : 11 ≤ minLabel kp) (he : edgeOK kp kc ra rb h = true)
    (hl : minLabel kc ≤ 10)
    (hb : Br f ⟨kc, cost kc rb kp ra h, [(rb, kp, ra)], minLabel kp, false, strict⟩ t) :
    bnd_invP kp (minLabel kp) (smT false f t) := by
  have hkc := (edgeOK_adm he).2
  obtain ⟨hlabs, hbud⟩ := bnd_low_kind hkc hl
  have hpc : cost kc rb kp ra h ≤ budget kc := by
    match f, t, hb with
    | _ + 1, .node _ _ _ _, hb =>
      obtain ⟨hk, -, -, -, hbud', -⟩ := hb
      simp only at hk hbud'; subst hk; omega
  have hdim := dim_ge_of_generic hkp (by omega) (edgeOK_dim he).1
  have hcost := bnd_cost_ge kc rb kp ra h
  have hpar : kp ∈ bnd_par :=
    List.mem_filter.mpr ⟨mem_kindsUpTo hkp (by omega), by simp; omega⟩
  have hchk := List.all_eq_true.mp bnd_low_chk kp hpar
  unfold bnd_chkP at hchk
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk kc (mem_kindsUpTo hkc hl))
    (ra, rb, h) (mem_edgeOpts he)
  simp only [hpc, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
  obtain ⟨hcl, hall⟩ := h2
  have hb' : Br f (bnd_cst kc (cost kc rb kp ra h) rb (uspGe2 kp ra)) t := by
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
  have hm := bnd_memo_step tab14_memo f _ t hcl hb'
  have := List.all_eq_true.mp hall _ hm
  exact (bnd_inv_iff _ _ _).mp this

/-- **The invariant below a generic vertex of label `≥ 11`.** -/
theorem bnd_main : ∀ (f : Nat) {kp kc : Kind} {ra rb : Rep} {h strict : Bool} {t : RT},
    KAdm kp = true → 11 ≤ minLabel kp → edgeOK kp kc ra rb h = true →
    Br f ⟨kc, cost kc rb kp ra h, [(rb, kp, ra)], minLabel kp, false, strict⟩ t →
    bnd_invP kp (minLabel kp) (smT false f t) ∧ t.y ≤ minLabel kp
  | 0, _, _, _, _, _, _, _, _, _, _, hb => hb.elim
  | f + 1, kp, kc, ra, rb, h, strict, .node k y res ch, hkp, hg, he, hb => by
    have hy_le : y ≤ minLabel kp := (br_lab hb).2.2.2 rfl
    by_cases hl : minLabel kc ≤ 10
    · exact ⟨bnd_low hkp hg he hl hb, hy_le⟩
    refine ⟨?_, hy_le⟩
    obtain ⟨hk, hadm, hy, -, hbud, -, hcap, hch⟩ := hb
    simp only at hk hbud
    subst hk
    have hgen : 11 ≤ minLabel k := by omega
    obtain ⟨hlk, htk, hbk⟩ := bnd_gen_kind hadm hgen
    have hyk : y = minLabel k := by rw [hy]; exact hlk _
    -- the children
    have IH : ∀ c ∈ ch, bnd_invP k (minLabel k) (smT false f c.2.2.2) ∧
        c.2.2.2.y ≤ minLabel k ∧ (smT false f c.2.2.2).y = c.2.2.2.y ∧
        (bnd_ty k ≠ 2 → 2 * c.2.2.2.y ≤ pcost k c) ∧ (bnd_ty k = 2 → c.2.2.2.y + 2 ≤ pcost k c) := by
      intro c hc
      obtain ⟨hec, hbc⟩ := hch c hc
      have hbc' := hbc
      unfold cst at hbc'; rw [hyk] at hbc'
      obtain ⟨i1, i2⟩ := bnd_main f hadm hgen hec hbc'
      have hf : 0 < f := by cases f with | zero => exact hbc'.elim | succ => omega
      obtain ⟨rl, -, -, -, hrl, -, g0, g1, g2, -⟩ := bnd_edge_gen hadm hgen hec
      have hyc : c.2.2.2.y = rl := bnd_br_y hbc' hrl
      refine ⟨i1, i2, smT_y hf, fun h2 => ?_, fun h2 => ?_⟩
      · unfold pcost
        rcases (show bnd_ty k = 0 ∨ bnd_ty k = 1 by omega) with e | e
        · have := g0 e; omega
        · have := (g1 e).1; omega
      · unfold pcost; have := (g2 h2).1; omega
    -- the parent edge
    obtain ⟨rp, -, -, hmp, -, tp, p0, p1, p2, -⟩ := bnd_edge_gen hadm hgen (bnd_edgeOK_symm he)
    rw [← hmp] at p0 p1 p2
    have hsum : lsum ((ch.map fun c => smT false f c.2.2.2).map (·.y)) =
        lsum (ch.map fun c => c.2.2.2.y) := by
      rw [List.map_map]; congr 1
      exact List.map_congr_left fun c hc => (IH c hc).2.2.1
    have hlen : (ch.map fun c => smT false f c.2.2.2).length = ch.length := List.length_map _
    show bnd_invP kp (minLabel kp) (smAt false y (ch.map fun c => smT false f c.2.2.2))
    apply bnd_node (kc := k) (by omega) (by omega)
    · intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      refine ⟨by rw [hyk]; exact (IH c hc).1, ?_⟩
      rw [(IH c hc).2.2.1]; have := (IH c hc).2.1; omega
    · rw [hsum, hlen]
      refine ⟨tp, htk, fun ⟨a, b⟩ => (p1 a).2.1 b, fun h2 => ?_, fun h2 => ?_⟩
      · have hs := bnd_lsum2 (l := ch) (a := fun c => c.2.2.2.y) (g := pcost k)
          (fun c hc => (IH c hc).2.2.2.1 h2)
        rw [if_neg h2] at hbk
        generalize lsum (List.map (fun c => c.2.2.2.y) ch) = L at *
        rcases (show bnd_ty k = 0 ∨ bnd_ty k = 1 by omega) with e | e
        · have := p0 e
          rw [if_neg (by omega)]; omega
        · have := p1 e
          split
          · rename_i hh; have := this.2.2 hh.2; omega
          · omega
      · have hs := bnd_lsum3 (l := ch) (a := fun c => c.2.2.2.y) (g := pcost k)
          (fun c hc => (IH c hc).2.2.2.2 h2)
        rw [if_pos h2] at hbk
        generalize lsum (List.map (fun c => c.2.2.2.y) ch) = L at *
        have := p2 h2
        split
        · rename_i hh; have := this.2 hh; omega
        · omega
    · intro hq s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      rw [(IH c hc).2.2.1]
      have h0 : eqCount y ch = 0 := by
        have : cap ⟨k, cost k rb kp ra h, [(rb, kp, ra)], minLabel kp, false, strict⟩ y = 0 := by
          unfold cap; simp; omega
        omega
      have hne : c.2.2.2.y ≠ y := by
        intro e
        have : c ∈ ch.filter fun c => c.2.2.2.y == y := List.mem_filter.mpr ⟨hc, by simp [e]⟩
        unfold eqCount at h0
        rw [List.length_eq_zero_iff] at h0
        rw [h0] at this; simp at this
      have := (IH c hc).2.1; omega

/-- **Root labels `≥ 43`: the ADE test passes.** -/
theorem bnd_root_kids {k : Kind} {M g : Nat} {t : RT} (hM : 11 ≤ M)
    (hb : Br (g + 1) (rootSt k M) t) :
    bnd_ty k < 3 ∧ (∀ s ∈ t.ch.map (fun c => smT false g c.2.2.2), bnd_invP k M s ∧ s.y ≤ M) ∧
    (2 ≤ (t.ch.map (fun c => smT false g c.2.2.2)).length →
      lsum ((t.ch.map (fun c => smT false g c.2.2.2)).map (·.y)) ≤ 2 * M) ∧
    smT true (g + 1) t = smAt true M (t.ch.map (fun c => smT false g c.2.2.2)) := by
  match t, hb with
  | .node k' y res ch, hb =>
    obtain ⟨hk, hadm, hy, hlab, hbud, -, -, hch⟩ := hb
    simp only [rootSt] at hk hbud hlab
    subst hk
    simp only [labOK, if_true, beq_iff_eq] at hlab
    subst hlab
    have hm := (labelOf_mem hadm ((rootSt k' y).up ++ ch.map (use k'))).1
    rw [← hy] at hm
    have hgen : minLabel k' = y := by
      rcases bnd_labsOf k' with h | h
      · have := h _ hm; omega
      · rw [h] at hm; simp at hm; omega
    obtain ⟨-, htk, hbk⟩ := bnd_gen_kind hadm (by omega)
    have IH : ∀ c ∈ ch, bnd_invP k' y (smT false g c.2.2.2) ∧
        c.2.2.2.y ≤ y ∧ (smT false g c.2.2.2).y = c.2.2.2.y ∧
        (bnd_ty k' ≠ 2 → 2 * c.2.2.2.y ≤ pcost k' c) ∧ (bnd_ty k' = 2 → c.2.2.2.y + 2 ≤ pcost k' c) := by
      intro c hc
      obtain ⟨hec, hbc⟩ := hch c hc
      have hbc' := hbc
      unfold cst at hbc'; rw [← hgen] at hbc'
      obtain ⟨i1, i2⟩ := bnd_main g hadm (by omega) hec hbc'
      rw [hgen] at i1 i2
      have hf : 0 < g := by cases g with | zero => exact hbc'.elim | succ => omega
      obtain ⟨rl, -, -, -, hrl, -, g0, g1, g2, -⟩ := bnd_edge_gen hadm (by omega) hec
      have hyc : c.2.2.2.y = rl := bnd_br_y hbc' hrl
      refine ⟨i1, i2, smT_y hf, fun h2 => ?_, fun h2 => ?_⟩
      · unfold pcost
        rcases (show bnd_ty k' = 0 ∨ bnd_ty k' = 1 by omega) with e | e
        · have := g0 e; omega
        · have := (g1 e).1; omega
      · unfold pcost; have := (g2 h2).1; omega
    refine ⟨htk, ?_, ?_, rfl⟩ <;> simp only [RT.ch]
    · intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      refine ⟨(IH c hc).1, ?_⟩
      rw [(IH c hc).2.2.1]; exact (IH c hc).2.1
    · intro hlen
      rw [List.length_map] at hlen
      have hsum : lsum ((ch.map fun c => smT false g c.2.2.2).map (·.y)) =
          lsum (ch.map fun c => c.2.2.2.y) := by
        rw [List.map_map]; congr 1
        exact List.map_congr_left fun c hc => (IH c hc).2.2.1
      rw [hsum]
      by_cases h2 : bnd_ty k' = 2
      · have hs := bnd_lsum3 (l := ch) (a := fun c => c.2.2.2.y) (g := pcost k')
          (fun c hc => (IH c hc).2.2.2.2 h2)
        rw [if_pos h2] at hbk
        generalize lsum (List.map (fun c => c.2.2.2.y) ch) = L at *
        omega
      · have hs := bnd_lsum2 (l := ch) (a := fun c => c.2.2.2.y) (g := pcost k')
          (fun c hc => (IH c hc).2.2.2.1 h2)
        rw [if_neg h2] at hbk
        generalize lsum (List.map (fun c => c.2.2.2.y) ch) = L at *
        omega

theorem bnd_adeT {k : Kind} {M f : Nat} {t : RT} (hM : 43 ≤ M) (hb : Br f (rootSt k M) t) :
    adeT f t = true := by
  match f, hb with
  | g + 1, hb =>
    obtain ⟨-, h1, h2, h3⟩ := bnd_root_kids (by omega) hb
    unfold adeT; rw [h3]
    exact bnd_root hM h1 h2

/-- **`P6FinAt M` for every root label `M ≥ 43`** (all trees pass the ADE test). -/
theorem p6_large (M : Nat) (hM : 43 ≤ M) : P6FinAt M :=
  fun _ f _ hb => .inl ⟨f, bnd_adeT hM hb⟩

theorem p6_large_M : ∀ M, 43 ≤ M → M ≤ 100 → P6FinAt M := fun M h _ => p6_large M h

end Search
end Catalogue
end N2
