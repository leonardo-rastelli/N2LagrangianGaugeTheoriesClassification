import N2Classification.Catalogue.Search.Memo

/-!
# One step of the memo table outside its domain

`bnd_memo_step`: at a state `st` whose child states are tabulated (`closedAt dom st`), the summary
of every `Br` tree is produced by one search step `stepS T st` from a sound table.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

theorem bnd_memo_step {T : St → List Sm} {dom : St → Bool} (H : MemoOK T dom) :
    ∀ (f : Nat) (st : St) (t : RT), closedAt dom st = true → Br f st t → smT st.root f t ∈ stepS T st
  | 0, _, _, _, h => h.elim
  | f + 1, st, .node k y res ch, hcl0, h => by
    obtain ⟨hk, hadm, hy, hlab, hbud, hfill, hcap, hch⟩ := h
    subst hk
    classical
    have hpc : st.pc ≤ budget st.k := by omega
    let R := budget st.k - st.pc
    have hyl : y ∈ (labsOf st.k).filter (labOK st) :=
      List.mem_filter.mpr ⟨hy ▸ (labelOf_mem hadm _).1, hlab⟩
    -- children states are in the domain
    have hcl := hcl0
    unfold closedAt at hcl
    rw [show (KAdm st.k && decide (st.pc ≤ budget st.k)) = true by simp [hadm, hpc]] at hcl
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hcl
    have hle : ∀ c ∈ ch, pcost st.k c ≤ R := by
      intro c hc
      have := lsum_le_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩ : pcost st.k c ∈ ch.map (pcost st.k))
      simp only [R]; omega
    have hyc : ∀ c ∈ ch, minLabel c.2.2.2.k ≤ y := by
      intro c hc
      have := br_lab (hch c hc).2
      exact Nat.le_trans this.2.2.1 (this.2.2.2 rfl)
    have hdomc : ∀ c ∈ ch, dom (cst st y st.k c.2.2.2.k c.1 c.2.1 c.2.2.1) = true := by
      intro c hc
      have h1 := hcl y hyl c.2.2.2.k (mem_kindsUpTo (edgeOK_adm (hch c hc).1).2 (hyc c hc))
        (c.1, c.2.1, c.2.2.1) (mem_edgeOpts (hch c hc).1)
      have h2 : cost st.k c.1 c.2.2.2.k c.2.1 c.2.2.1 ≤ budget st.k - st.pc := hle c hc
      simpa [h2] using h1
    -- the candidate entries of the children
    let φ : CE → CS := fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.k, smT false f c.2.2.2)
    let ch' := ch.map φ
    have hφy : ∀ c ∈ ch, (φ c).2.2.2.2.y = c.2.2.2.y := by
      intro c hc
      have hb := (hch c hc).2
      cases f with
      | zero => exact hb.elim
      | succ f => exact smT_y (Nat.succ_pos _)
    have huse : ch'.map csUse = ch.map (use st.k) := by
      simp only [ch', List.map_map]; rfl
    have hcost : ch'.map (csCost st.k) = ch.map (pcost st.k) := by
      simp only [ch', List.map_map]; rfl
    have hcnt : eqCountS y ch' = eqCount y ch := eqCountS_eq y φ ch hφy
    let C := candsS T st y R
    have hmemC : ∀ d ∈ ch', d ∈ C := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      have he := (hch c hc).1
      have ih := memo_sound H f _ _ (hdomc c hc) (hch c hc).2
      simp only [C, candsS, List.mem_flatMap]
      refine ⟨c.2.2.2.k, mem_kindsUpTo (edgeOK_adm he).2 (hyc c hc), (c.1, c.2.1, c.2.2.1),
        mem_edgeOpts he, ?_⟩
      have hle' : cost st.k c.1 c.2.2.2.k c.2.1 c.2.2.1 ≤ R := hle c hc
      dsimp only
      rw [if_pos hle']
      exact List.mem_map.mpr ⟨_, ih, rfl⟩
    -- indices into the candidate list
    let ix : CS → Nat := fun d =>
      if hx : ∃ j, j < C.length ∧ C.getD j dCS = d then hx.choose else 0
    have hix : ∀ d ∈ C, ix d < C.length ∧ C.getD (ix d) dCS = d := by
      intro d hd
      have hx : ∃ j, j < C.length ∧ C.getD j dCS = d := by
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hd
        exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simpa using e⟩
      simp only [ix, dif_pos hx]; exact hx.choose_spec
    let s := (ch'.map ix).mergeSort (fun a b => decide (a ≤ b))
    have hsp : s.Perm (ch'.map ix) := List.mergeSort_perm _ _
    have hback : (ch'.map ix).map (fun j => C.getD j dCS) = ch' := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id ch']
      exact List.map_congr_left fun d hd => (hix d (hmemC d hd)).2
    let out := s.map fun j => C.getD j dCS
    have hout : out.Perm ch' := by
      have := hsp.map (fun j => C.getD j dCS); rw [hback] at this; exact this
    have hcs : ∀ j, j < C.length → (C.map (csCost st.k)).getD j 0 = csCost st.k (C.getD j dCS) := by
      intro j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hsumout : lsum (out.map (csCost st.k)) = lsum (ch.map (pcost st.k)) := by
      rw [lsum_perm' (hout.map _), hcost]
    have hjs : ∀ j ∈ s, j < C.length ∧ C.getD j dCS ∈ ch' := by
      intro j hj
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hsp.mem_iff.mp hj)
      exact ⟨(hix d (hmemC d hd)).1, by rw [(hix d (hmemC d hd)).2]; exact hd⟩
    have hpos : ∀ d ∈ ch', 0 < csCost st.k d := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact cost_pos (edgeOK_dim (hch c hc).1).2
    have hseq : s ∈ seqs (C.map (csCost st.k)) (C.map (csCost st.k)).length (R + 1) R 0 := by
      apply seqs_complete
      · have := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
          (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
          (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (ch'.map ix)
        exact this.imp (by intro a b h; simpa using h)
      · intro j hj
        obtain ⟨h1, h2⟩ := hjs j hj
        refine ⟨Nat.zero_le _, by simpa using h1, ?_⟩
        rw [hcs j h1]; exact hpos _ h2
      · have : s.map (fun j => (C.map (csCost st.k)).getD j 0) = out.map (csCost st.k) := by
          simp only [out, List.map_map]
          exact List.map_congr_left fun j hj => by
            simp only [Function.comp]; exact hcs j (hjs j hj).1
        rw [this, hsumout]; simp only [R]; omega
      · omega
    have hres : R - lsum (out.map (csCost st.k)) = res := by rw [hsumout]; simp only [R]; omega
    have hu : (st.up ++ out.map csUse).Perm (st.up ++ ch.map (use st.k)) := by
      rw [← huse]; exact (hout.map _).append_left _
    have hc : eqCountS y out = eqCount y ch := by
      rw [← hcnt]; unfold eqCountS; exact (hout.filter _).length_eq
    have hsm : smAt st.root y (out.map fun c => c.2.2.2.2) =
        smT st.root (f + 1) (.node st.k y res ch) := by
      rw [smAt_perm _ _ (hout.map _)]
      simp only [smT, ch', List.map_map]; rfl
    have hmk : mkSm st y R out = some (smT st.root (f + 1) (.node st.k y res ch)) := by
      unfold mkSm; dsimp only
      rw [hres, if_pos, hsm]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨hfill, ?_⟩, ?_⟩
      · rw [labelOf_perm _ hu]; exact hy.symm
      · rw [hc]; exact hcap
    unfold stepS
    rw [if_pos (by simp [hadm, hpc])]
    simp only [List.mem_flatMap, List.mem_filterMap]
    exact ⟨y, hyl, s, hseq, hmk⟩

end Search
end Catalogue
end N2
