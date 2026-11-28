import N2Classification.Catalogue.Search.Tab
import N2Classification.Catalogue.Search.Reduce

/-!
# Materialising the non-ADE trees, and `P6FinAt` from a memo table

`matS tb f st σ` lists the trees at state `st` with summary `σ`, choosing the children's
summaries from the table and materialising each child recursively with its own summary. Only the
states along the materialised trees are visited. **`matS_complete`**: every tree of `Br` at a
tabulated state is found (up to the order of children) under its own summary.

**`finAt_of_memo`**: a memo table passing the check, containing the root states of label `M`,
whose non-ADE root summaries materialise to `goodB` trees, gives `P6FinAt M`.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- Cartesian product of lists. -/
def prodL {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (prodL ls).map (a :: ·)

theorem mem_prodL {α : Type} : ∀ {xs : List α} {ls : List (List α)}, Rel2 (· ∈ ·) xs ls → xs ∈ prodL ls
  | [], [], _ => by simp [prodL]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | x :: xs, l :: ls, ⟨h1, h2⟩ => by
    simp only [prodL, List.mem_flatMap, List.mem_map]
    exact ⟨x, h1, xs, mem_prodL h2, rfl⟩

/-- **Materialisation** (fuel `f`). -/
def matS (T : St → List Sm) : Nat → St → Sm → List RT
  | 0, _, _ => []
  | f + 1, st, σ =>
    if KAdm st.k && st.pc ≤ budget st.k then
      ((labsOf st.k).filter (labOK st)).flatMap fun y =>
        let R := budget st.k - st.pc
        let C := candsS T st y R
        let cs := C.map (csCost st.k)
        (seqs cs cs.length (R + 1) R 0).flatMap fun s =>
          let ch := s.map fun j => C.getD j dCS
          if mkSm st y R ch = some σ then
            (prodL (ch.map fun c =>
              (matS T f (cst st y st.k c.2.2.2.1 c.1 c.2.1 c.2.2.1) c.2.2.2.2).map
                fun t => (c.1, c.2.1, c.2.2.1, t))).map
              fun l => .node st.k y (R - lsum (ch.map (csCost st.k))) l
          else []
    else []

theorem matS_k {T : St → List Sm} : ∀ {f : Nat} {st : St} {σ : Sm} {t : RT}, t ∈ matS T f st σ → t.k = st.k
  | 0, _, _, _, h => by simp [matS] at h
  | f + 1, st, σ, t, h => by
    unfold matS at h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨_, _, _, _, h⟩ := h
      split at h
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl
      · simp at h
    · simp at h

set_option maxRecDepth 400000 in
/-- **Completeness of the materialisation.** -/
theorem matS_complete {T : St → List Sm} {dom : St → Bool} (H : MemoOK T dom) :
    ∀ (f : Nat) (st : St) (t : RT), dom st = true → Br f st t →
      ∃ t' ∈ matS T f st (smT st.root f t), SimF f t t'
  | 0, _, _, _, h => h.elim
  | f + 1, st, .node k y res ch, hd, h => by
    have hBr := h
    obtain ⟨hk, hadm, hy, hlab, hbud, hfill, hcap, hch⟩ := h
    subst hk
    classical
    have hpc : st.pc ≤ budget st.k := by omega
    let R := budget st.k - st.pc
    have hyl : y ∈ (labsOf st.k).filter (labOK st) :=
      List.mem_filter.mpr ⟨hy ▸ (labelOf_mem hadm _).1, hlab⟩
    have hcl := H.clos st hd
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
    -- children trees by induction
    let g : CE → RT := fun c =>
      if hx : ∃ t' ∈ matS T f (cst st y st.k c.2.2.2.k c.1 c.2.1 c.2.2.1) (smT false f c.2.2.2),
        SimF f c.2.2.2 t' then hx.choose else c.2.2.2
    have hg : ∀ c ∈ ch, g c ∈ matS T f (cst st y st.k c.2.2.2.k c.1 c.2.1 c.2.2.1)
        (smT false f c.2.2.2) ∧ SimF f c.2.2.2 (g c) := by
      intro c hc
      have hx : ∃ t' ∈ matS T f (cst st y st.k c.2.2.2.k c.1 c.2.1 c.2.2.1) (smT false f c.2.2.2),
          SimF f c.2.2.2 t' := matS_complete H f _ _ (hdomc c hc) (hch c hc).2
      simp only [g, dif_pos hx]
      exact hx.choose_spec
    let φ : CE → CS := fun c => (c.1, c.2.1, c.2.2.1, c.2.2.2.k, smT false f c.2.2.2)
    have hφy : ∀ c ∈ ch, (φ c).2.2.2.2.y = c.2.2.2.y := by
      intro c hc
      have hb := (hch c hc).2
      cases f with
      | zero => exact hb.elim
      | succ f => exact smT_y (Nat.succ_pos _)
    let C := candsS T st y R
    have hmemC : ∀ c ∈ ch, φ c ∈ C := by
      intro c hc
      have he := (hch c hc).1
      have ih := memo_sound H f _ _ (hdomc c hc) (hch c hc).2
      simp only [C, candsS, List.mem_flatMap]
      refine ⟨c.2.2.2.k, mem_kindsUpTo (edgeOK_adm he).2 (hyc c hc), (c.1, c.2.1, c.2.2.1),
        mem_edgeOpts he, ?_⟩
      have hle' : cost st.k c.1 c.2.2.2.k c.2.1 c.2.2.1 ≤ R := hle c hc
      dsimp only
      rw [if_pos hle']
      exact List.mem_map.mpr ⟨_, ih, rfl⟩
    let ix : CS → Nat := fun d =>
      if hx : ∃ j, j < C.length ∧ C.getD j dCS = d then hx.choose else 0
    have hix : ∀ d ∈ C, ix d < C.length ∧ C.getD (ix d) dCS = d := by
      intro d hd
      have hx : ∃ j, j < C.length ∧ C.getD j dCS = d := by
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hd
        exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simpa using e⟩
      simp only [ix, dif_pos hx]; exact hx.choose_spec
    -- sort the children by candidate index
    let chs := ch.mergeSort (fun a b => decide (ix (φ a) ≤ ix (φ b)))
    have hchs : chs.Perm ch := List.mergeSort_perm _ _
    have hmem : ∀ c ∈ chs, c ∈ ch := fun c hc => hchs.mem_iff.mp hc
    let s := chs.map (ix ∘ φ)
    let out := s.map fun j => C.getD j dCS
    have hout_eq : out = chs.map φ := by
      simp only [out, s, List.map_map]
      apply List.map_congr_left; intro c hc
      exact (hix _ (hmemC c (hmem c hc))).2
    have hout : out.Perm (ch.map φ) := by rw [hout_eq]; exact hchs.map _
    have hcost : (ch.map φ).map (csCost st.k) = ch.map (pcost st.k) := by
      simp only [List.map_map]; rfl
    have hsumout : lsum (out.map (csCost st.k)) = lsum (ch.map (pcost st.k)) := by
      rw [lsum_perm' (hout.map _), hcost]
    have hcs : ∀ j, j < C.length → (C.map (csCost st.k)).getD j 0 = csCost st.k (C.getD j dCS) := by
      intro j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hjs : ∀ j ∈ s, j < C.length ∧ ∃ c ∈ ch, C.getD j dCS = φ c := by
      intro j hj
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
      exact ⟨(hix _ (hmemC c (hmem c hc))).1, c, hmem c hc, (hix _ (hmemC c (hmem c hc))).2⟩
    have hseq : s ∈ seqs (C.map (csCost st.k)) (C.map (csCost st.k)).length (R + 1) R 0 := by
      apply seqs_complete
      · have := List.pairwise_mergeSort (le := fun a b => decide (ix (φ a) ≤ ix (φ b)))
          (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
          (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ch
        simp only [s]
        rw [List.pairwise_map]
        exact this.imp (by intro a b h; simpa using h)
      · intro j hj
        obtain ⟨h1, c, hc, he⟩ := hjs j hj
        refine ⟨Nat.zero_le _, by simpa using h1, ?_⟩
        rw [hcs j h1, he]; exact cost_pos (edgeOK_dim (hch c hc).1).2
      · have : s.map (fun j => (C.map (csCost st.k)).getD j 0) = out.map (csCost st.k) := by
          simp only [out, List.map_map]
          exact List.map_congr_left fun j hj => by
            simp only [Function.comp]; exact hcs j (hjs j hj).1
        rw [this, hsumout]; simp only [R]; omega
      · omega
    have hres : R - lsum (out.map (csCost st.k)) = res := by rw [hsumout]; simp only [R]; omega
    have huse : (ch.map φ).map csUse = ch.map (use st.k) := by simp only [List.map_map]; rfl
    have hu : (st.up ++ out.map csUse).Perm (st.up ++ ch.map (use st.k)) := by
      rw [← huse]; exact (hout.map _).append_left _
    have hc : eqCountS y out = eqCount y ch := by
      rw [← eqCountS_eq y φ ch hφy]; unfold eqCountS; exact (hout.filter _).length_eq
    have hsm : smAt st.root y (out.map fun c => c.2.2.2.2) =
        smT st.root (f + 1) (.node st.k y res ch) := by
      rw [smAt_perm _ _ (hout.map _)]
      simp only [smT, List.map_map]; rfl
    have hmk : mkSm st y R out = some (smT st.root (f + 1) (.node st.k y res ch)) := by
      unfold mkSm; dsimp only
      rw [hres, if_pos, hsm]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨hfill, ?_⟩, ?_⟩
      · rw [labelOf_perm _ hu]; exact hy.symm
      · rw [hc]; exact hcap
    -- the materialised tree
    let chT : List CE := chs.map fun c => (c.1, c.2.1, c.2.2.1, g c)
    refine ⟨.node st.k y res chT, ?_, ?_⟩
    · unfold matS
      rw [if_pos (by simp [hadm, hpc])]
      simp only [List.mem_flatMap]
      refine ⟨y, hyl, s, hseq, ?_⟩
      try dsimp only
      rw [if_pos hmk]
      refine List.mem_map.mpr ⟨chT, ?_, by rw [hres]⟩
      apply mem_prodL
      rw [show (s.map fun j => (candsS T st y (budget st.k - st.pc)).getD j dCS) = chs.map φ from hout_eq]
      simp only [chT, List.map_map]
      have : ∀ l : List CE, (∀ c ∈ l, c ∈ ch) → Rel2 (· ∈ ·) (l.map fun c => (c.1, c.2.1, c.2.2.1, g c))
          (l.map ((fun c : CS => (matS T f (cst st y st.k c.2.2.2.1 c.1 c.2.1 c.2.2.1) c.2.2.2.2).map
            fun t => (c.1, c.2.1, c.2.2.1, t)) ∘ φ)) := by
        intro l hl
        induction l with
        | nil => trivial
        | cons c l ih =>
          refine ⟨?_, ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))⟩
          exact List.mem_map.mpr ⟨g c, (hg c (hl c (List.mem_cons_self ..))).1, rfl⟩
      exact this chs hmem
    · refine ⟨rfl, rfl, rfl, ch.map (fun c => (c.1, c.2.1, c.2.2.1, g c)), ?_, ?_⟩
      · exact (hchs.map _).symm
      · exact rel2_map _ ch fun c hc => ⟨rfl, rfl, rfl, (hg c hc).2⟩

/-- The root check of a memo table at root label `M`. -/
def rootChk (tb : Tb) (M : Nat) : Bool :=
  (rootKinds M).all fun k => tb.dom (rootSt k M) &&
    (tb.T (rootSt k M)).all fun σ => σ.ok || (matS tb.T (2 * M + 3) (rootSt k M) σ).all goodB

/-- The root states of label `M` are tabulated. -/
def domAt (tb : Tb) (M : Nat) : Bool := (rootKinds M).all fun k => tb.dom (rootSt k M)

/-- All materialised non-ADE trees at root label `M`. -/
def badAt (tb : Tb) (M : Nat) : List RT :=
  (rootKinds M).flatMap fun k => ((tb.T (rootSt k M)).filter fun σ => !σ.ok).flatMap fun σ =>
    matS tb.T (2 * M + 3) (rootSt k M) σ

theorem rootChk_of {tb : Tb} {M : Nat} (hd : domAt tb M = true) (hb : (badAt tb M).all goodB = true) :
    rootChk tb M = true := by
  unfold rootChk
  unfold domAt at hd
  rw [List.all_eq_true] at hd ⊢
  intro k hk
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨hd k hk, fun σ hσ => ?_⟩
  rcases Bool.eq_false_or_eq_true σ.ok with ho | ho
  · simp [ho]
  · simp only [ho, Bool.false_or, List.all_eq_true]
    intro t ht
    apply List.all_eq_true.mp hb
    simp only [badAt, List.mem_flatMap, List.mem_filter]
    exact ⟨k, hk, σ, ⟨hσ, by simp [ho]⟩, ht⟩

/-- **`P6FinAt` from a memo table.** -/
theorem finAt_of_memo {tb : Tb} (H : MemoOK tb.T tb.dom) {M : Nat} (h : rootChk tb M = true) :
    P6FinAt M := by
  intro k f t hb
  have hk := root_kind hb
  have hb' : Br (2 * M + 3) (rootSt k M) t := br_fuel f _ t _ hb (by simp [fuelB, rootSt])
  unfold rootChk at h
  have h1 := List.all_eq_true.mp h k hk
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have hs : smT true (2 * M + 3) t ∈ tb.T (rootSt k M) := memo_sound H _ _ _ h1.1 hb'
  rcases Bool.eq_false_or_eq_true (smT true (2 * M + 3) t).ok with ho | ho
  · exact .inl ⟨_, ho⟩
  · have h2 := h1.2 _ hs
    simp only [ho, Bool.false_or, List.all_eq_true] at h2
    obtain ⟨t', ht', hsim⟩ : ∃ t' ∈ matS tb.T (2 * M + 3) (rootSt k M) (smT true (2 * M + 3) t),
        SimF (2 * M + 3) t t' := matS_complete H _ _ _ h1.1 hb'
    exact .inr ⟨_, t', hsim, h2 t' ht'⟩

end Search
end Catalogue
end N2
