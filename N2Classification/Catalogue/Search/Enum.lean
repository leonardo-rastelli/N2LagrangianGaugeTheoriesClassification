import N2Classification.Catalogue.Search.Model

/-!
# Completeness of the census enumerator

**`enum_complete`**: if `Br f st t`, then `enum f st` contains a tree `t'` with `SimF f t t'`
(equal to `t` up to the order of children, at every level).

The proof is an induction on the fuel. At a node, every child is found (up to order) among the
candidates `cands` by induction; the children, as indices into the candidate list, sorted
(`mergeSort`), form a non-decreasing index list of total cost `≤ R`, which `seqs` produces
(`seqs_complete`); the filters of `mkNode` only depend on the multiset of children.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## Lists -/

theorem lsum_perm' {l m : List Nat} (h : l.Perm m) : lsum l = lsum m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum, ih]
  | swap x y l => simp only [lsum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lsum_le_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ lsum l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    simp only [lsum]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem rel2_map {α β : Type} {R : α → β → Prop} (φ : α → β) :
    ∀ (l : List α), (∀ a ∈ l, R a (φ a)) → Rel2 R l (l.map φ)
  | [], _ => trivial
  | a :: l, h => ⟨h a (by simp), rel2_map φ l (fun b hb => h b (by simp [hb]))⟩

/-! ## Facts about the model -/

theorem ell_pos (k : Kind) (r : Rep) : 0 < ell k r := by
  unfold ell; split <;> omega

theorem edgeOK_dim {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    0 < dim ka ra ∧ 0 < dim kb rb := by
  unfold edgeOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨he.1.1.2, he.1.2⟩

theorem edgeOK_adm {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    KAdm ka = true ∧ KAdm kb = true := by
  unfold edgeOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨he.1.1.1.1, he.1.1.1.2⟩

theorem cost_pos {k k' : Kind} {r r' : Rep} {h : Bool} (hd : 0 < dim k' r') :
    0 < cost k r k' r' h := by
  unfold cost
  have := ell_pos k r
  have : 0 < (if h = true then 1 else 2) := by split <;> omega
  exact Nat.mul_pos (Nat.mul_pos this (ell_pos k r)) hd

theorem labelOf_perm (k : Kind) {u v : List (Rep × Kind × Rep)} (h : u.Perm v) :
    labelOf k u = labelOf k v := by
  have e : ∀ f : Rep × Kind × Rep → Bool, u.any f = v.any f := fun f => h.any_eq
  unfold labelOf
  simp only [e]

theorem labelOf_mem {k : Kind} (ha : KAdm k = true) (u : List (Rep × Kind × Rep)) :
    labelOf k u ∈ labsOf k ∧ minLabel k ≤ labelOf k u := by
  match k, ha with
  | .fac (.A n), ha =>
    by_cases e : n = 1
    · subst e; simp only [labelOf, labsOf, minLabel]; split <;> simp
    · have : labelOf (.fac (.A n)) u = n + 1 := by
        unfold labelOf; split <;> simp_all
      rw [this]
      have : labsOf (.fac (.A n)) = [minLabel (.fac (.A n))] := by
        unfold labsOf; split <;> simp_all
      rw [this]; simp [minLabel, e]
  | .fac (.C n), ha =>
    by_cases e : n = 2
    · subst e; simp only [labelOf, labsOf, minLabel]; split <;> simp
    · have : labelOf (.fac (.C n)) u = 2 * n := by
        unfold labelOf; split <;> simp_all
      rw [this]
      have : labsOf (.fac (.C n)) = [minLabel (.fac (.C n))] := by
        unfold labsOf; split <;> simp_all
      rw [this]; simp [minLabel, e]
  | .fac (.B n), _ => simp [labelOf, labsOf, minLabel]
  | .fac (.D n), _ => simp [labelOf, labsOf, minLabel]
  | .fac .G2, _ => simp [labelOf, labsOf, minLabel]
  | .so4, _ => simp [labelOf, labsOf, minLabel]

theorem simF_ky : ∀ {f : Nat} {t t' : RT}, SimF f t t' → t.k = t'.k ∧ t.y = t'.y
  | 0, _, _, h => h.elim
  | _ + 1, .node _ _ _ _, .node _ _ _ _, h => ⟨h.1, h.2.1⟩

theorem mkNode_some {st : St} {y R : Nat} {ch : List CE} {t : RT} (h : mkNode st y R ch = some t) :
    t = .node st.k y (R - lsum (ch.map (pcost st.k))) ch := by
  unfold mkNode at h
  dsimp only at h
  split at h
  · exact (Option.some.inj h).symm
  · exact absurd h (by simp)

theorem enum_k : ∀ {f : Nat} {st : St} {t : RT}, t ∈ enum f st → t.k = st.k
  | 0, _, _, h => by simp [enum] at h
  | f + 1, st, t, h => by
    unfold enum at h
    split at h
    · simp only [List.mem_flatMap, List.mem_filterMap] at h
      obtain ⟨_, _, _, _, hs⟩ := h
      rw [mkNode_some hs]; rfl
    · simp at h

theorem br_lab : ∀ {f : Nat} {st : St} {t : RT}, Br f st t →
    t.k = st.k ∧ KAdm t.k = true ∧ minLabel t.k ≤ t.y ∧ (st.root = false → t.y ≤ st.yp)
  | 0, _, _, h => h.elim
  | _ + 1, st, .node k y res ch, h => by
    obtain ⟨hk, hadm, hy, hlab, -⟩ := h
    refine ⟨hk, hadm, hy ▸ (labelOf_mem hadm _).2, fun hr => ?_⟩
    simp only [labOK, hr] at hlab
    simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at hlab
    exact hlab.1

/-! ## Index sequences -/

theorem seqs_complete (cs : List Nat) (n : Nat) : ∀ (f R i : Nat) (s : List Nat),
    s.Pairwise (· ≤ ·) → (∀ j ∈ s, i ≤ j ∧ j < n ∧ 0 < cs.getD j 0) →
    lsum (s.map fun j => cs.getD j 0) ≤ R → R < f → s ∈ seqs cs n f R i
  | 0, _, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, R, i, [], _, _, _, _ => by simp [seqs]
  | f + 1, R, i, j :: s, hp, hj, hsum, hf => by
    simp only [seqs, List.mem_cons, List.mem_flatMap, List.mem_range'_1]
    right
    have hj0 := hj j (by simp)
    simp only [List.map_cons, lsum] at hsum
    refine ⟨j, ⟨hj0.1, by omega⟩, ?_⟩
    rw [if_pos ⟨hj0.2.2, by omega⟩]
    refine List.mem_map.mpr ⟨s, ?_, rfl⟩
    rw [List.pairwise_cons] at hp
    refine seqs_complete cs n f _ j s hp.2 (fun x hx => ?_) (by omega) (by omega)
    have := hj x (by simp [hx])
    exact ⟨hp.1 x hx, this.2⟩

/-! ## Completeness -/

theorem eqCount_map (y : Nat) (φ : CE → CE) :
    ∀ (ch : List CE), (∀ c ∈ ch, (φ c).2.2.2.y = c.2.2.2.y) → eqCount y (ch.map φ) = eqCount y ch
  | [], _ => rfl
  | c :: ch, h => by
    have ih := eqCount_map y φ ch (fun d hd => h d (by simp [hd]))
    unfold eqCount at ih ⊢
    simp only [List.map_cons, List.filter_cons, h c (by simp)]
    split <;> simp [ih]

/-- **Completeness of the enumerator.** -/
theorem enum_complete : ∀ (f : Nat) (st : St) (t : RT), Br f st t → ∃ t' ∈ enum f st, SimF f t t'
  | 0, _, _, h => h.elim
  | f + 1, st, .node k y res ch, h => by
    obtain ⟨hk, hadm, hy, hlab, hbud, hfill, hcap, hch⟩ := h
    subst hk
    classical
    -- the children, found by induction
    let cs' : CE → St := fun c => cst st y st.k c.2.2.2.k c.1 c.2.1 c.2.2.1
    let g : CE → RT := fun c =>
      if hx : ∃ t' ∈ enum f (cs' c), SimF f c.2.2.2 t' then hx.choose else c.2.2.2
    have hg : ∀ c ∈ ch, g c ∈ enum f (cs' c) ∧ SimF f c.2.2.2 (g c) := by
      intro c hc
      have hx : ∃ t' ∈ enum f (cs' c), SimF f c.2.2.2 t' := enum_complete f _ _ (hch c hc).2
      simp only [g, dif_pos hx]
      exact hx.choose_spec
    have hgk : ∀ c ∈ ch, (g c).k = c.2.2.2.k := fun c hc => enum_k (hg c hc).1
    have hgy : ∀ c ∈ ch, (g c).y = c.2.2.2.y := fun c hc => (simF_ky (hg c hc).2).2.symm
    let φ : CE → CE := fun c => (c.1, c.2.1, c.2.2.1, g c)
    let ch' := ch.map φ
    have huse : ch'.map (use st.k) = ch.map (use st.k) := by
      simp only [ch', List.map_map]
      exact List.map_congr_left fun c hc => by simp [use, φ, Function.comp, hgk c hc]
    have hcost : ch'.map (pcost st.k) = ch.map (pcost st.k) := by
      simp only [ch', List.map_map]
      exact List.map_congr_left fun c hc => by simp [pcost, φ, Function.comp, hgk c hc]
    have hcnt : eqCount y ch' = eqCount y ch := eqCount_map y φ ch (fun c hc => hgy c hc)
    -- the candidate list
    have hpc : st.pc ≤ budget st.k := by omega
    let R := budget st.k - st.pc
    let C := cands (enum f) st y R
    have hmemC : ∀ d ∈ ch', d ∈ C := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      have he := (hch c hc).1
      have hcb := (hch c hc).2
      have hadmc := (edgeOK_adm he).2
      -- the child's label is `≤ y`
      have hyc : minLabel c.2.2.2.k ≤ y := by
        have := br_lab hcb
        exact Nat.le_trans this.2.2.1 (this.2.2.2 rfl)
      have hle : pcost st.k c ≤ R := by
        have := lsum_le_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩ : pcost st.k c ∈ ch.map (pcost st.k))
        simp only [R]; omega
      simp only [C, cands, List.mem_flatMap]
      refine ⟨c.2.2.2.k, mem_kindsUpTo hadmc hyc, (c.1, c.2.1, c.2.2.1), mem_edgeOpts he, ?_⟩
      have hle' : cost st.k c.1 c.2.2.2.k c.2.1 c.2.2.1 ≤ R := hle
      dsimp only
      rw [if_pos hle']
      exact List.mem_map.mpr ⟨g c, (hg c hc).1, rfl⟩
    -- indices into the candidate list
    let ix : CE → Nat := fun d =>
      if hx : ∃ j, j < C.length ∧ C.getD j dCE = d then hx.choose else 0
    have hix : ∀ d ∈ C, ix d < C.length ∧ C.getD (ix d) dCE = d := by
      intro d hd
      have hx : ∃ j, j < C.length ∧ C.getD j dCE = d := by
        obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hd
        exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simpa using e⟩
      simp only [ix, dif_pos hx]; exact hx.choose_spec
    let s := (ch'.map ix).mergeSort (fun a b => decide (a ≤ b))
    have hsp : s.Perm (ch'.map ix) := List.mergeSort_perm _ _
    have hback : (ch'.map ix).map (fun j => C.getD j dCE) = ch' := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id ch']
      exact List.map_congr_left fun d hd => (hix d (hmemC d hd)).2
    let out := s.map fun j => C.getD j dCE
    have hout : out.Perm ch' := by
      have := hsp.map (fun j => C.getD j dCE); rw [hback] at this; exact this
    have hcs : ∀ j, j < C.length → (C.map (pcost st.k)).getD j 0 = pcost st.k (C.getD j dCE) := by
      intro j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hsumout : lsum (out.map (pcost st.k)) = lsum (ch.map (pcost st.k)) := by
      rw [lsum_perm' (hout.map _), hcost]
    have hjs : ∀ j ∈ s, j < C.length ∧ C.getD j dCE ∈ ch' := by
      intro j hj
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hsp.mem_iff.mp hj)
      exact ⟨(hix d (hmemC d hd)).1, by rw [(hix d (hmemC d hd)).2]; exact hd⟩
    have hpos : ∀ d ∈ ch', 0 < pcost st.k d := by
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      show 0 < cost st.k c.1 (g c).k c.2.1 c.2.2.1
      rw [hgk c hc]; exact cost_pos (edgeOK_dim (hch c hc).1).2
    have hseq : s ∈ seqs (C.map (pcost st.k)) (C.map (pcost st.k)).length (R + 1) R 0 := by
      apply seqs_complete
      · have := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
          (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
          (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (ch'.map ix)
        exact this.imp (by intro a b h; simpa using h)
      · intro j hj
        obtain ⟨h1, h2⟩ := hjs j hj
        refine ⟨Nat.zero_le _, by simpa using h1, ?_⟩
        rw [hcs j h1]; exact hpos _ h2
      · have : s.map (fun j => (C.map (pcost st.k)).getD j 0) = out.map (pcost st.k) := by
          simp only [out, List.map_map]
          exact List.map_congr_left fun j hj => by
            simp only [Function.comp]; exact hcs j (hjs j hj).1
        rw [this, hsumout]; simp only [R]; omega
      · omega
    have hres : R - lsum (out.map (pcost st.k)) = res := by rw [hsumout]; simp only [R]; omega
    have hu : (st.up ++ out.map (use st.k)).Perm (st.up ++ ch.map (use st.k)) := by
      rw [← huse]; exact (hout.map _).append_left _
    have hc : eqCount y out = eqCount y ch := by
      rw [← hcnt]; unfold eqCount; exact (hout.filter _).length_eq
    have hmk : mkNode st y R out = some (.node st.k y res out) := by
      unfold mkNode; dsimp only
      rw [hres, if_pos]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨hfill, ?_⟩, ?_⟩
      · rw [labelOf_perm _ hu]; exact hy.symm
      · rw [hc]; exact hcap
    refine ⟨.node st.k y res out, ?_, ?_⟩
    · unfold enum
      rw [if_pos (by simp [hadm, hpc])]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_filterMap]
      exact ⟨y, ⟨hy ▸ (labelOf_mem hadm _).1, hlab⟩, s, hseq, hmk⟩
    · exact ⟨rfl, rfl, rfl, ch', hout.symm,
        rel2_map φ ch fun c hc => ⟨rfl, rfl, rfl, (hg c hc).2⟩⟩

end Search
end Catalogue
end N2
