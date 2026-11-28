import N2Classification.Higgsless.Cover.TrunkLeaf

/-!
# Exotic local half-hypers from the residual (`ex_`, branch `ub-exotic`)

At a skeleton node with residual `r > 0` (`2r ≤ budget`), some node-local hyper of a flavor-free
realisation sits at the node's factor, and it is a pseudoreal irrep of index `≤ r·T/budget`
(the argument of `tk_leaf`).

* `ex_local1`: if every such irrep is in the list `W`, a local hyper with weight in `W` exists
  (the `½ 32_s`/`½ 32_c` of `SO(12)` at residual `8` or `16`).
* `ex_local2`: if every such irrep is in `W` or equal to `x`, and the index of `x` is strictly
  below `r·T/budget`, a local hyper with weight in `W` exists: the hypers are pairwise distinct
  (flavor-free), and a local half-hyper is determined by its weight (`ex_hyp_eq`); so `x` occurs
  at most once and cannot fill the residual (the `½ 14′` of `USp(6)` at residual `6`, next to the
  `½ 6`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- **Residual test**: `r > 0`, `2r ≤ budget`, and every fitting pseudoreal irrep is in `W` or is
`x` with index strictly below the residual. -/
def ex_locOK (k : Kind) (r : Nat) (W : List (List Nat)) (x : Option (List Nat)) : Bool :=
  0 < r && r ≤ budget k && (kindFacs k).all fun f =>
    match tabOf f with
    | some t => t.ents.all fun e =>
        !e.pr || !(decide (budget k * e.ind ≤ r * t.T)) || W.contains e.w ||
          (x == some e.w && decide (budget k * e.ind < r * t.T))
    | none => false

/-- The table of `f` lists every pseudoreal irrep of index `≤ target` (not only `≤ target/2`). -/
def ExPrComplete (f : Factor) : Prop :=
  ∀ t, tabOf f = some t → ∀ w, w.length = f.data.rank → w ≠ f.data.zeroW →
    f.data.pseudoreal w = true → f.data.ind w ≤ f.data.target → ∃ e ∈ t.ents, e.w = w

theorem ex_C4_comp : certC4.irreps.all (fun w => tabC4.ents.any (·.w == w)) = true := by
  decide +kernel

/-- `USp(8)`: every pseudoreal irrep of index `≤ target` is in the table (`certC4` lists all
irreps with `wt ≤ target`, and `wt = ind` for pseudoreal ones). -/
theorem ex_prComplete_C4 : ExPrComplete (.C 4) := by
  intro t ht w hlen hne hpr hle
  have htab : tabOf (.C 4) = some tabC4 := rfl
  rw [htab] at ht; cases ht
  have hd : (Factor.C 4).data = C4lit := C4lit_eq.symm
  rw [hd] at hlen hne hpr hle
  have hw : C4lit.wt w ≤ C4lit.target := by unfold SimpleData.wt; rw [if_pos hpr]; exact hle
  have hmem := cert_irreps certC4_check w hlen hne hw
  have := List.all_eq_true.mp ex_C4_comp w hmem
  obtain ⟨e, he, hew⟩ := List.any_eq_true.mp this
  exact ⟨e, he, by simpa using hew⟩

/-- Table lookup for a pseudoreal irrep: below `target/2` by `TabOK`, else by `ExPrComplete`. -/
theorem ex_tab_pr {f : Factor} {t : Tab} (ht : tabOf f = some t) {w : List Nat}
    (hlen : w.length = f.data.rank) (hne : w ≠ f.data.zeroW) (hpr : f.data.pseudoreal w = true)
    (hle : f.data.ind w ≤ f.data.target)
    (hc : 2 * f.data.ind w ≤ f.data.target ∨ ExPrComplete f) :
    ∃ e ∈ t.ents, e.w = w ∧ f.data.ind w = e.ind ∧ f.data.pseudoreal w = e.pr ∧
      t.T = f.data.target := by
  have hok := tabOf_ok ht
  obtain ⟨e, he, hew⟩ : ∃ e ∈ t.ents, e.w = w := by
    rcases hc with h2 | hpc
    · exact hok.complete w hlen hne h2
    · exact hpc t ht w hlen hne hpr hle
  obtain ⟨i, _, _, p⟩ := hok.ents_ok e he
  exact ⟨e, he, hew, by rw [← hew]; exact i, by rw [← hew]; exact p, hok.T_eq⟩

/-- Two local half-hypers at the same factor with the same weight are equal. -/
theorem ex_hyp_eq {gs : List SimpleData} {h h' : SHyper} {a : Nat} (hv : Valid gs h)
    (hv' : Valid gs h') (hh : h.half = true) (hh' : h'.half = true) (hl : LocalAt gs h a)
    (hl' : LocalAt gs h' a) (hw : wAt h a = wAt h' a) : h = h' := by
  cases h with
  | mk ws b =>
  cases h' with
  | mk ws' b' =>
  simp only at hh hh'
  subst hh; subst hh'
  have hlen : ws.length = ws'.length := by rw [hv.1, hv'.1]
  congr 1
  apply List.ext_getElem hlen
  intro i hi hi'
  have hig : i < gs.length := by rw [← hv.1]; exact hi
  have e1 : wAt ⟨ws, true⟩ i = ws[i] := by
    unfold wAt; simp [List.getD_eq_getElem?_getD, hi]
  have e2 : wAt ⟨ws', true⟩ i = ws'[i] := by
    unfold wAt; simp [List.getD_eq_getElem?_getD, hi']
  rw [← e1, ← e2]
  by_cases hia : i = a
  · subst hia; exact hw
  · rw [hl.2.2 i hig hia, hl'.2.2 i hig hia]

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- A positive-contribution hyper of `Lc` at the factor of node `i`. -/
theorem ex_pick (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (D : RealData s fs c)
    (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) {W : List (List Nat)}
    {x : Option (List Nat)}
    (hok : ex_locOK (kindAt s i) (s.nodes.getD i dfltNode).residual W x = true)
    (hpc : 2 * (s.nodes.getD i dfltNode).residual ≤ budget (kindAt s i) ∨
      ∀ f ∈ kindFacs (kindAt s i), ExPrComplete f)
    {h : SHyper} (hm : h ∈ D.Lc) (hc : 0 < contribAt (gaugeOf fs) (D.φ i) h) :
    LocalAt (gaugeOf fs) h (D.φ i) ∧ h.half = true ∧
      (wAt h (D.φ i) ∈ W ∨ (x = some (wAt h (D.φ i)) ∧
        budget (kindAt s i) * contribAt (gaugeOf fs) (D.φ i) h <
          (s.nodes.getD i dfltNode).residual * (fs.getD (D.φ i) .G2).data.target)) := by
  have hmem : D.φ i ∈ nodeFacs s D.φ D.ψ i := self_mem_nodeFacs i
  have ha : D.φ i < fs.length := D.φ_lt hi
  have hK := D.kind i hi _ hmem
  have hres := hD i hi _ hmem
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres hok hpc ⊢
  generalize hk : kindAt s i = k at hok hK hres hpc ⊢
  generalize hf : fs.getD (D.φ i) .G2 = f at hK hres ⊢
  have hfm := mem_kindFacs hK
  simp only [ex_locOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hr0, h2r⟩, hall⟩ := hok
  have hf' := hall f hfm
  cases ht : tabOf f with
  | none => rw [ht] at hf'; exact absurd hf' (by simp)
  | some t =>
  rw [ht] at hf'
  simp only [List.all_eq_true] at hf'
  have hadm : f.Adm := by rw [← hf]; exact cov_adm hfs ha
  have hbud : 0 < budget k := budget_pos_of hK
  obtain ⟨hv, a', hl'⟩ := D.loc h hm
  have hl : LocalAt (gaugeOf fs) h (D.φ i) := by
    by_cases he : a' = D.φ i
    · rw [← he]; exact hl'
    · have := contribAt_trivial _ _ _ (hl'.2.2 _ (by rw [len_gaugeOf]; exact ha) (Ne.symm he))
      omega
  have hh : h.half = true := hff.1 h (D.mem_c_of_Lc hm)
  have hcon := contrib_local_half hfs hl hh
  have hfac : fac (gaugeOf fs) (D.φ i) = f.data := by rw [← hf]; exact fac_gaugeOf fs ha
  rw [hfac] at hcon
  have hle := tk_le_lsum (f := contribAt (gaugeOf fs) (D.φ i)) hm
  rw [hcon] at hle
  have hb1 : budget k * f.data.ind (wAt h (D.φ i)) ≤ r * f.data.target := by
    rw [← hres]; exact Nat.mul_le_mul_left _ hle
  have hlen : (wAt h (D.φ i)).length = f.data.rank := by
    have := hv.2.1 (D.φ i) (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
  have hne : wAt h (D.φ i) ≠ f.data.zeroW := by
    have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
  have hpr : f.data.pseudoreal (wAt h (D.φ i)) = true := by
    obtain ⟨_, hodd⟩ := hv.2.2.2 hh
    unfold numPseudo at hodd
    rw [ssum_single (j := D.φ i) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
      have := hl.2.2 b hb hba
      unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
    revert hodd; cases f.data.pseudoreal (wAt h (D.φ i)) <;> simp
  have hle : f.data.ind (wAt h (D.φ i)) ≤ f.data.target := by
    have e1 : budget k * f.data.ind (wAt h (D.φ i)) ≤ budget k * f.data.target :=
      Nat.le_trans hb1 (Nat.mul_le_mul_right _ h2r)
    exact Nat.le_of_mul_le_mul_left e1 hbud
  have hc2 : 2 * f.data.ind (wAt h (D.φ i)) ≤ f.data.target ∨ ExPrComplete f := by
    rcases hpc with h2r' | hall'
    · left
      have e1 : budget k * (2 * f.data.ind (wAt h (D.φ i))) ≤ budget k * f.data.target := by
        have := Nat.mul_le_mul_right f.data.target h2r'
        rw [Nat.mul_left_comm]; rw [Nat.mul_assoc] at this; omega
      exact Nat.le_of_mul_le_mul_left e1 hbud
    · exact Or.inr (hall' f hfm)
  obtain ⟨e, he, hew, hind, hp, hTe⟩ := ex_tab_pr ht hlen hne hpr hle hc2
  refine ⟨hl, hh, ?_⟩
  have key := hf' e he
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at key
  rcases key with ((h1 | h1) | h1) | ⟨hx, hlt⟩
  · rw [← hp, hpr] at h1; exact absurd h1 (by decide)
  · exact absurd (by rw [← hind, hTe]; exact hb1) h1
  · left; rw [hew] at h1; exact h1
  · right; rw [hew] at hx
    refine ⟨hx, ?_⟩
    rw [hcon, hind, ← hTe]; exact hlt

theorem ex_lsum_pos (hfs : ∀ f ∈ fs, f.Adm) (D : RealData s fs c) (hD : D.ResEq) {i : Nat}
    (hi : i < s.nodes.length) (hr0 : 0 < (s.nodes.getD i dfltNode).residual) :
    0 < lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i))) := by
  have hmem : D.φ i ∈ nodeFacs s D.φ D.ψ i := self_mem_nodeFacs i
  have ha : D.φ i < fs.length := D.φ_lt hi
  have hres := hD i hi _ hmem
  have hadm : (fs.getD (D.φ i) .G2).Adm := cov_adm hfs ha
  have hT := target_pos hadm
  rcases Nat.eq_zero_or_pos (lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i)))) with h0 | h0
  · rw [h0, Nat.mul_zero] at hres
    have := Nat.mul_pos hr0 hT; omega
  · exact h0

theorem ex_ok_r0 {k : Kind} {r : Nat} {W : List (List Nat)} {x : Option (List Nat)}
    (h : ex_locOK k r W x = true) : 0 < r := by
  simp only [ex_locOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

/-- **A local hyper with weight in `W`** (one excluded small irrep `x`, at most once). -/
theorem ex_local (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (D : RealData s fs c)
    (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) {W : List (List Nat)}
    {x : Option (List Nat)}
    (hok : ex_locOK (kindAt s i) (s.nodes.getD i dfltNode).residual W x = true)
    (hpc : 2 * (s.nodes.getD i dfltNode).residual ≤ budget (kindAt s i) ∨
      ∀ f ∈ kindFacs (kindAt s i), ExPrComplete f) :
    ∃ h ∈ D.Lc, LocalAt (gaugeOf fs) h (D.φ i) ∧ wAt h (D.φ i) ∈ W := by
  have hpos := ex_lsum_pos hfs D hD hi (ex_ok_r0 hok)
  obtain ⟨h0, hm0, hc0⟩ := tk_lsum_pos hpos
  obtain ⟨hl0, hh0, h0W | ⟨hx0, hlt0⟩⟩ := ex_pick hfs hff D hD hi hok hpc hm0 hc0
  · exact ⟨h0, hm0, hl0, h0W⟩
  -- the excluded irrep fills only part of the residual: a second hyper
  have hmem : D.φ i ∈ nodeFacs s D.φ D.ψ i := self_mem_nodeFacs i
  have hres := hD i hi _ hmem
  have hperm := List.perm_cons_erase hm0
  have hsum : lsum (D.Lc.map (contribAt (gaugeOf fs) (D.φ i))) =
      contribAt (gaugeOf fs) (D.φ i) h0 +
        lsum ((D.Lc.erase h0).map (contribAt (gaugeOf fs) (D.φ i))) := by
    have := (hperm.map (contribAt (gaugeOf fs) (D.φ i)))
    rw [lsum_perm this]; rfl
  have hpos1 : 0 < lsum ((D.Lc.erase h0).map (contribAt (gaugeOf fs) (D.φ i))) := by
    rcases Nat.eq_zero_or_pos (lsum ((D.Lc.erase h0).map (contribAt (gaugeOf fs) (D.φ i))))
      with hz | hz
    · rw [hz, Nat.add_zero] at hsum
      rw [hsum] at hres; omega
    · exact hz
  obtain ⟨h1, hm1e, hc1⟩ := tk_lsum_pos hpos1
  have hm1 : h1 ∈ D.Lc := List.mem_of_mem_erase hm1e
  obtain ⟨hl1, hh1, h1W | ⟨hx1, _⟩⟩ := ex_pick hfs hff D hD hi hok hpc hm1 hc1
  · exact ⟨h1, hm1, hl1, h1W⟩
  · exfalso
    have hw : wAt h1 (D.φ i) = wAt h0 (D.φ i) := by rw [hx0] at hx1; exact (Option.some.inj hx1).symm
    have heq : h1 = h0 := ex_hyp_eq (D.loc h1 hm1).1 (D.loc h0 hm0).1 hh1 hh0 hl1 hl0 hw
    have hnd : D.Lc.Nodup := (List.nodup_append.mp (D.nodup_all hff.2)).2.1
    rw [heq] at hm1e
    exact (hnd.not_mem_erase) hm1e

end

end N2.HU
