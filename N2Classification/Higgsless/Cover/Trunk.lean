import N2Classification.Higgsless.Cover.TrunkD4
import N2Classification.Higgsless.Cover.TrunkDoo

/-!
# `HL_trunk_cover`: the case analysis (`trk_`)

`FFTrunk` members are realisations of `trunk ea eb L` with `ea ∈ [trkX0, trkE1, trkE4]` and
`eb` one of the same three (`L` odd) or one of the 19 flavor-free `USp(6)` ends (`L` even).

* `ea = trkX0`: the 4-valent `SO(8)` (`trk_X0L`), every `eb`, every `L`;
* `eb = trkX0`, `ea ∈ {trkE1, trkE4}`: the same at the right end (`trk_X0R`);
* `ea, eb ∈ {trkE1, trkE4}`: the `D̃` chain (`trk_DooPat`), every odd `L`;
* `ea ∈ {trkE1, trkE4}`, `eb` a `USp(6)` end: the hypothesis `TrkHU6` (end-local witnesses of
  other branches, `P1(L)`, `P2`, or numerical only; see the report in `TrkHU6`).

Each placed pattern works as soon as its `SO(8)` nodes are uniform on the pattern's own edges
(`TrkPat.Uni`); otherwise some `SO(8)` node of the pattern is mixed (`TrkPat.MixedAt`), which is the
hypothesis `TrkHMix` of `Targets/HiggslessCover.lean` (mixed-triality witnesses, branch
`hl-exact`).  Under `D4Uniform` no pattern node is mixed.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- A mixed node has kind `SO(8)`. -/
theorem trk_mixed_kind {s : Skeleton} {fs : List Factor} {c : List SHyper} {D : RealData s fs c}
    {i : Nat} (hi : i < s.nodes.length) (h : TrkPat.MixedAt s D i) : kindAt s i = .fac (.D 4) := by
  have hk := D.kind i hi (D.φ i) (self_mem_nodeFacs i)
  rw [h.1] at hk
  revert hk
  cases kindAt s i with
  | so4 => intro hk; exact absurd hk (by simp [KindOK])
  | fac g =>
    intro hk
    obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk
    · rw [h1]
    · cases h2

/-- **Under `D4Uniform` no node is mixed.** -/
theorem trk_not_mixed {s : Skeleton} {fs : List Factor} {c : List SHyper} {D : RealData s fs c}
    {i : Nat} (hU : D4Uniform fs c) (h : TrkPat.MixedAt s D i) : False := by
  obtain ⟨h4, k, hk, k', hk', hh, hh', hi, hi', hne⟩ := h
  have hmem : ∀ {j}, j < s.edges.length → s.edges.getD j dE ∈ s.edges := fun hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem _
  have hil : i < s.nodes.length := by
    have := D.ends _ (hmem hk)
    rcases hi with h | h
    · rw [← h]; exact this.1
    · rw [← h]; exact this.2
  have hki : kindAt s i = .fac (.D 4) := trk_mixed_kind hil ⟨h4, k, hk, k', hk', hh, hh', hi, hi', hne⟩
  have nt : ∀ {j}, j < s.edges.length → (s.edges.getD j dE).half = true →
      ((s.edges.getD j dE).a = i ∨ (s.edges.getD j dE).b = i) →
      ¬ TrivAt (gaugeOf fs) (D.hyp j) (D.φ i) := by
    intro j hj hhj hij
    obtain ⟨_, hE⟩ := D.half_edge hj hhj
    obtain ⟨_, hE⟩ := hE
    by_cases hb : kindAt s (s.edges.getD j dE).b = .so4
    · rw [if_pos hb] at hE
      rcases hij with h | h
      · rw [h, hki] at hE; exact absurd hE.1 (by decide)
      · rw [h, hki] at hb; exact absurd hb (by decide)
    · rw [if_neg hb] at hE
      rcases hij with h | h
      · rw [← h]; exact hE.1.2.2.2.1
      · rw [← h]; exact hE.1.2.2.2.2.1
  exact hne (hU _ (D.φ_lt hil) h4 _ (D.mem_c_of_flat (D.hyp_mem_flat hk hh)) _
    (D.mem_c_of_flat (D.hyp_mem_flat hk' hh')) (nt hk hh hi) (nt hk' hh' hi'))

/-- The 19 flavor-free `USp(6)` ends start with a `USp(6)` vertex. -/
theorem trk_ffUSp6_kind : ∀ eb ∈ ffUSp6, kindAt eb 0 = .fac (.C 3) ∧ 0 < eb.nodes.length := by
  decide +kernel

/-! ## The case analysis -/

section
variable {fs : List Factor} {c : List SHyper}

/-- `trkX0` on the left. -/
theorem trk_case_X0L {eb : Skeleton} {L : Nat} (hB0 : kindAt eb 0 = kc (L + 1))
    (hb : 0 < eb.nodes.length) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (D : RealData (trunk trkX0 eb L) fs c) :
    HasHiggsWitness fs c ∨ TrkPat.MixedAt _ D 0 := by
  rcases (trk_X0L hB0 hb).uni_or_mixed D with hu | ⟨v, hv, hm⟩
  · exact Or.inl (TrkPat.witness _ D hfs hff hu trkD4W)
  · have hk := trk_mixed_kind ((trk_X0L hB0 hb).nlt v hv) hm
    change kindAt _ v = _ at hk
    change v < 5 at hv
    match v, hv with
    | 0, _ => exact Or.inr hm
    | 1, _ => rw [trk_kind_left _ _ _ (by decide)] at hk; exact absurd hk (by decide)
    | 2, _ => rw [trk_kind_left _ _ _ (by decide)] at hk; exact absurd hk (by decide)
    | 3, _ => rw [trk_kind_left _ _ _ (by decide)] at hk; exact absurd hk (by decide)
    | 4, _ => rw [trk_X0L_kind4 hB0] at hk; exact absurd hk (by decide)

/-- `trkX0` on the right. -/
theorem trk_case_X0R {ea : Skeleton} {L : Nat} (hA0 : kindAt ea 0 = .fac (.D 4))
    (hn : 0 < ea.nodes.length) (hL : L % 2 = 1) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (D : RealData (trunk ea trkX0 L) fs c) :
    HasHiggsWitness fs c ∨ TrkPat.MixedAt _ D (ea.nodes.length + L) := by
  rcases (trk_X0R hA0 hn hL).uni_or_mixed D with hu | ⟨v, hv, hm⟩
  · exact Or.inl (TrkPat.witness _ D hfs hff hu trkD4W)
  · have hk := trk_mixed_kind ((trk_X0R hA0 hn hL).nlt v hv) hm
    change v < 5 at hv
    change TrkPat.MixedAt _ D (if v = 4 then ea.nodes.length + L - 1 else ea.nodes.length + L + v)
      at hm
    change kindAt _ (if v = 4 then ea.nodes.length + L - 1 else ea.nodes.length + L + v) = _ at hk
    match v, hv with
    | 0, _ => exact Or.inr hm
    | 1, _ => simp only [if_neg (show (1 : Nat) ≠ 4 by decide), trk_kind_right] at hk
              exact absurd hk (by decide)
    | 2, _ => simp only [if_neg (show (2 : Nat) ≠ 4 by decide), trk_kind_right] at hk
              exact absurd hk (by decide)
    | 3, _ => simp only [if_neg (show (3 : Nat) ≠ 4 by decide), trk_kind_right] at hk
              exact absurd hk (by decide)
    | 4, _ => simp only [↓reduceIte] at hk; rw [trk_X0R_kindU hA0 hn hL] at hk
              exact absurd hk (by decide)

/-- `SO(8) – SO(8)` with `D̃` ends. -/
theorem trk_case_Doo {ea eb : Skeleton} (A : TrkDEnd ea) (B : TrkDEnd eb) (k : Nat)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (D : RealData (trunk ea eb (2 * k + 1)) fs c) :
    HasHiggsWitness fs c ∨ ∃ i, TrkPat.MixedAt _ D i := by
  rcases (trk_DooPat A B k).uni_or_mixed D with hu | ⟨v, _, hm⟩
  · exact Or.inl (trk_Doo_witness A B k hfs hff D hu)
  · exact Or.inr ⟨_, hm⟩

theorem trk_mem3 {x : Skeleton} (h : x ∈ [trkX0, trkE1, trkE4]) : x = trkX0 ∨ x = trkE1 ∨ x = trkE4 := by
  simpa using h

/-- **Every `FFTrunk` member**: witness, or a mixed pattern node, or a `USp(6)`-end family. -/
theorem trk_cases (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hT : FFTrunk fs c) :
    HasHiggsWitness fs c ∨
    (∃ eb L, ((eb ∈ ffSO8 ∧ L % 2 = 1) ∨ (eb ∈ ffUSp6 ∧ L % 2 = 0)) ∧
      ∃ D : RealData (trunk trkX0 eb L) fs c, TrkPat.MixedAt _ D 0) ∨
    (∃ ea ∈ [trkE1, trkE4], ∃ L, L % 2 = 1 ∧
      ∃ D : RealData (trunk ea trkX0 L) fs c, TrkPat.MixedAt _ D (ea.nodes.length + L)) ∨
    (∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ [trkE1, trkE4], ∃ k,
      ∃ D : RealData (trunk ea eb (2 * k + 1)) fs c, ∃ i, TrkPat.MixedAt _ D i) ∨
    (∃ ea ∈ [trkE1, trkE4], ∃ eb ∈ ffUSp6, ∃ L, L % 2 = 0 ∧ Realizes (trunk ea eb L) fs c) := by
  obtain ⟨ea, hea, L, h⟩ := hT
  rw [trk_ffSO8Exo] at hea
  rcases h with ⟨eb, heb, hL, hR⟩ | ⟨eb, heb, hL, hR⟩
  · -- `SO(8) – SO(8)`, `L` odd
    obtain ⟨D⟩ := realData_of hR
    have heb' := heb
    rw [trk_ffSO8] at heb'
    rcases trk_mem3 hea with rfl | rfl | rfl
    · have hB0 : kindAt eb 0 = kc (L + 1) := by
        unfold kc; rw [if_pos (by omega)]
        rcases trk_mem3 heb' with rfl | rfl | rfl <;> rfl
      have hb : 0 < eb.nodes.length := by rcases trk_mem3 heb' with rfl | rfl | rfl <;> decide
      rcases trk_case_X0L hB0 hb hfs hff D with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨eb, L, Or.inl ⟨heb, hL⟩, D, h⟩)
    all_goals
      rcases trk_mem3 heb' with rfl | rfl | rfl
      · rcases trk_case_X0R rfl (by decide) hL hfs hff D with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl ⟨_, by simp, L, hL, D, h⟩))
      all_goals
        obtain ⟨k, rfl⟩ : ∃ k, L = 2 * k + 1 := ⟨L / 2, by omega⟩
        first
        | (rcases trk_case_Doo trk_E1_DEnd trk_E1_DEnd k hfs hff D with h | h
           · exact Or.inl h
           · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by simp, _, by simp, k, D, h⟩))))
        | (rcases trk_case_Doo trk_E1_DEnd trk_E4_DEnd k hfs hff D with h | h
           · exact Or.inl h
           · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by simp, _, by simp, k, D, h⟩))))
        | (rcases trk_case_Doo trk_E4_DEnd trk_E1_DEnd k hfs hff D with h | h
           · exact Or.inl h
           · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by simp, _, by simp, k, D, h⟩))))
        | (rcases trk_case_Doo trk_E4_DEnd trk_E4_DEnd k hfs hff D with h | h
           · exact Or.inl h
           · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by simp, _, by simp, k, D, h⟩))))
  · -- `SO(8) – USp(6)`, `L` even
    obtain ⟨hk0, hb⟩ := trk_ffUSp6_kind eb heb
    rcases trk_mem3 hea with rfl | rfl | rfl
    · obtain ⟨D⟩ := realData_of hR
      have hB0 : kindAt eb 0 = kc (L + 1) := by
        rw [hk0]; unfold kc; rw [if_neg (by omega)]
      rcases trk_case_X0L hB0 hb hfs hff D with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨eb, L, Or.inr ⟨heb, hL⟩, D, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by simp, eb, heb, L, hL, hR⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by simp, eb, heb, L, hL, hR⟩)))

end

end N2.HU
