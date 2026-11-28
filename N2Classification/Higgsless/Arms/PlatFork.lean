import N2Classification.Higgsless.Arms.PlatWord

/-!
# A branching gadget on a plateau word (`plw_fork`)

The `D`-shape analogue of `plw_main`: a rooted skeleton `gF` (the centre of a `D` shape with its
two leaves) followed by the path word `trunk ++ B` is the `c = 6` chain in attachment form.

* `sko_swap`: `faAtt s g E ≅ faAtt g s E'` (the two blocks exchanged);
* `sko_assoc`: `faAtt s (faAtt g h E₂) E₁ = faAtt (faAtt s g E₁) h (faShE |s| E₂)`;
* **`plw_fork`**: `faAtt gF (pSk (pskTW L ra rb ++ B) …) ⟨0, |gF|, jA, □⟩ ≅
  faAtt (faAtt (faTrunk6 L ra rb) gA …) gB …`, given isomorphisms `gF ≅ gA`, `pSk B ≅ gB` fixing
  the roots.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **The two blocks of an attachment exchanged.** -/
theorem sko_swap (s g : Skeleton) (E : Edge)
    (hs : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length)
    (hEa : E.a < s.nodes.length) (hEb : s.nodes.length ≤ E.b) :
    N2.Catalogue.SkMap (faAtt s g E)
      (faAtt g s ⟨E.a + g.nodes.length, E.b - s.nodes.length, E.ra, E.rb, E.half⟩)
      (fun i => if i < s.nodes.length then i + g.nodes.length else i - s.nodes.length)
      (fun j => if j < g.nodes.length then j + s.nodes.length else j - g.nodes.length)
      (fun _ => false) := by
  have hN : (faAtt s g E).nodes.length = s.nodes.length + g.nodes.length := by simp [faAtt]
  refine ⟨by simp [faAtt]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hN] at hi ⊢
    show (if i < s.nodes.length then i + g.nodes.length else i - s.nodes.length) < _
    split <;> omega
  · intro i hi; rw [hN] at hi ⊢
    show (if i < g.nodes.length then i + s.nodes.length else i - g.nodes.length) < _
    split <;> omega
  · intro i hi; rw [hN] at hi; try dsimp only
    by_cases h : i < s.nodes.length
    · rw [if_pos h, if_neg (by omega)]; omega
    · rw [if_neg h, if_pos (by omega)]; omega
  · intro i hi; rw [hN] at hi; try dsimp only
    by_cases h : i < g.nodes.length
    · rw [if_pos h, if_neg (by omega)]; omega
    · rw [if_neg h, if_pos (by omega)]; omega
  · intro i hi; rw [hN] at hi; try dsimp only
    by_cases h : i < s.nodes.length
    · rw [if_pos h, show i + g.nodes.length = g.nodes.length + i by omega, sko_att_kind_ge,
        sko_att_kind_lt _ _ _ h]
    · rw [if_neg h, sko_att_kind_lt _ _ _ (by omega)]
      have : i = s.nodes.length + (i - s.nodes.length) := by omega
      conv => rhs; rw [this]
      rw [sko_att_kind_ge]
  · intro i hi; rw [hN] at hi; try dsimp only
    by_cases h : i < s.nodes.length
    · rw [if_pos h, show i + g.nodes.length = g.nodes.length + i by omega, sko_att_node_ge,
        sko_att_node_lt _ _ _ h]
    · rw [if_neg h, sko_att_node_lt _ _ _ (by omega)]
      have : i = s.nodes.length + (i - s.nodes.length) := by omega
      conv => rhs; rw [this]
      rw [sko_att_node_ge]
  · have himg : ∀ e : Edge, imgE (fun i => if i < s.nodes.length then i + g.nodes.length
        else i - s.nodes.length) (fun _ => false) e =
        mapE (fun i => if i < s.nodes.length then i + g.nodes.length else i - s.nodes.length) e :=
      fun e => by simp [imgE]
    show (g.edges ++ _ :: s.edges.map (faShE g.nodes.length)).Perm
      ((s.edges ++ E :: g.edges.map (faShE s.nodes.length)).map _)
    rw [List.map_append, List.map_cons, List.map_map]
    have e1 : s.edges.map (imgE (fun i => if i < s.nodes.length then i + g.nodes.length
        else i - s.nodes.length) (fun _ => false)) = s.edges.map (faShE g.nodes.length) := by
      apply List.map_congr_left
      intro e he
      rw [himg]
      obtain ⟨h1, h2⟩ := hs e he
      simp only [mapE, faShE, if_pos h1, if_pos h2]
    have e2 : g.edges.map (imgE (fun i => if i < s.nodes.length then i + g.nodes.length
        else i - s.nodes.length) (fun _ => false) ∘ faShE s.nodes.length) = g.edges := by
      conv => rhs; rw [← List.map_id g.edges]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp_apply, himg, mapE, faShE, id,
        if_neg (show ¬ (e.a + s.nodes.length < s.nodes.length) by omega),
        if_neg (show ¬ (e.b + s.nodes.length < s.nodes.length) by omega), Nat.add_sub_cancel]
    have e3 : imgE (fun i => if i < s.nodes.length then i + g.nodes.length
        else i - s.nodes.length) (fun _ => false) E =
        ⟨E.a + g.nodes.length, E.b - s.nodes.length, E.ra, E.rb, E.half⟩ := by
      rw [himg]; simp only [mapE, if_pos hEa, if_neg (show ¬ (E.b < s.nodes.length) by omega)]
    rw [e1, e2, e3]
    exact List.perm_append_comm.trans List.perm_middle.symm
  · intro e _ h; cases h

/-- **Attachments are associative.** -/
theorem sko_assoc (s g h : Skeleton) (E1 E2 : Edge) :
    faAtt s (faAtt g h E2) E1 = faAtt (faAtt s g E1) h (faShE s.nodes.length E2) := by
  have hc : h.edges.map (faShE s.nodes.length ∘ faShE g.nodes.length) =
      h.edges.map (faShE (s.nodes ++ g.nodes).length) := by
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, faShE, List.length_append]
    congr 1 <;> omega
  simp only [faAtt, List.append_assoc, List.map_append, List.map_cons, List.map_map,
    List.cons_append, hc]

/-- The edges of an attachment stay in range. -/
theorem sko_att_edge_lt {s g : Skeleton} {E : Edge}
    (hs : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length)
    (hg : ∀ e ∈ g.edges, e.a < g.nodes.length ∧ e.b < g.nodes.length)
    (hE : E.a < s.nodes.length + g.nodes.length ∧ E.b < s.nodes.length + g.nodes.length) :
    ∀ e ∈ (faAtt s g E).edges, e.a < (faAtt s g E).nodes.length ∧
      e.b < (faAtt s g E).nodes.length := by
  intro e he
  have hN : (faAtt s g E).nodes.length = s.nodes.length + g.nodes.length := by simp [faAtt]
  rw [hN]
  have he' : e ∈ s.edges ++ E :: g.edges.map (faShE s.nodes.length) := he
  rcases List.mem_append.mp he' with h | h
  · have := hs e h; omega
  · rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hE
    · obtain ⟨e', he'', rfl⟩ := List.mem_map.mp h
      have := hg e' he''
      simp only [faShE]; omega

/-- **A rooted skeleton followed by a plateau word is a `c = 6` chain** (in attachment form). -/
theorem plw_fork {B : List (Kind × Nat)} {rB : List (Rep × Rep)} (jA jB : Rep) (L ra rb : Nat)
    {gF gA gB : Skeleton} {σA τA σB τB : Nat → Nat} {flA flB : Edge → Bool}
    (hF : ∀ e ∈ gF.edges, e.a < gF.nodes.length ∧ e.b < gF.nodes.length)
    (hF0 : 0 < gF.nodes.length)
    (HA : N2.Catalogue.SkMap gF gA σA τA flA) (h0 : σA 0 = 0)
    (hlenB : 0 < B.length) (hrootB : (B.getD 0 pnD).1 ≠ .so4)
    (HB : N2.Catalogue.SkMap (pSk B rB) gB σB τB flB) (h0B : σB 0 = 0) :
    ∃ σ τ fl, N2.Catalogue.SkMap
      (faAtt gF (pSk (pskTW L ra rb ++ B) (pskTR L ++ (.F, jB) :: rB))
        ⟨0, gF.nodes.length, jA, .F, true⟩)
      (faAtt (faAtt (faTrunk6 L ra rb) gA ⟨2 * L + 1, 0, jA, .F, true⟩) gB
        ⟨gF.nodes.length + 2 * L + 1, 2 * L, jB, .F, true⟩) σ τ fl := by
  have hTl : (pskTW L ra rb).length = 2 * L + 1 := pskTW_len L ra rb
  have hnT : (pSk (pskTW L ra rb) (pskTR L)).nodes.length = 2 * L + 1 := by rw [psk_len, hTl]
  have e1 := psk_append (pskTW L ra rb) B (pskTR L) rB (.F, jB) (by rw [hTl]; omega) hlenB
    (by rw [hTl, pskTR_len]; omega)
    (by rw [hTl]; exact pskTW_ne L ra rb (by omega))
  rw [e1, sko_assoc, hTl]
  -- the fork and the trunk
  have H1 := sko_swap gF (pSk (pskTW L ra rb) (pskTR L)) ⟨0, gF.nodes.length, jA, .F, true⟩ hF
    hF0 (Nat.le_refl _)
  have H2 := sko_att (psk_trunk L ra rb) HA (psk_edge_lt _ _)
    ⟨0 + (pSk (pskTW L ra rb) (pskTR L)).nodes.length, gF.nodes.length - gF.nodes.length,
      jA, .F, true⟩ false
    (Or.inr ⟨by rw [hnT]; show gF.nodes.length - gF.nodes.length < _; omega,
      by show _ ≤ 0 + _; omega⟩) (fun h => by cases h)
  have eE : imgE (skoS (pSk (pskTW L ra rb) (pskTR L)).nodes.length id σA) (fun _ => false)
      ⟨0 + (pSk (pskTW L ra rb) (pskTR L)).nodes.length, gF.nodes.length - gF.nodes.length,
        jA, .F, true⟩ = ⟨2 * L + 1, 0, jA, .F, true⟩ := by
    rw [hnT]
    show (⟨skoS (2 * L + 1) id σA (0 + (2 * L + 1)),
      skoS (2 * L + 1) id σA (gF.nodes.length - gF.nodes.length), jA, .F, true⟩ : Edge) = _
    unfold skoS
    rw [if_neg (by omega), if_pos (by omega), show 0 + (2 * L + 1) - (2 * L + 1) = 0 by omega, h0,
      Nat.sub_self]
    rfl
  rw [eE] at H2
  have hFT : ∀ e ∈ (faAtt gF (pSk (pskTW L ra rb) (pskTR L))
      ⟨0, gF.nodes.length, jA, .F, true⟩).edges,
      e.a < (faAtt gF (pSk (pskTW L ra rb) (pskTR L)) ⟨0, gF.nodes.length, jA, .F, true⟩).nodes.length ∧
      e.b < (faAtt gF (pSk (pskTW L ra rb) (pskTR L)) ⟨0, gF.nodes.length, jA, .F, true⟩).nodes.length :=
    sko_att_edge_lt hF (psk_edge_lt _ _) ⟨by show 0 < _; omega, by rw [hnT]; show gF.nodes.length < _; omega⟩
  have HP := sko_trans H1 H2 hFT
  have hnP : (faAtt gF (pSk (pskTW L ra rb) (pskTR L))
      ⟨0, gF.nodes.length, jA, .F, true⟩).nodes.length = gF.nodes.length + (2 * L + 1) := by
    show (gF.nodes ++ _).length = _
    rw [List.length_append, hnT]
  have h3 := sko_att HP HB hFT
    (faShE gF.nodes.length ⟨2 * L + 1 - 1, 2 * L + 1, .F, jB, true⟩) true
    (Or.inl ⟨by rw [hnP]; show 2 * L + 1 - 1 + gF.nodes.length < _; omega,
      by rw [hnP]; show _ ≤ 2 * L + 1 + gF.nodes.length; omega⟩)
    (fun _ => by
      constructor
      · show kindAt _ (2 * L + 1 - 1 + gF.nodes.length) ≠ _
        rw [sko_att_kind_lt _ _ _ (by rw [hnP]; omega),
          show 2 * L + 1 - 1 + gF.nodes.length = gF.nodes.length + 2 * L by omega,
          sko_att_kind_ge, psk_kind]
        exact pskTW_ne L ra rb (by omega)
      · show kindAt _ (2 * L + 1 + gF.nodes.length) ≠ _
        have : 2 * L + 1 + gF.nodes.length =
            (faAtt gF (pSk (pskTW L ra rb) (pskTR L))
              ⟨0, gF.nodes.length, jA, .F, true⟩).nodes.length + 0 := by rw [hnP]; omega
        rw [this, sko_att_kind_ge, psk_kind]
        exact hrootB)
  have eE2 : imgE (skoS (faAtt gF (pSk (pskTW L ra rb) (pskTR L))
      ⟨0, gF.nodes.length, jA, .F, true⟩).nodes.length
      (fun i => skoS (pSk (pskTW L ra rb) (pskTR L)).nodes.length id σA
        (if i < gF.nodes.length then i + (pSk (pskTW L ra rb) (pskTR L)).nodes.length
          else i - gF.nodes.length)) σB) (fun _ => true)
      (faShE gF.nodes.length ⟨2 * L + 1 - 1, 2 * L + 1, .F, jB, true⟩) =
      ⟨gF.nodes.length + 2 * L + 1, 2 * L, jB, .F, true⟩ := by
    rw [hnP, hnT]
    simp only [imgE, mapE, flipE, faShE, if_true]
    have a1 : skoS (gF.nodes.length + (2 * L + 1))
        (fun i => skoS (2 * L + 1) id σA
          (if i < gF.nodes.length then i + (2 * L + 1) else i - gF.nodes.length)) σB
        (2 * L + 1 + gF.nodes.length) = gF.nodes.length + 2 * L + 1 := by
      unfold skoS
      rw [if_neg (by omega),
        show 2 * L + 1 + gF.nodes.length - (gF.nodes.length + (2 * L + 1)) = 0 by omega, h0B]
      omega
    have a2 : skoS (gF.nodes.length + (2 * L + 1))
        (fun i => skoS (2 * L + 1) id σA
          (if i < gF.nodes.length then i + (2 * L + 1) else i - gF.nodes.length)) σB
        (2 * L + 1 - 1 + gF.nodes.length) = 2 * L := by
      show (if 2 * L + 1 - 1 + gF.nodes.length < gF.nodes.length + (2 * L + 1) then
        skoS (2 * L + 1) id σA (if 2 * L + 1 - 1 + gF.nodes.length < gF.nodes.length then
          2 * L + 1 - 1 + gF.nodes.length + (2 * L + 1)
          else 2 * L + 1 - 1 + gF.nodes.length - gF.nodes.length) else _) = _
      rw [if_pos (by omega), if_neg (by omega)]
      unfold skoS
      rw [if_pos (by omega)]
      show 2 * L + 1 - 1 + gF.nodes.length - gF.nodes.length = 2 * L
      omega
    rw [a1, a2]
  rw [eE2] at h3
  exact ⟨_, _, _, h3⟩

end N2.HU
