import N2Classification.Higgsless.Arms.PSk

/-!
# Plateau words are `c = 6` chains (`plw_`)

**`plw_main`**: the path word `Ar ++ trunk ++ B` (a reversed end gadget, the `USp(6) – SO(8)`
chain, an end gadget) is isomorphic to `faAtt (faAtt (faTrunk6 …) gA …) gB …`, given
isomorphisms of the two gadget words with `gA`, `gB` fixing the roots.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- No two adjacent `so4` nodes. -/
def pskNoSo (ns : List (Kind × Nat)) : Prop :=
  ∀ e, e + 1 < ns.length → ¬ ((ns.getD e pnD).1 = .so4 ∧ (ns.getD (e + 1) pnD).1 = .so4)

theorem plw_swap_rev (rs : List (Rep × Rep)) :
    (rs.reverse.map Prod.swap).reverse.map Prod.swap = rs := by
  have : (Prod.swap ∘ Prod.swap : Rep × Rep → Rep × Rep) = id := by funext x; rfl
  rw [← List.map_reverse, List.reverse_reverse, List.map_map, this, List.map_id]

theorem plw_noso_trunk (L ra rb : Nat) : pskNoSo (pskTW L ra rb).reverse := by
  intro e he h
  rw [List.length_reverse, pskTW_len] at he
  rw [psk_getD_rev _ _ (by rw [pskTW_len]; omega)] at h
  exact pskTW_ne L ra rb (by rw [pskTW_len]; omega) h.1

/-- The reversed trunk word is `faTrunk6`, the first node going to `2L`. -/
theorem plw_trunk_rev (L ra rb : Nat) :
    ∃ σ τ fl, N2.Catalogue.SkMap
      (pSk (pskTW L ra rb).reverse ((pskTR L).reverse.map Prod.swap)) (faTrunk6 L ra rb) σ τ fl ∧
      σ 0 = 2 * L ∧ σ (2 * L) = 0 := by
  have h1 := psk_rev (pskTW L ra rb).reverse ((pskTR L).reverse.map Prod.swap)
    (by simp [pskTW_len, pskTR_len]) (plw_noso_trunk L ra rb)
  rw [List.reverse_reverse, plw_swap_rev] at h1
  refine ⟨_, _, _, sko_trans h1 (psk_trunk L ra rb) (psk_edge_lt _ _), ?_, ?_⟩
  · show id ((pskTW L ra rb).reverse.length - 1 - 0) = 2 * L
    simp [pskTW_len]
  · show id ((pskTW L ra rb).reverse.length - 1 - 2 * L) = 0
    simp [pskTW_len]

/-- The reversed gadget followed by the trunk. -/
theorem plw_P1 {Ar : List (Kind × Nat)} {rAr : List (Rep × Rep)} (jA : Rep) (L ra rb : Nat)
    {gA : Skeleton} {σA τA : Nat → Nat} {flA : Edge → Bool}
    (hlen : 0 < Ar.length) (hr : rAr.length = Ar.length - 1) (hno : pskNoSo Ar)
    (hroot : (Ar.getD (Ar.length - 1) pnD).1 ≠ .so4)
    (HA : N2.Catalogue.SkMap (pSk Ar.reverse (rAr.reverse.map Prod.swap)) gA σA τA flA)
    (h0 : σA 0 = 0) :
    ∃ σ τ fl, N2.Catalogue.SkMap (pSk (Ar ++ pskTW L ra rb) (rAr ++ (jA, .F) :: pskTR L))
      (faAtt (faTrunk6 L ra rb) gA ⟨2 * L + 1, 0, jA, .F, true⟩) σ τ fl ∧
      σ (Ar.length + 2 * L) = 2 * L := by
  have hno' : pskNoSo (Ar ++ pskTW L ra rb) := by
    intro e he h
    rw [List.length_append, pskTW_len] at he
    by_cases h1 : e + 1 < Ar.length
    · rw [sko_getD_lt _ _ _ (by omega), sko_getD_lt _ _ _ h1] at h; exact hno e h1 h
    · have : e + 1 = Ar.length + (e + 1 - Ar.length) := by omega
      rw [this, sko_getD_ge] at h
      exact pskTW_ne L ra rb (by omega) h.2
  have h1 := psk_rev (Ar ++ pskTW L ra rb) (rAr ++ (jA, .F) :: pskTR L)
    (by simp [pskTW_len, pskTR_len]; omega) hno'
  have e1 : (Ar ++ pskTW L ra rb).reverse = (pskTW L ra rb).reverse ++ Ar.reverse :=
    List.reverse_append
  have e2 : (rAr ++ (jA, .F) :: pskTR L).reverse.map Prod.swap =
      (pskTR L).reverse.map Prod.swap ++ (.F, jA) :: rAr.reverse.map Prod.swap := by
    simp [List.reverse_append]
  have e3 := psk_append (pskTW L ra rb).reverse Ar.reverse ((pskTR L).reverse.map Prod.swap)
    (rAr.reverse.map Prod.swap) (.F, jA) (by simp [pskTW_len]) (by simpa using hlen)
    (by simp [pskTW_len, pskTR_len])
    (by
      rw [psk_getD_rev _ _ (by simp [pskTW_len])]
      exact pskTW_ne L ra rb (by simp [pskTW_len]))
  rw [e1, e2, e3] at h1
  obtain ⟨σT, τT, flT, HT, hT0, hT1⟩ := plw_trunk_rev L ra rb
  have hnT : (pSk (pskTW L ra rb).reverse ((pskTR L).reverse.map Prod.swap)).nodes.length =
      2 * L + 1 := by rw [psk_len]; simp [pskTW_len]
  have hTl : (pskTW L ra rb).reverse.length = 2 * L + 1 := by simp [pskTW_len]
  have h2 := sko_att HT HA (psk_edge_lt _ _)
    ⟨(pskTW L ra rb).reverse.length - 1, (pskTW L ra rb).reverse.length, .F, jA, true⟩ true
    (Or.inl ⟨by rw [hnT, hTl]; show 2 * L + 1 - 1 < _; omega, by rw [hnT, hTl]; exact Nat.le_refl _⟩)
    (fun _ => by
      constructor
      · show kindAt _ ((pskTW L ra rb).reverse.length - 1) ≠ _
        rw [sko_att_kind_lt _ _ _ (by rw [hnT, hTl]; omega), psk_kind,
          psk_getD_rev _ _ (by simp [pskTW_len])]
        exact pskTW_ne L ra rb (by simp [pskTW_len])
      · show kindAt _ ((pskTW L ra rb).reverse.length) ≠ _
        have : (pskTW L ra rb).reverse.length =
            (pSk (pskTW L ra rb).reverse ((pskTR L).reverse.map Prod.swap)).nodes.length + 0 := by
          rw [hnT, hTl]
        rw [this, sko_att_kind_ge, psk_kind, psk_getD_rev _ _ hlen]
        exact hroot)
  have eE : imgE (skoS (pSk (pskTW L ra rb).reverse ((pskTR L).reverse.map Prod.swap)).nodes.length
      σT σA) (fun _ => true)
      ⟨(pskTW L ra rb).reverse.length - 1, (pskTW L ra rb).reverse.length, .F, jA, true⟩ =
      ⟨2 * L + 1, 0, jA, .F, true⟩ := by
    rw [hnT, hTl]
    show (⟨skoS (2 * L + 1) σT σA (2 * L + 1), skoS (2 * L + 1) σT σA (2 * L + 1 - 1), jA, .F, true⟩ : Edge) = _
    unfold skoS
    rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, h0, Nat.add_sub_cancel, hT1]
  rw [eE] at h2
  refine ⟨_, _, _, sko_trans h1 h2 (psk_edge_lt _ _), ?_⟩
  show skoS _ σT σA ((Ar ++ pskTW L ra rb).length - 1 - (Ar.length + 2 * L)) = 2 * L
  have : (Ar ++ pskTW L ra rb).length - 1 - (Ar.length + 2 * L) = 0 := by
    simp [pskTW_len]
  rw [this, hnT]; unfold skoS; rw [if_pos (by omega), hT0]

/-- **A plateau word is a `c = 6` chain** (in attachment form). -/
theorem plw_main {Ar B : List (Kind × Nat)} {rAr rB : List (Rep × Rep)} (jA jB : Rep)
    (L ra rb : Nat) {gA gB : Skeleton} {σA τA σB τB : Nat → Nat} {flA flB : Edge → Bool}
    (hlen : 0 < Ar.length) (hr : rAr.length = Ar.length - 1) (hno : pskNoSo Ar)
    (hroot : (Ar.getD (Ar.length - 1) pnD).1 ≠ .so4)
    (HA : N2.Catalogue.SkMap (pSk Ar.reverse (rAr.reverse.map Prod.swap)) gA σA τA flA)
    (h0 : σA 0 = 0)
    (hlenB : 0 < B.length) (hrootB : (B.getD 0 pnD).1 ≠ .so4)
    (HB : N2.Catalogue.SkMap (pSk B rB) gB σB τB flB) (h0B : σB 0 = 0) :
    ∃ σ τ fl, N2.Catalogue.SkMap
      (pSk (Ar ++ pskTW L ra rb ++ B) ((rAr ++ (jA, .F) :: pskTR L) ++ (.F, jB) :: rB))
      (faAtt (faAtt (faTrunk6 L ra rb) gA ⟨2 * L + 1, 0, jA, .F, true⟩) gB
        ⟨Ar.length + 2 * L + 1, 2 * L, jB, .F, true⟩) σ τ fl := by
  obtain ⟨σP, τP, flP, HP, hP⟩ := plw_P1 jA L ra rb hlen hr hno hroot HA h0
  have hN : (Ar ++ pskTW L ra rb).length = Ar.length + 2 * L + 1 := by
    simp [pskTW_len]; omega
  have hnP : (pSk (Ar ++ pskTW L ra rb) (rAr ++ (jA, .F) :: pskTR L)).nodes.length =
      Ar.length + 2 * L + 1 := by rw [psk_len, hN]
  have e := psk_append (Ar ++ pskTW L ra rb) B (rAr ++ (jA, .F) :: pskTR L) rB (.F, jB)
    (by rw [hN]; omega) hlenB (by simp [pskTR_len, hN]; omega)
    (by
      have : (Ar ++ pskTW L ra rb).length - 1 = Ar.length + 2 * L := by rw [hN]; omega
      rw [this, sko_getD_ge]
      exact pskTW_ne L ra rb (by omega))
  rw [e, hN]
  have h2 := sko_att HP HB (psk_edge_lt _ _)
    ⟨Ar.length + 2 * L + 1 - 1, Ar.length + 2 * L + 1, .F, jB, true⟩ true
    (Or.inl ⟨by rw [hnP]; show Ar.length + 2 * L + 1 - 1 < _; omega, by rw [hnP]; exact Nat.le_refl _⟩)
    (fun _ => by
      constructor
      · show kindAt _ (Ar.length + 2 * L + 1 - 1) ≠ _
        rw [sko_att_kind_lt _ _ _ (by rw [hnP]; omega), psk_kind,
          show Ar.length + 2 * L + 1 - 1 = Ar.length + 2 * L by omega, sko_getD_ge]
        exact pskTW_ne L ra rb (by omega)
      · show kindAt _ (Ar.length + 2 * L + 1) ≠ _
        have : Ar.length + 2 * L + 1 =
            (pSk (Ar ++ pskTW L ra rb) (rAr ++ (jA, .F) :: pskTR L)).nodes.length + 0 := by
          rw [hnP]
        rw [this, sko_att_kind_ge, psk_kind]
        exact hrootB)
  have eE : imgE (skoS (pSk (Ar ++ pskTW L ra rb) (rAr ++ (jA, .F) :: pskTR L)).nodes.length
      σP σB) (fun _ => true)
      ⟨Ar.length + 2 * L + 1 - 1, Ar.length + 2 * L + 1, .F, jB, true⟩ =
      ⟨Ar.length + 2 * L + 1, 2 * L, jB, .F, true⟩ := by
    rw [hnP]
    show (⟨skoS _ σP σB (Ar.length + 2 * L + 1), skoS _ σP σB (Ar.length + 2 * L + 1 - 1), jB, .F, true⟩ : Edge) = _
    unfold skoS
    rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, h0B,
      show Ar.length + 2 * L + 1 - 1 = Ar.length + 2 * L by omega, hP]
  rw [eE] at h2
  exact ⟨_, _, _, h2⟩

end N2.HU
