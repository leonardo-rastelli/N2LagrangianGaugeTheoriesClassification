import N2Classification.Higgsless.Cover.FinIrrFam
import N2Classification.Catalogue.Iso

/-!
# Operations on skeleton isomorphisms (`sko_`)

* `sko_trans`: composition of `SkMap`s (the source edges have their ends in range);
* `sko_att`: an isomorphism of `s` and one of the gadget `g` extend to the attachments
  `faAtt s g E → faAtt t h E'`, the junction edge `E` being mapped (and reversed if `bE`).
-/

namespace N2.HU
open Semisimple Catalogue Higgsless Quiver

theorem sko_flip_flip (e : Edge) : flipE (flipE e) = e := by cases e; rfl

theorem sko_trans {s s' s'' : Skeleton} {σ τ σ' τ' : Nat → Nat} {fl fl' : Edge → Bool}
    (H : N2.Catalogue.SkMap s s' σ τ fl) (H' : N2.Catalogue.SkMap s' s'' σ' τ' fl')
    (hE : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length) :
    N2.Catalogue.SkMap s s'' (fun i => σ' (σ i)) (fun j => τ (τ' j))
      (fun e => (fl e) != (fl' (imgE σ fl e))) := by
  have hl := H.len
  refine ⟨H'.len.trans hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; have := H'.ltσ (σ i) (hl ▸ H.ltσ i hi); rwa [hl] at this
  · intro j hj; exact H.ltτ _ (by have := H'.ltτ j (hl ▸ hj); rwa [hl] at this)
  · intro i hi
    show τ (τ' (σ' (σ i))) = i
    rw [H'.inv₁ (σ i) (hl ▸ H.ltσ i hi), H.inv₁ i hi]
  · intro j hj
    show σ' (σ (τ (τ' j))) = j
    have h1 := H'.ltτ j (hl ▸ hj); rw [hl] at h1
    rw [H.inv₂ _ h1, H'.inv₂ j (hl ▸ hj)]
  · intro i hi
    show kindAt s'' (σ' (σ i)) = kindAt s i
    rw [H'.kind (σ i) (hl ▸ H.ltσ i hi), H.kind i hi]
  · intro i hi
    show (s''.nodes.getD (σ' (σ i)) dfltNode).residual = _
    rw [H'.res (σ i) (hl ▸ H.ltσ i hi), H.res i hi]
  · refine H'.edges.trans ?_
    have := H.edges.map (imgE σ' fl')
    refine this.trans ?_
    rw [List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun e _ => ?_)
    show imgE σ' fl' (imgE σ fl e) = imgE (fun i => σ' (σ i)) _ e
    cases h1 : fl e
    · have e1 : imgE σ fl e = mapE σ e := by unfold imgE; simp [h1]
      cases h2 : fl' (mapE σ e) <;> simp [imgE, h1, h2, mapE, flipE]
    · have e1 : imgE σ fl e = flipE (mapE σ e) := by unfold imgE; simp [h1]
      cases h2 : fl' (flipE (mapE σ e)) <;> simp [imgE, h1, h2, mapE, flipE] <;>
        simp [mapE, flipE] at h2 <;> simp [h2]
  · intro e he hfl
    by_cases h1 : fl e = true
    · exact H.flip e he h1
    · have h2 : fl' (imgE σ fl e) = true := by
        cases hh : fl' (imgE σ fl e)
        · simp [hh] at hfl; exact absurd hfl h1
        · rfl
      have hm : imgE σ fl e ∈ s'.edges := H.edges.mem_iff.mpr (List.mem_map_of_mem he)
      have := H'.flip _ hm h2
      have e1 : imgE σ fl e = mapE σ e := by unfold imgE; simp [h1]
      rw [e1] at this
      obtain ⟨ha, hb⟩ := hE e he
      rw [← H.kind _ ha, ← H.kind _ hb]
      exact this

/-! ## Attachments -/

theorem sko_getD_lt {α : Type} (l m : List α) (d : α) {i : Nat} (h : i < l.length) :
    (l ++ m).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem sko_getD_ge {α : Type} (l m : List α) (d : α) (j : Nat) :
    (l ++ m).getD (l.length + j) d = m.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem sko_att_node_lt (s g : Skeleton) (E : Edge) {i : Nat} (h : i < s.nodes.length) :
    (faAtt s g E).nodes.getD i dfltNode = s.nodes.getD i dfltNode := sko_getD_lt _ _ _ h

theorem sko_att_node_ge (s g : Skeleton) (E : Edge) (j : Nat) :
    (faAtt s g E).nodes.getD (s.nodes.length + j) dfltNode = g.nodes.getD j dfltNode :=
  sko_getD_ge _ _ _ j

theorem sko_att_kind_lt (s g : Skeleton) (E : Edge) {i : Nat} (h : i < s.nodes.length) :
    kindAt (faAtt s g E) i = kindAt s i := by
  unfold kindAt; exact congrArg Node.k (sko_att_node_lt s g E h)

theorem sko_att_kind_ge (s g : Skeleton) (E : Edge) (j : Nat) :
    kindAt (faAtt s g E) (s.nodes.length + j) = kindAt g j := by
  unfold kindAt; exact congrArg Node.k (sko_att_node_ge s g E j)

/-- The extended node map. -/
def skoS (n : Nat) (σ σg : Nat → Nat) (i : Nat) : Nat := if i < n then σ i else n + σg (i - n)

/-- The extended flip function. -/
def skoF (n : Nat) (fl flg : Edge → Bool) (bE : Bool) (X : Edge) : Bool :=
  if X.a < n ∧ X.b < n then fl X
  else if n ≤ X.a ∧ n ≤ X.b then flg { X with a := X.a - n, b := X.b - n } else bE

/-- **Isomorphisms extend to attachments.**  The junction `E` joins `s` and `g`; its image is
reversed if `bE`. -/
theorem sko_att {s t g h : Skeleton} {σ τ σg τg : Nat → Nat} {fl flg : Edge → Bool}
    (H : N2.Catalogue.SkMap s t σ τ fl) (Hg : N2.Catalogue.SkMap g h σg τg flg)
    (hs : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length)
    (E : Edge) (bE : Bool)
    (hE : (E.a < s.nodes.length ∧ s.nodes.length ≤ E.b) ∨
      (E.b < s.nodes.length ∧ s.nodes.length ≤ E.a))
    (hbE : bE = true → kindAt (faAtt s g E) E.a ≠ .so4 ∧ kindAt (faAtt s g E) E.b ≠ .so4) :
    N2.Catalogue.SkMap (faAtt s g E)
      (faAtt t h (imgE (skoS s.nodes.length σ σg) (fun _ => bE) E))
      (skoS s.nodes.length σ σg) (skoS s.nodes.length τ τg)
      (skoF s.nodes.length fl flg bE) := by
  have hl := H.len
  have hlg := Hg.len
  have hN : (faAtt s g E).nodes.length = s.nodes.length + g.nodes.length := by simp [faAtt]
  refine ⟨by simp [faAtt, hl, hlg], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hN] at hi ⊢; unfold skoS; split
    · rename_i h1; have := H.ltσ i h1; omega
    · have := Hg.ltσ (i - s.nodes.length) (by omega); omega
  · intro i hi; rw [hN] at hi ⊢; unfold skoS; split
    · rename_i h1; have := H.ltτ i h1; omega
    · have := Hg.ltτ (i - s.nodes.length) (by omega); omega
  · intro i hi; rw [hN] at hi; unfold skoS
    by_cases h1 : i < s.nodes.length
    · rw [if_pos h1, if_pos (H.ltσ i h1), H.inv₁ i h1]
    · rw [if_neg h1, if_neg (by omega), Nat.add_sub_cancel_left,
        Hg.inv₁ _ (by omega)]; omega
  · intro i hi; rw [hN] at hi; unfold skoS
    by_cases h1 : i < s.nodes.length
    · rw [if_pos h1, if_pos (H.ltτ i h1), H.inv₂ i h1]
    · rw [if_neg h1, if_neg (by omega), Nat.add_sub_cancel_left,
        Hg.inv₂ _ (by omega)]; omega
  · intro i hi; rw [hN] at hi; unfold skoS
    by_cases h1 : i < s.nodes.length
    · rw [if_pos h1, sko_att_kind_lt _ _ _ h1,
        sko_att_kind_lt _ _ _ (by rw [hl]; exact H.ltσ i h1), H.kind i h1]
    · rw [if_neg h1]
      have e1 : i = s.nodes.length + (i - s.nodes.length) := by omega
      rw [← hl, sko_att_kind_ge]
      conv => rhs; rw [e1, sko_att_kind_ge]
      rw [hl]; exact Hg.kind _ (by omega)
  · intro i hi; rw [hN] at hi; unfold skoS
    by_cases h1 : i < s.nodes.length
    · rw [if_pos h1, sko_att_node_lt _ _ _ h1,
        sko_att_node_lt _ _ _ (by rw [hl]; exact H.ltσ i h1), H.res i h1]
    · rw [if_neg h1]
      have e1 : i = s.nodes.length + (i - s.nodes.length) := by omega
      rw [← hl, sko_att_node_ge]
      conv => rhs; rw [e1, sko_att_node_ge]
      rw [hl]; exact Hg.res _ (by omega)
  · -- edges
    have hE' : ¬ (E.a < s.nodes.length ∧ E.b < s.nodes.length) ∧
        ¬ (s.nodes.length ≤ E.a ∧ s.nodes.length ≤ E.b) := by
      rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega
    show (t.edges ++ _ :: h.edges.map (faShE t.nodes.length)).Perm
      ((s.edges ++ E :: g.edges.map (faShE s.nodes.length)).map _)
    rw [List.map_append, List.map_cons, List.map_map]
    refine List.Perm.append ?_ ?_
    · refine H.edges.trans (List.Perm.of_eq (List.map_congr_left fun e he => ?_))
      obtain ⟨ha, hb⟩ := hs e he
      show imgE σ fl e = imgE _ _ e
      have f : skoF s.nodes.length fl flg bE e = fl e := by unfold skoF; rw [if_pos ⟨ha, hb⟩]
      have m : mapE (skoS s.nodes.length σ σg) e = mapE σ e := by
        unfold mapE skoS; rw [if_pos ha, if_pos hb]
      unfold imgE; rw [f, m]
    · have e0 : imgE (skoS s.nodes.length σ σg) (skoF s.nodes.length fl flg bE) E =
          imgE (skoS s.nodes.length σ σg) (fun _ => bE) E := by
        unfold imgE skoF; rw [if_neg hE'.1, if_neg hE'.2]
      rw [e0]
      refine List.Perm.cons _ ?_
      refine (Hg.edges.map (faShE t.nodes.length)).trans ?_
      rw [List.map_map]
      refine List.Perm.of_eq (List.map_congr_left fun e _ => ?_)
      show faShE t.nodes.length (imgE σg flg e) = imgE _ _ (faShE s.nodes.length e)
      have f1 : skoF s.nodes.length fl flg bE (faShE s.nodes.length e) = flg e := by
        unfold skoF faShE
        rw [if_neg (by simp), if_pos (by simp)]
        simp
      have s1 : ∀ x, skoS s.nodes.length σ σg (x + s.nodes.length) = σg x + t.nodes.length := by
        intro x; unfold skoS; rw [if_neg (by omega), Nat.add_sub_cancel, hl]; omega
      unfold imgE; rw [f1]
      cases flg e <;> simp [mapE, flipE, faShE, s1]
  · intro X hX hfl
    have hX' : X ∈ s.edges ∨ X = E ∨ X ∈ g.edges.map (faShE s.nodes.length) := by
      have : X ∈ s.edges ++ E :: g.edges.map (faShE s.nodes.length) := hX
      simpa using this
    rcases hX' with h1 | h1 | h1
    · obtain ⟨ha, hb⟩ := hs X h1
      have : fl X = true := by unfold skoF at hfl; rwa [if_pos ⟨ha, hb⟩] at hfl
      rw [sko_att_kind_lt _ _ _ ha, sko_att_kind_lt _ _ _ hb]
      exact H.flip X h1 this
    · subst h1
      have hE' : ¬ (X.a < s.nodes.length ∧ X.b < s.nodes.length) ∧
          ¬ (s.nodes.length ≤ X.a ∧ s.nodes.length ≤ X.b) := by
        rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega
      unfold skoF at hfl; rw [if_neg hE'.1, if_neg hE'.2] at hfl
      exact hbE hfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      have f1 : skoF s.nodes.length fl flg bE (faShE s.nodes.length e) = flg e := by
        unfold skoF faShE
        rw [if_neg (by simp), if_pos (by simp)]
        simp
      rw [f1] at hfl
      have := Hg.flip e he hfl
      show kindAt _ (e.a + s.nodes.length) ≠ _ ∧ kindAt _ (e.b + s.nodes.length) ≠ _
      rw [Nat.add_comm e.a, Nat.add_comm e.b, sko_att_kind_ge, sko_att_kind_ge]
      exact this

end N2.HU
