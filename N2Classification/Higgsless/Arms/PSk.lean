import N2Classification.Higgsless.Arms.SkOps
import N2Classification.Higgsless.Arms.Sk
import N2Classification.Higgsless.Affine.Cover

/-!
# Path skeleta from words (`psk_`)

`pSk ns rs`: the canonical path skeleton (`armSk`) of the word with nodes `ns` (kind, residual)
and edge irreps `rs`.
* `psk_append`: a concatenation is an attachment (`faAtt`);
* `psk_rev`: the reversed word gives an isomorphic skeleton;
* `psk_trunk`: the `USp(6) – SO(8)` word is `faTrunk6`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

abbrev pnD : Kind × Nat := (.so4, 0)
abbrev prD : Rep × Rep := (.F, .F)

/-- The path skeleton of a word. -/
def pSk (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) : Skeleton :=
  armSk ns.length (fun a => (ns.getD a pnD).1) (fun a => (ns.getD a pnD).2) (fun e => rs.getD e prD)

/-- The edge `e — e+1` of `pSk`. -/
def pskE (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) (e : Nat) : Edge :=
  if (ns.getD e pnD).1 = .so4 then ⟨e + 1, e, (rs.getD e prD).2, (rs.getD e prD).1, true⟩
  else ⟨e, e + 1, (rs.getD e prD).1, (rs.getD e prD).2, true⟩

theorem psk_map_range {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun a => f (l.getD a d)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]; rfl

theorem psk_nodes (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) :
    (pSk ns rs).nodes = ns.map fun p => ⟨p.1, 0, p.2⟩ :=
  psk_map_range ns pnD (fun p => (⟨p.1, 0, p.2⟩ : Node))

theorem psk_len (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) :
    (pSk ns rs).nodes.length = ns.length := by rw [psk_nodes]; simp

theorem psk_edges (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) :
    (pSk ns rs).edges = (List.range (ns.length - 1)).map (pskE ns rs) := rfl

theorem psk_node (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) (i : Nat) :
    (pSk ns rs).nodes.getD i dfltNode = ⟨(ns.getD i pnD).1, 0, (ns.getD i pnD).2⟩ := by
  rw [psk_nodes, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ns[i]? <;> rfl

theorem psk_kind (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) (i : Nat) :
    kindAt (pSk ns rs) i = (ns.getD i pnD).1 := by
  unfold kindAt; exact congrArg Node.k (psk_node ns rs i)

theorem psk_edge_lt (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) :
    ∀ e ∈ (pSk ns rs).edges, e.a < (pSk ns rs).nodes.length ∧ e.b < (pSk ns rs).nodes.length := by
  intro e he
  rw [psk_edges] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hi
  rw [psk_len]; unfold pskE; split <;> constructor <;> simp <;> omega

/-- **A concatenation is an attachment.** -/
theorem psk_append (ns1 ns2 : List (Kind × Nat)) (rs1 rs2 : List (Rep × Rep)) (rj : Rep × Rep)
    (h1 : 0 < ns1.length) (h2 : 0 < ns2.length) (hr : rs1.length = ns1.length - 1)
    (hso : (ns1.getD (ns1.length - 1) pnD).1 ≠ .so4) :
    pSk (ns1 ++ ns2) (rs1 ++ rj :: rs2) =
      faAtt (pSk ns1 rs1) (pSk ns2 rs2) ⟨ns1.length - 1, ns1.length, rj.1, rj.2, true⟩ := by
  have hn : (pSk (ns1 ++ ns2) (rs1 ++ rj :: rs2)).nodes =
      (pSk ns1 rs1).nodes ++ (pSk ns2 rs2).nodes := by
    rw [psk_nodes, psk_nodes, psk_nodes, List.map_append]
  have hlen : (ns1 ++ ns2).length - 1 = (ns1.length - 1) + (1 + (ns2.length - 1)) := by
    simp; omega
  have he : (pSk (ns1 ++ ns2) (rs1 ++ rj :: rs2)).edges =
      (pSk ns1 rs1).edges ++ ⟨ns1.length - 1, ns1.length, rj.1, rj.2, true⟩ ::
        (pSk ns2 rs2).edges.map (faShE (pSk ns1 rs1).nodes.length) := by
    rw [psk_edges, psk_edges, psk_edges, hlen, List.range_add, List.map_append, List.map_map,
      Nat.add_comm 1, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_map, psk_len]
    congr 1
    · apply List.map_congr_left
      intro e he
      have he' := List.mem_range.mp he
      unfold pskE
      rw [sko_getD_lt _ _ _ (by omega), sko_getD_lt _ _ _ (by omega)]
    · congr 1
      · show pskE (ns1 ++ ns2) (rs1 ++ rj :: rs2) (ns1.length - 1 + 0) = _
        unfold pskE
        rw [Nat.add_zero, sko_getD_lt _ _ _ (by omega), if_neg hso]
        have : (rs1 ++ rj :: rs2).getD (ns1.length - 1) prD = rj := by
          rw [← hr]
          have := sko_getD_ge rs1 (rj :: rs2) prD 0
          simpa using this
        rw [this]
        congr 1; omega
      · apply List.map_congr_left
        intro e _
        show pskE (ns1 ++ ns2) (rs1 ++ rj :: rs2) (ns1.length - 1 + (e + 1)) =
          faShE ns1.length (pskE ns2 rs2 e)
        have e1 : ns1.length - 1 + (e + 1) = ns1.length + e := by omega
        have e2 : ns1.length - 1 + (e + 1) = rs1.length + (e + 1) := by omega
        unfold pskE
        rw [e1, sko_getD_ge]
        have : (rs1 ++ rj :: rs2).getD (ns1.length + e) prD = rs2.getD e prD := by
          rw [← e1, e2, sko_getD_ge]; rfl
        rw [this]
        unfold faShE
        split <;> simp <;> omega
  show pSk _ _ = (⟨_, _⟩ : Skeleton)
  rw [← hn, ← he]

/-! ## Reversal -/

theorem psk_getD_rev {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse h]

theorem psk_getD_map {α β : Type} (l : List α) (f : α → β) (d : α) (d' : β) {i : Nat}
    (h : i < l.length) : (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]; rfl

/-- The flips of a reversal: the edges without an `so4` end. -/
def pskRevFl (s : Skeleton) (E : Edge) : Bool :=
  decide (kindAt s E.a ≠ .so4 ∧ kindAt s E.b ≠ .so4)

/-- **Reversal of a path word.** -/
theorem psk_rev (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) (hr : rs.length = ns.length - 1)
    (hso : ∀ e, e + 1 < ns.length →
      ¬ ((ns.getD e pnD).1 = .so4 ∧ (ns.getD (e + 1) pnD).1 = .so4)) :
    N2.Catalogue.SkMap (pSk ns rs) (pSk ns.reverse (rs.reverse.map Prod.swap))
      (fun i => ns.length - 1 - i) (fun i => ns.length - 1 - i) (pskRevFl (pSk ns rs)) := by
  have hl := psk_len ns rs
  refine ⟨by rw [psk_len, psk_len]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hl] at hi ⊢; omega
  · intro i hi; rw [hl] at hi ⊢; omega
  · intro i hi; rw [hl] at hi; show ns.length - 1 - (ns.length - 1 - i) = i; omega
  · intro i hi; rw [hl] at hi; show ns.length - 1 - (ns.length - 1 - i) = i; omega
  · intro i hi; rw [hl] at hi
    rw [psk_kind, psk_kind, psk_getD_rev _ _ (by omega)]
    congr 2; omega
  · intro i hi; rw [hl] at hi
    rw [psk_node, psk_node, psk_getD_rev _ _ (by omega)]
    have : ns.length - 1 - (ns.length - 1 - i) = i := by omega
    rw [this]
  · rw [psk_edges, psk_edges, List.map_map]
    have key : (List.range (ns.reverse.length - 1)).map (pskE ns.reverse (rs.reverse.map Prod.swap)) =
        ((List.range (ns.length - 1)).map
          (imgE (fun i => ns.length - 1 - i) (pskRevFl (pSk ns rs)) ∘ pskE ns rs)).reverse := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have hi : i < ns.length - 1 := by simpa using h1
      rw [List.getElem_reverse]
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range,
        Function.comp]
      have he : ns.length - 1 - 1 - i + 1 < ns.length := by omega
      generalize hE : ns.length - 1 - 1 - i = e at he
      have hi' : i = ns.length - 2 - e := by omega
      have k1 : (ns.reverse.getD i pnD).1 = (ns.getD (e + 1) pnD).1 := by
        rw [psk_getD_rev _ _ (by omega)]; congr 2; omega
      have r1 : (rs.reverse.map Prod.swap).getD i prD = ((rs.getD e prD).2, (rs.getD e prD).1) := by
        rw [psk_getD_map _ _ prD _ (by simp; omega), psk_getD_rev _ _ (by omega)]
        have : rs.length - 1 - i = e := by omega
        rw [this]; rfl
      have hfl : pskRevFl (pSk ns rs) (pskE ns rs e) =
          decide ((ns.getD e pnD).1 ≠ .so4 ∧ (ns.getD (e + 1) pnD).1 ≠ .so4) := by
        unfold pskRevFl pskE
        split <;> simp only [psk_kind] <;> simp_all [and_comm]
      have hs := hso e he
      unfold imgE
      rw [hfl]
      unfold pskE
      rw [k1, r1]
      by_cases ha : (ns.getD e pnD).1 = .so4
      · have hb : (ns.getD (e + 1) pnD).1 ≠ .so4 := fun h => hs ⟨ha, h⟩
        have hd : decide ((ns.getD e pnD).1 ≠ .so4 ∧ (ns.getD (e + 1) pnD).1 ≠ .so4) = false :=
          decide_eq_false (fun h => h.1 ha)
        rw [hd, if_neg hb, if_pos ha]
        simp only [Bool.false_eq_true, if_false, mapE]
        congr 1 <;> omega
      · by_cases hb : (ns.getD (e + 1) pnD).1 = .so4
        · have hd : decide ((ns.getD e pnD).1 ≠ .so4 ∧ (ns.getD (e + 1) pnD).1 ≠ .so4) = false :=
            decide_eq_false (fun h => h.2 hb)
          rw [hd, if_pos hb, if_neg ha]
          simp only [Bool.false_eq_true, if_false, mapE]
          congr 1 <;> omega
        · have hd : decide ((ns.getD e pnD).1 ≠ .so4 ∧ (ns.getD (e + 1) pnD).1 ≠ .so4) = true :=
            decide_eq_true ⟨ha, hb⟩
          rw [hd, if_neg hb, if_neg ha]
          simp only [if_true, mapE, flipE]
          congr 1 <;> omega
    rw [key]
    exact List.reverse_perm _
  · intro E _ hfl
    unfold pskRevFl at hfl
    exact of_decide_eq_true hfl

/-! ## The trunk word -/

theorem psk_getD_range {β : Type} (n : Nat) (f : Nat → β) (d : β) {i : Nat} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

/-- The nodes of the chain `USp(6) – (SO(8) – USp(6))^L` with end residuals `rA`, `rB`. -/
def pskTW (L rA rB : Nat) : List (Kind × Nat) :=
  (List.range (2 * L + 1)).map fun i =>
    if i % 2 = 1 then (.fac (.D 4), 0)
    else (.fac (.C 3), (if i = 0 then rA else 0) + (if i = 2 * L then rB else 0))

/-- Its edge irreps. -/
def pskTR (L : Nat) : List (Rep × Rep) :=
  (List.range (2 * L)).map fun i => if i % 2 = 0 then (.F, .V) else (.V, .F)

theorem pskTW_len (L rA rB : Nat) : (pskTW L rA rB).length = 2 * L + 1 := by simp [pskTW]
theorem pskTR_len (L : Nat) : (pskTR L).length = 2 * L := by simp [pskTR]

theorem pskTW_kind (L rA rB : Nat) {i : Nat} (h : i < 2 * L + 1) :
    ((pskTW L rA rB).getD i pnD).1 = if i % 2 = 1 then .fac (.D 4) else .fac (.C 3) := by
  unfold pskTW; rw [psk_getD_range _ _ _ h]; split <;> rfl

theorem pskTW_ne (L rA rB : Nat) {i : Nat} (h : i < 2 * L + 1) :
    ((pskTW L rA rB).getD i pnD).1 ≠ .so4 := by
  rw [pskTW_kind L rA rB h]; split <;> simp

/-- **The trunk word is `faTrunk6`.** -/
theorem psk_trunk (L rA rB : Nat) :
    N2.Catalogue.SkMap (pSk (pskTW L rA rB) (pskTR L)) (faTrunk6 L rA rB) id id
      (fun E => decide (E.a % 2 = 0)) := by
  have hl : (pSk (pskTW L rA rB) (pskTR L)).nodes.length = 2 * L + 1 := by
    rw [psk_len, pskTW_len]
  have hT : ∀ i < 2 * L + 1, (faTrunk6 L rA rB).nodes.getD i dfltNode =
      (if i % 2 = 1 then faSo 8 0 else
        faSp 6 ((if i = 0 then rA else 0) + (if i = 2 * L then rB else 0))) := by
    intro i hi; unfold faTrunk6; exact psk_getD_range _ _ _ hi
  refine ⟨by rw [hl]; simp [faTrunk6], fun i hi => hi, fun i hi => hi, fun _ _ => rfl,
    fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hl] at hi
    show kindAt _ i = _
    rw [psk_kind, pskTW_kind L rA rB hi]
    unfold kindAt; rw [show (⟨.so4, 0, 0⟩ : Node) = dfltNode from rfl, hT i hi]
    split <;> rfl
  · intro i hi; rw [hl] at hi
    show ((faTrunk6 L rA rB).nodes.getD i dfltNode).residual = _
    rw [psk_node, hT i hi]
    unfold pskTW; rw [psk_getD_range _ _ _ hi]
    split <;> rfl
  · rw [psk_edges, List.map_map, pskTW_len]
    refine List.Perm.of_eq ?_
    show (List.range (2 * L)).map _ = (List.range (2 * L + 1 - 1)).map _
    rw [Nat.add_sub_cancel]
    apply List.map_congr_left
    intro e he
    have he' := List.mem_range.mp he
    show _ = imgE id _ (pskE (pskTW L rA rB) (pskTR L) e)
    have hr : (pskTR L).getD e prD = if e % 2 = 0 then (.F, .V) else (.V, .F) := by
      unfold pskTR; exact psk_getD_range _ _ _ he'
    unfold pskE imgE
    rw [if_neg (pskTW_ne L rA rB (by omega)), hr]
    by_cases h0 : e % 2 = 0
    · simp [h0, mapE, flipE]
    · simp [h0, mapE]
  · intro E hE _
    rw [psk_edges] at hE
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hE
    have he' := List.mem_range.mp he
    rw [pskTW_len] at he'
    unfold pskE
    rw [if_neg (pskTW_ne L rA rB (by omega))]
    simp only [psk_kind]
    exact ⟨pskTW_ne L rA rB (by omega), pskTW_ne L rA rB (by omega)⟩

/-! ## `SO(5) = USp(4)` normalisation -/

/-- The normalised irreps of a word. -/
def pskB2R (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) : List (Rep × Rep) :=
  (List.range (ns.length - 1)).map fun e =>
    (aff_b2r (ns.getD e pnD).1 (rs.getD e prD).1, aff_b2r (ns.getD (e + 1) pnD).1 (rs.getD e prD).2)

theorem psk_b2c2 (ns : List (Kind × Nat)) (rs : List (Rep × Rep)) :
    aff_b2c2 (pSk ns rs) = pSk (ns.map fun p => (aff_b2k p.1, p.2)) (pskB2R ns rs) := by
  have hn : (aff_b2c2 (pSk ns rs)).nodes =
      (pSk (ns.map fun p => (aff_b2k p.1, p.2)) (pskB2R ns rs)).nodes := by
    show (pSk ns rs).nodes.map _ = _
    rw [psk_nodes, psk_nodes, List.map_map, List.map_map]; rfl
  have he : (aff_b2c2 (pSk ns rs)).edges =
      (pSk (ns.map fun p => (aff_b2k p.1, p.2)) (pskB2R ns rs)).edges := by
    show (pSk ns rs).edges.map _ = _
    rw [psk_edges, psk_edges, List.map_map, List.length_map]
    apply List.map_congr_left
    intro e he
    have he' := List.mem_range.mp he
    show aff_b2E (pSk ns rs) (pskE ns rs e) = pskE _ _ e
    have k1 : ((ns.map fun p => (aff_b2k p.1, p.2)).getD e pnD).1 = aff_b2k (ns.getD e pnD).1 := by
      rw [psk_getD_map _ _ pnD _ (by omega)]
    have r1 : (pskB2R ns rs).getD e prD =
        (aff_b2r (ns.getD e pnD).1 (rs.getD e prD).1,
          aff_b2r (ns.getD (e + 1) pnD).1 (rs.getD e prD).2) := by
      unfold pskB2R; exact psk_getD_range _ _ _ he'
    unfold pskE aff_b2E
    rw [k1, r1]
    by_cases h4 : (ns.getD e pnD).1 = .so4
    · rw [if_pos h4, if_pos (aff_b2k_so4.mpr h4)]
      simp only [psk_kind]
    · rw [if_neg h4, if_neg (fun h => h4 (aff_b2k_so4.mp h))]
      simp only [psk_kind]
  show aff_b2c2 _ = _
  cases h1 : aff_b2c2 (pSk ns rs) with
  | mk n1 e1 =>
    cases h2 : pSk (ns.map fun p => (aff_b2k p.1, p.2)) (pskB2R ns rs) with
    | mk n2 e2 =>
      rw [h1, h2] at hn he
      simp only at hn he
      rw [hn, he]

end N2.HU
