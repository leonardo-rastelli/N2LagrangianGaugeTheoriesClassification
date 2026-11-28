import N2Classification.Quiver.SOUSp

/-!
# Q7: shifted quivers with large labels (the mixed SU–SO–USp case)

Model. A connected symmetric quiver `A` on `[0, n)` without loops, with labels `y ≥ 13` and a
**shifted balance** `(A y)ᵢ + cpᵢ ≤ 2 yᵢ + cmᵢ` whose negative part is *local*:
at every node either `cmᵢ ≤ cpᵢ`, or `cmᵢ + 2 degᵢ ≤ cpᵢ + 4`.
(For a conformal content in reduced labels — `y = d − 2` at `SO(d)`, `y = d` at `SU(d)` and
`USp(d)` — this holds with `cm = 4` at `USp` nodes and `cm = 0` elsewhere; see
`Semisimple/FinalMixed.lean`.)

**`classification_large`**: such a quiver is of finite ADE shape or *is* an affine ADE diagram.
Proof: if an affine `P` embeds, the shifted pairing gives `∑ δ cm ≤ ∑ δ cp + 2·leafW P`
(only pattern leaves can carry an allowance, `+2` each), `leafW P ≤ 6`, so every edge not in
`P` (inside the image or leaving it) has far label `≤ 12` (`Setup.outer_le`, `Setup.inner_le`),
which is impossible; so `P` is the whole quiver. Otherwise `NoAff`, and the tree argument of
`Graph.lean` applies.

Only `leafW P ≤ 6` depends on the shape of `P`.
-/

namespace N2.Quiver
namespace Large

open Shifted SOUSp

theorem leafW_cycle (m : Nat) (hm : 0 < m) : leafW (cycle m) = 0 := by
  unfold leafW
  apply fsum_zero_of_lt
  intro b hb
  have h := (cycle m).null_of_isAffine (cycle_isAffine m hm) b hb
  have h1 : fsum (cycle m).m (fun c => (cycle m).adj b c * (cycle m).δ c) =
      fsum (cycle m).m (fun c => (cycle m).adj b c) := by
    apply fsum_congr; intro c _; show _ * 1 = _; rw [Nat.mul_one]
  have h2 : (cycle m).δ b = 1 := rfl
  rw [if_pos (by omega)]

theorem leafW_le {P : Pattern} (hP : IsAffineADE P) : leafW P ≤ 6 := by
  rcases hP with ⟨m, hm, rfl⟩ | ⟨L, rfl⟩ | rfl | rfl | rfl
  · rw [leafW_cycle m hm]; omega
  · rw [leafW_dtilde]; omega
  · rw [leafW_e6t]; omega
  · rw [leafW_e7t]; omega
  · rw [leafW_e8t]; exact Nat.le_refl 6

theorem isAffine_of {P : Pattern} (hP : IsAffineADE P) : P.IsAffine ∧ 0 < P.m := by
  rcases hP with ⟨m, hm, rfl⟩ | ⟨L, rfl⟩ | rfl | rfl | rfl
  · exact ⟨cycle_isAffine m hm, hm⟩
  · exact ⟨dtilde_isAffine L, by simp [dtilde]⟩
  · exact ⟨e6t_isAffine, by decide⟩
  · exact ⟨e7t_isAffine, by decide⟩
  · exact ⟨e8t_isAffine, by decide⟩

/-- Every vertex of an affine pattern has a neighbour. -/
theorem pdeg_pos {P : Pattern} (hP : P.IsAffine) {b : Nat} (hb : b < P.m) :
    1 ≤ fsum P.m (fun c => P.adj b c) := by
  have h := P.null_of_isAffine hP b hb
  have hδ := hP.2.1 b hb
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hz := fsum_eq_zero P.m h0
  have : fsum P.m (fun c => P.adj b c * P.δ c) = 0 :=
    fsum_zero_of_lt _ (fun c hc => by rw [hz c hc, Nat.zero_mul])
  omega

section
variable {n : Nat} {A : Nat → Nat → Nat} {y cp cm : Nat → Nat}

/-- The allowance bound: `∑ δ cm ≤ ∑ δ cp + 2 · leafW P`. -/
theorem cm_le_leaf {P : Pattern} {vs : List Nat} (hP : P.IsAffine)
    (hS : Setup n P.m A P.adj (fun a => vs.getD a 0) P.δ y cp cm)
    (hsh : ∀ i < n, cm i ≤ cp i ∨ cm i + 2 * deg n A i ≤ cp i + 4) :
    fsum P.m (fun a => P.δ a * cm (vs.getD a 0)) ≤
      fsum P.m (fun a => P.δ a * cp (vs.getD a 0)) + 2 * leafW P := by
  unfold leafW
  rw [← fsum_mul_left, ← fsum_add]
  apply fsum_le; intro b hb
  have hdeg := deg_ge hS.finj hS.le hb
  have hp := pdeg_pos hP hb
  have hlt := hS.finj.lt b hb
  split
  · have : cm (vs.getD b 0) ≤ cp (vs.getD b 0) := by
      rcases hsh _ hlt with h | h <;> omega
    have := Nat.mul_le_mul_left (P.δ b) this
    omega
  · have : cm (vs.getD b 0) ≤ cp (vs.getD b 0) + 2 := by
      rcases hsh _ hlt with h | h <;> omega
    have := Nat.mul_le_mul_left (P.δ b) this
    rw [Nat.mul_add] at this
    rw [Nat.mul_comm 2 (P.δ b)]; omega

/-- **Shifted quivers with large labels.** -/
theorem classification_large (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) (hloop : ∀ i < n, A i i = 0)
    (hy : ∀ i < n, 13 ≤ y i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * y j) + cp i ≤ 2 * y i + cm i)
    (hsh : ∀ i < n, cm i ≤ cp i ∨ cm i + 2 * deg n A i ≤ cp i + 4) :
    (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨ (∃ P vs, IsAffineADE P ∧ IsoTo n A P vs) := by
  by_cases hex : ∃ P vs, IsAffineADE P ∧ Embeds n A P vs
  · obtain ⟨P, vs, hP, hemb⟩ := hex
    obtain ⟨hPa, hm⟩ := isAffine_of hP
    have hS := setup_of_embeds hPa hemb hbal
    have hcl := cm_le_leaf hPa hS hsh
    have hlw := leafW_le hP
    -- no edge leaves the image
    have hout : ∀ a < P.m, ∀ j < n, j ∉ vs → A (vs.getD a 0) j = 0 := by
      intro a ha j hj hjo
      refine Nat.eq_zero_of_not_pos fun hA => ?_
      have h1 := embedded_shifted_outer hPa hemb hbal ha hj hjo
      have hδ := hPa.2.1 a ha
      have h2 : y j ≤ P.δ a * (A (vs.getD a 0) j * y j) :=
        Nat.le_trans (Nat.le_mul_of_pos_left _ hA) (Nat.le_mul_of_pos_left _ hδ)
      have := hy j hj
      omega
    -- no extra edge inside the image
    have hin : ∀ a < P.m, ∀ b < P.m, A (vs.getD a 0) (vs.getD b 0) = P.adj a b := by
      intro a ha b hb
      have hle := hS.le a ha b hb
      refine Nat.le_antisymm (Nat.not_lt.mp fun hlt => ?_) hle
      have h1 := hS.inner_le ha hb
      have hδ := hPa.2.1 a ha
      have hpos : 0 < A (vs.getD a 0) (vs.getD b 0) - P.adj a b := by omega
      have h2 : y (vs.getD b 0) ≤
          P.δ a * ((A (vs.getD a 0) (vs.getD b 0) - P.adj a b) * y (vs.getD b 0)) :=
        Nat.le_trans (Nat.le_mul_of_pos_left _ hpos) (Nat.le_mul_of_pos_left _ hδ)
      have := hy _ (hS.finj.lt b hb)
      omega
    -- the image is everything
    have hlen := hemb.1
    have hreach : ∀ i k, Reach A i k → i ∈ vs → k ∈ vs := by
      intro i k hk
      induction hk with
      | refl => exact id
      | @step j k _ hA ih =>
          intro hi
          have hj := ih hi
          obtain ⟨a, ha, rfl⟩ : ∃ a, a < vs.length ∧ vs.getD a 0 = j := by
            obtain ⟨a, ha, he⟩ := List.getElem_of_mem hj
            exact ⟨a, ha, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; simp [he]⟩
          by_cases hk : k ∈ vs
          · exact hk
          · have := hout a (by omega) k (hsupp _ _ hA).2 hk; omega
    have h0 : vs.getD 0 0 ∈ vs := getD_mem vs 0 (by omega)
    have h0n : vs.getD 0 0 < n := hemb.2.2.1 _ h0
    refine Or.inr ⟨P, vs, hP, hlen, hemb.2.1, hemb.2.2.1,
      fun j hj => hreach _ j (hconn _ j h0n hj) h0, fun a b ha hb => hin a ha b hb⟩
  · left
    have hna : Graph.NoAff n A := fun P vs hP he => hex ⟨P, vs, hP, he⟩
    have hloop' : ∀ i < n, A i i ≠ 1 := fun i hi => by rw [hloop i hi]; omega
    obtain ⟨l, G, h, hcov⟩ := Graph.grow hsymm hloop' hsupp hconn hna _ _ _
      (Graph.trep_base hn (hloop 0 hn)) rfl
    exact Graph.classify_tree hna h hcov

end

/-! ## Components of a quiver on `[0, N)` -/

theorem reach_trans {A : Nat → Nat → Nat} {x y z : Nat} (h1 : Reach A x y) (h2 : Reach A y z) :
    Reach A x z := by
  induction h2 with
  | refl => exact h1
  | step _ hA ih => exact Reach.step ih hA

theorem reach_symm {A : Nat → Nat → Nat} (hsymm : ∀ i j, A i j = A j i) {x z : Nat}
    (h : Reach A x z) : Reach A z x := by
  induction h with
  | refl => exact Reach.refl _
  | @step j k _ hA ih =>
      exact reach_trans (Reach.step (Reach.refl k) (by rw [hsymm]; exact hA)) ih

theorem exists_index {l : List Nat} {v : Nat} (hv : v ∈ l) : ∃ i, i < l.length ∧ l.getD i 0 = v := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp [he]⟩

theorem nodup_map_on {f : Nat → Nat} : ∀ {l : List Nat},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, h, hn => by
    rw [List.map_cons, List.nodup_cons]
    have hx := (List.nodup_cons.mp hn).1
    refine ⟨fun hm => ?_, nodup_map_on (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)) (List.nodup_cons.mp hn).2⟩
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
    exact hx (h z (List.mem_cons_of_mem _ hz) x List.mem_cons_self he ▸ hz)

open Classical in
/-- **Large-label shifted quivers, component form.** In a symmetric loop-free quiver on
`[0, N)`, if the shifted balance with local negative part holds on the component of `a₀`
with labels `≥ 13`, that component is a finite or an affine ADE diagram. -/
theorem component_large {N : Nat} {A : Nat → Nat → Nat} {y cp cm : Nat → Nat} {a₀ : Nat}
    (ha₀ : a₀ < N) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported N A)
    (hloop : ∀ i, A i i = 0)
    (hy : ∀ i < N, Reach A a₀ i → 13 ≤ y i)
    (hbal : ∀ i < N, Reach A a₀ i → fsum N (fun j => A i j * y j) + cp i ≤ 2 * y i + cm i)
    (hsh : ∀ i < N, Reach A a₀ i → cm i ≤ cp i ∨ cm i + 2 * deg N A i ≤ cp i + 4) :
    ∃ (P : Pattern) (vs : List Nat), (IsFiniteADE P ∨ IsAffineADE P) ∧
      vs.length = P.m ∧ vs.Nodup ∧ (∀ v, v ∈ vs ↔ Reach A a₀ v) ∧
      ∀ i j, i < P.m → j < P.m → A (vs.getD i 0) (vs.getD j 0) = P.adj i j := by
  let ws := (List.range N).filter (fun v => decide (Reach A a₀ v))
  have hlt : ∀ {v}, Reach A a₀ v → v < N := by
    intro v hr
    cases hr with
    | refl => exact ha₀
    | step _ hA => exact (hsupp _ _ hA).2
  have hmem : ∀ v, v ∈ ws ↔ Reach A a₀ v := by
    intro v
    simp only [ws, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt h, h⟩⟩
  have hnd : ws.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hwsN : ∀ v ∈ ws, v < N := fun v hv => hlt ((hmem v).mp hv)
  let k := ws.length
  let g : Nat → Nat := fun i => ws.getD i 0
  have hgmem : ∀ i < k, g i ∈ ws := fun i hi => getD_mem ws i hi
  have hginj : ∀ i < k, ∀ j < k, g i = g j → i = j :=
    fun i hi j hj he => getD_inj_of_nodup ws hnd hi hj he
  -- rows of component vertices live on the component
  have hrow : ∀ u ∈ ws, ∀ F : Nat → Nat,
      fsum N (fun j => A u j * F j) = fsum k (fun i => A u (g i) * F (g i)) := by
    intro u hu F
    have h := lsum_add_fsum_compl N ws hnd hwsN (fun j => A u j * F j)
    have hz : fsum N (fun j => if j ∈ ws then 0 else A u j * F j) = 0 := by
      apply fsum_zero_of_lt; intro j _
      split
      · rfl
      · rename_i hj
        have : A u j = 0 := Nat.eq_zero_of_not_pos fun hA =>
          hj ((hmem j).mpr (Reach.step ((hmem u).mp hu) hA))
        rw [this, Nat.zero_mul]
    rw [hz, Nat.add_zero, lsum_map_eq_fsum] at h
    exact h.symm
  let A' : Nat → Nat → Nat := fun i j => if i < k ∧ j < k then A (g i) (g j) else 0
  have hA' : ∀ i < k, ∀ j < k, A' i j = A (g i) (g j) := fun i hi j hj => by
    simp only [A', if_pos (And.intro hi hj)]
  obtain ⟨i0, hi0, hg0⟩ := exists_index ((hmem a₀).mpr (Reach.refl a₀))
  have hreach' : ∀ v, Reach A a₀ v → ∃ i, i < k ∧ g i = v ∧ Reach A' i0 i := by
    intro v hr
    induction hr with
    | refl => exact ⟨i0, hi0, hg0, Reach.refl _⟩
    | @step j v hrj hA ih =>
        obtain ⟨i, hi, hgi, hri⟩ := ih
        obtain ⟨i', hi', hgi'⟩ := exists_index ((hmem v).mpr (Reach.step hrj hA))
        refine ⟨i', hi', hgi', Reach.step hri ?_⟩
        have e : g i' = v := hgi'
        rw [hA' i hi i' hi', hgi, e]; exact hA
  have hsymm' : ∀ i j, A' i j = A' j i := by
    intro i j
    simp only [A']
    by_cases h1 : i < k <;> by_cases h2 : j < k <;> simp [h1, h2, hsymm]
  have hsupp' : Supported k A' := by
    intro i j hp
    simp only [A'] at hp
    split at hp
    · assumption
    · omega
  have hfrom : ∀ i < k, Reach A' i0 i := by
    intro i hi
    obtain ⟨i', hi', hgi', hr⟩ := hreach' (g i) ((hmem _).mp (hgmem i hi))
    rw [hginj i' hi' i hi hgi'] at hr
    exact hr
  have hconn' : Connected k A' := fun i j hi hj =>
    reach_trans (reach_symm hsymm' (hfrom i hi)) (hfrom j hj)
  have hR : ∀ i < k, Reach A a₀ (g i) := fun i hi => (hmem _).mp (hgmem i hi)
  have hk : 0 < k := by omega
  have hbal' : ∀ i < k, fsum k (fun j => A' i j * y (g j)) + cp (g i) ≤ 2 * y (g i) + cm (g i) := by
    intro i hi
    have := hbal (g i) (hwsN _ (hgmem i hi)) (hR i hi)
    rw [hrow _ (hgmem i hi) y] at this
    rw [fsum_congr k (fun j hj => by rw [hA' i hi j hj])]
    exact this
  have hdeg : ∀ i < k, deg k A' i = deg N A (g i) := by
    intro i hi
    unfold deg
    have := hrow _ (hgmem i hi) (fun _ => 1)
    simp only [Nat.mul_one] at this
    rw [this]
    exact fsum_congr k (fun j hj => hA' i hi j hj)
  have hsh' : ∀ i < k, cm (g i) ≤ cp (g i) ∨ cm (g i) + 2 * deg k A' i ≤ cp (g i) + 4 := by
    intro i hi
    rw [hdeg i hi]
    exact hsh _ (hwsN _ (hgmem i hi)) (hR i hi)
  have hres := classification_large (y := fun i => y (g i)) (cp := fun i => cp (g i))
    (cm := fun i => cm (g i)) hk hsymm' hsupp' hconn'
    (fun i hi => by simp only [A', if_pos (And.intro hi hi)]; exact hloop _)
    (fun i hi => hy _ (hwsN _ (hgmem i hi)) (hR i hi)) hbal' hsh'
  have fin : ∀ (P : Pattern) (vs' : List Nat), IsoTo k A' P vs' →
      (vs'.map g).length = P.m ∧ (vs'.map g).Nodup ∧ (∀ v, v ∈ vs'.map g ↔ Reach A a₀ v) ∧
      ∀ i j, i < P.m → j < P.m →
        A ((vs'.map g).getD i 0) ((vs'.map g).getD j 0) = P.adj i j := by
    intro P vs' ⟨hlen, hnd', hlt', hall, hadj⟩
    have hgd : ∀ a < P.m, (vs'.map g).getD a 0 = g (vs'.getD a 0) := by
      intro a ha
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega)]
      rfl
    refine ⟨by simp [hlen], ?_, fun v => ⟨fun hv => ?_, fun hv => ?_⟩, fun i j hi hj => ?_⟩
    · exact nodup_map_on (fun x hx y hy he => hginj x (hlt' x hx) y (hlt' y hy) he) hnd'
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      exact hR i (hlt' i hi)
    · obtain ⟨i, hi, hgi⟩ := exists_index ((hmem v).mpr hv)
      exact List.mem_map.mpr ⟨i, hall i hi, hgi⟩
    · rw [hgd i hi, hgd j hj, ← hA' _ (hlt' _ (getD_mem vs' i (by omega))) _
        (hlt' _ (getD_mem vs' j (by omega)))]
      exact hadj i j hi hj
  rcases hres with ⟨P, vs', hP, hiso⟩ | ⟨P, vs', hP, hiso⟩
  · exact ⟨P, vs'.map g, Or.inl hP, fin P vs' hiso⟩
  · exact ⟨P, vs'.map g, Or.inr hP, fin P vs' hiso⟩

end Large
end N2.Quiver
