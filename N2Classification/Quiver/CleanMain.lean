import N2Classification.Quiver.CleanDtilde

/-!
# Clean quivers: the classification

**`classification_clean`**: a connected clean quiver (`Quiver/Clean.lean`) with some label
`> 100` is finite ADE or *is* an affine ADE diagram; `component_clean` is the component form on
`[0, N)`.
-/

namespace N2.Quiver
namespace Clean

open Shifted SOUSp SOUSpBound Large

variable {n : Nat} {A : Nat → Nat → Nat} {Y : Nat → Nat}

open Classical in
/-- No defect on an embedded pattern all of whose vertices have pattern degree `≥ 2`. -/
theorem emb_df_zero (hlo1 : ∀ i < n, Y i = 1 → deg n A i ≤ 1) {P : Pattern} {vs : List Nat}
    (hemb : Embeds n A P vs) (hpd : ∀ b < P.m, 2 ≤ fsum P.m (fun c => P.adj b c))
    {a : Nat} (ha : a < P.m) : df n A Y (vs.getD a 0) = 0 := by
  obtain ⟨hlen, hnd, hlt, hle⟩ := hemb
  have hf : FInj n P.m (fun a => vs.getD a 0) :=
    ⟨fun a ha => hlt _ (getD_mem vs a (by omega)), fun a ha b hb he =>
      getD_inj_of_nodup vs hnd (by omega) (by omega) he⟩
  unfold df
  split
  · rename_i h
    obtain ⟨hd2, -, j, hj, hA, hyj⟩ := h
    exfalso
    have hrow := row_split hf (fun j => A (vs.getD a 0) j)
    have hin : fsum P.m (fun b => P.adj a b) ≤ fsum P.m (fun b => A (vs.getD a 0) (vs.getD b 0)) :=
      fsum_le P.m (fun b hb => hle a b ha hb)
    have h2 := hpd a ha
    unfold deg at hd2
    try simp only at hrow
    by_cases hjm : j ∈ img P.m (fun a => vs.getD a 0)
    · obtain ⟨c, hc, rfl⟩ := mem_img.mp hjm
      have := hlo1 _ hj hyj
      have := deg_ge hf (B := P.adj) (fun a ha b hb => hle a b ha hb) hc
      have := hpd c hc
      omega
    · have := single_le_fsum n
        (fun j => if j ∈ img P.m (fun a => vs.getD a 0) then 0 else A (vs.getD a 0) j) hj
      simp only [hjm, if_false] at this
      omega
  · rfl

/-- **Connected clean quivers with a label `> 100`.** -/
theorem classification_clean (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) (hloop : ∀ i < n, A i i = 0)
    (hlo : ∀ i < n, 1 ≤ Y i) (hlo1 : ∀ i < n, Y i = 1 → deg n A i ≤ 1)
    (hbal : ∀ i < n, fsum n (fun j => A i j * Y j) ≤ 2 * Y i + cl n A Y i + df n A Y i)
    (hbig : ∃ i < n, 100 < Y i) :
    (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨ (∃ P vs, IsAffineADE P ∧ IsoTo n A P vs) := by
  have hbal' : ∀ i < n, fsum n (fun j => A i j * Y j) + (fun _ => 0) i ≤
      2 * Y i + (cl n A Y i + df n A Y i) :=
    fun i hi => by have := hbal i hi; simp only; omega
  by_cases hex : ∃ P vs, IsAffineADE P ∧ Embeds n A P vs
  · obtain ⟨P, vs, hP, hemb⟩ := hex
    by_cases hiso : IsoTo n A P vs
    · exact Or.inr ⟨P, vs, hP, hiso⟩
    exfalso
    obtain ⟨i, hi, hYi⟩ := hbig
    rcases hP with ⟨m, hm, rfl⟩ | ⟨L, rfl⟩ | rfl | rfl | rfl
    · apply hiso
      have hPa := cycle_isAffine m hm
      have hS := setup_of_embeds hPa hemb hbal'
      have hpd : ∀ b < (cycle m).m, 2 ≤ fsum (cycle m).m (fun c => (cycle m).adj b c) := by
        intro b hb
        have h := (cycle m).null_of_isAffine hPa b hb
        have h1 : fsum (cycle m).m (fun c => (cycle m).adj b c * (cycle m).δ c) =
            fsum (cycle m).m (fun c => (cycle m).adj b c) := by
          apply fsum_congr; intro c _; show _ * 1 = _; rw [Nat.mul_one]
        have h2 : (cycle m).δ b = 1 := rfl
        omega
      have hz : fsum (cycle m).m (fun a => (cycle m).δ a * (cl n A Y (vs.getD a 0) +
          df n A Y (vs.getD a 0))) = 0 := by
        apply fsum_zero_of_lt; intro a ha
        have hdg := deg_ge hS.finj hS.le ha
        have := hpd a ha
        rw [cl_two (by omega), emb_df_zero hlo1 hemb hpd ha]; rfl
      have hcl : fsum (cycle m).m (fun a => (cycle m).δ a * (cl n A Y (vs.getD a 0) +
          df n A Y (vs.getD a 0))) ≤ fsum (cycle m).m (fun a => (cycle m).δ a * 0) := by
        rw [hz]; exact Nat.zero_le _
      exact (embedded_shifted_eq hPa hm hemb hsupp hconn (fun i hi => hlo i hi) hbal'
        hcl).1
    · rcases Nat.eq_zero_or_pos L with rfl | hL1
      · have := bound_of_local' hbal hlo hlo1 hsymm hsupp hconn ulocal_d4 hemb hiso i hi; omega
      · have := bound_of_local' hbal hlo hlo1 hsymm hsupp hconn (ulocal_dt hL1) hemb hiso i hi; omega
    · have := bound_of_local' hbal hlo hlo1 hsymm hsupp hconn ulocal_e6 hemb hiso i hi; omega
    · have := bound_of_local' hbal hlo hlo1 hsymm hsupp hconn ulocal_e7 hemb hiso i hi; omega
    · have := bound_of_local' hbal hlo hlo1 hsymm hsupp hconn ulocal_e8 hemb hiso i hi; omega
  · left
    have hna : Graph.NoAff n A := fun P vs hP he => hex ⟨P, vs, hP, he⟩
    have hloop' : ∀ i < n, A i i ≠ 1 := fun i hi => by rw [hloop i hi]; omega
    obtain ⟨l, G, h, hcov⟩ := Graph.grow hsymm hloop' hsupp hconn hna _ _ _
      (Graph.trep_base hn (hloop 0 hn)) rfl
    exact Graph.classify_tree hna h hcov

open Classical in
/-- **Clean quivers, component form.** In a symmetric loop-free quiver on `[0, N)`, if the
clean balance holds on the component of `a₀` and `y a₀ > 100`, that component is a finite or an
affine ADE diagram. -/
theorem component_clean {N : Nat} {A : Nat → Nat → Nat} {y : Nat → Nat} {a₀ : Nat}
    (ha₀ : a₀ < N) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported N A)
    (hloop : ∀ i, A i i = 0)
    (hy : ∀ i < N, Reach A a₀ i → 1 ≤ y i)
    (hy1 : ∀ i < N, Reach A a₀ i → y i = 1 → deg N A i ≤ 1)
    (hbal : ∀ i < N, Reach A a₀ i →
      fsum N (fun j => A i j * y j) ≤ 2 * y i + cl N A y i + df N A y i)
    (hbig : 100 < y a₀) :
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
  have hdeg : ∀ i < k, deg k A' i = deg N A (g i) := by
    intro i hi
    unfold deg
    have := hrow _ (hgmem i hi) (fun _ => 1)
    simp only [Nat.mul_one] at this
    rw [this]
    exact fsum_congr k (fun j hj => hA' i hi j hj)
  have hbal' : ∀ i < k, fsum k (fun j => A' i j * y (g j)) ≤
      2 * y (g i) + cl k A' (fun i => y (g i)) i + df k A' (fun i => y (g i)) i := by
    intro i hi
    have := hbal (g i) (hwsN _ (hgmem i hi)) (hR i hi)
    rw [hrow _ (hgmem i hi) y] at this
    rw [fsum_congr k (fun j hj => by rw [hA' i hi j hj])]
    have hc : cl k A' (fun i => y (g i)) i = cl N A y (g i) := by
      unfold cl; rw [hdeg i hi]
    have hd : df N A y (g i) ≤ df k A' (fun i => y (g i)) i := by
      unfold df
      split
      · rename_i h
        obtain ⟨h1, h2, j, hj, hA, hyj⟩ := h
        obtain ⟨j', hj', hgj'⟩ := exists_index ((hmem j).mpr (Reach.step (hR i hi) hA))
        rw [if_pos ⟨by rw [hdeg i hi]; exact h1, h2, j', hj', by
          rw [hA' i hi j' hj']; show 0 < A (g i) (ws.getD j' 0); rw [hgj']; exact hA, by
          show y (ws.getD j' 0) = 1; rw [hgj']; exact hyj⟩]; exact Nat.le_refl 1
      · exact Nat.zero_le _
    rw [hc]; omega
  have hlo1' : ∀ i < k, y (g i) = 1 → deg k A' i ≤ 1 := fun i hi e => by
    rw [hdeg i hi]; exact hy1 _ (hwsN _ (hgmem i hi)) (hR i hi) e
  have hres := classification_clean (Y := fun i => y (g i)) hk hsymm' hsupp' hconn'
    (fun i hi => by simp only [A', if_pos (And.intro hi hi)]; exact hloop _)
    (fun i hi => hy _ (hwsN _ (hgmem i hi)) (hR i hi)) hlo1' hbal'
    ⟨i0, hi0, by show 100 < y (ws.getD i0 0); rw [hg0]; exact hbig⟩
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

end Clean
end N2.Quiver
