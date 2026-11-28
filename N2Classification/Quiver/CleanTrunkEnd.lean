import N2Classification.Quiver.CleanTrunk

/-!
# Clean plateaus: the label-`c` vertices and components (census C7, untyped part)

* `CQ.labc_back`: on the component of a plateau `x₀ – x₁ – x₂` of label `c`, every label-`c`
  vertex outside `{x₀, x₁, x₂}` has a label-`c` neighbour in an earlier layer: the label-`c`
  vertices are joined to the plateau through label-`c` vertices.
* **`CQ.end_nbr_trunk`**: the label-`c` neighbour of an end vertex is a trunk vertex.
* `CQ.labc_reach`: every label-`c` vertex of the component is reached from `x₁` by a path of
  label-`c` vertices (`ReachL`).
-/

namespace N2.Quiver
namespace CleanTrunk

open Shifted SOUSp SOUSpBound Clean SOUSpTrunk Large

variable {n : Nat} {A : Nat → Nat → Nat} {Y : Nat → Nat}

/-- The plateau triple. -/
def PlS (x₀ x₁ x₂ : Nat) : Nat → Prop := fun v => v = x₀ ∨ v = x₁ ∨ v = x₂

theorem lay_first {S : Nat → Prop} : ∀ j x, Lay n A S j x →
    S x ∨ ∃ j', Lay n A S (j' + 1) x ∧ ¬ Lay n A S j' x := by
  intro j
  induction j with
  | zero => intro x h; exact Or.inl h
  | succ j ih =>
    intro x h
    by_cases hj : Lay n A S j x
    · exact ih x hj
    · exact Or.inr ⟨j, h, hj⟩

section Plateau
variable (hq : CQ n A Y) {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < n) (hx₁ : x₁ < n) (hx₂ : x₂ < n)
  (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀) (hA2 : 0 < A x₁ x₂) (e0 : Y x₀ = Y x₁)
  (e2 : Y x₂ = Y x₁)
include hq hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2

omit hq in
theorem CQ.plS_lab : ∀ z, PlS x₀ x₁ x₂ z → Y z = Y x₁ := by
  intro z hz; rcases hz with rfl | rfl | rfl <;> omega

theorem CQ.plS_exit : ∀ z x, z < n → x < n → PlS x₀ x₁ x₂ z → ¬ PlS x₀ x₁ x₂ x → 0 < A z x →
    Y x ≤ Y z := by
  have hN1 := (hq.trunk_vertex hx₁ hx₀ hx₂ h02 hA0 hA2 e0 e2).1
  intro z x hz hx hSz hSx hA
  have hx1 : x ≠ x₁ := fun he => hSx (Or.inr (Or.inl he))
  rcases hSz with rfl | rfl | rfl
  · exact wconc' hq.bal hz hx hx₁ hx1 hA (by rw [hq.symm]; exact hA0) (by omega)
  · exfalso; have := hN1 x hx hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact hSx (Or.inl rfl)
    · exact hSx (Or.inr (Or.inr rfl))
  · exact wconc' hq.bal hz hx hx₁ hx1 hA (by rw [hq.symm]; exact hA2) (by omega)

/-- A label-`c` vertex of layer `j` is in the plateau triple or has a label-`c` neighbour of
layer `j` (different from itself). -/
theorem CQ.labc_back :
    ∀ j u, u < n → Lay n A (PlS x₀ x₁ x₂) j u → Y u = Y x₁ →
      PlS x₀ x₁ x₂ u ∨ ∃ z, z < n ∧ Lay n A (PlS x₀ x₁ x₂) j z ∧ 0 < A u z ∧ Y z = Y x₁ ∧ z ≠ u := by
  have hS := CQ.plS_lab hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hexit := hq.plS_exit hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  intro j
  induction j with
  | zero => intro u _ h _; exact Or.inl h
  | succ j ih =>
    intro u hu h hyu
    by_cases hj : Lay n A (PlS x₀ x₁ x₂) j u
    · rcases ih u hu hj hyu with h' | ⟨z, hz, hzL, hA, hyz, hne⟩
      · exact Or.inl h'
      · exact Or.inr ⟨z, hz, Or.inl hzL, hA, hyz, hne⟩
    · rcases h with h | ⟨z, hz, hzL, hA⟩
      · exact absurd h hj
      · obtain ⟨hle, heq⟩ := hq.lay_mono _ hS hexit j u z hu hz hj hzL hA
        have hzc := hq.lay_bound _ hS hexit j z hz hzL
        refine Or.inr ⟨z, hz, Or.inl hzL, by rw [hq.symm]; exact hA, by omega, ?_⟩
        intro e; subst e; exact hj hzL

/-- **The trunk neighbour of an end vertex.** On the component of a plateau of label `c`, the
label-`c` neighbour `u` of an end vertex `v` is a trunk vertex. -/
theorem CQ.end_nbr_trunk {v u : Nat} (hr : Reach A x₁ v)
    (hE : EndV n A Y (Y x₁) v) (hu : u < n) (hAu : 0 < A v u) (huc : Y u = Y x₁) :
    TrunkV n A Y (Y x₁) u := by
  have hS := CQ.plS_lab hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hexit := hq.plS_exit hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hv : v < n := reach_lt hq.supp hx₁ hr
  obtain ⟨hvc, u', hu', hAu', hu'c, hbelow⟩ := hE
  have huu : u = u' := Classical.byContradiction fun hne => by
    have := hbelow u hu hAu hne; omega
  subst huu
  -- `u` has two distinct label-`c` neighbours `v` and `w`
  have trunk_of : ∀ w, w < n → 0 < A u w → Y w = Y x₁ → w ≠ v → TrunkV n A Y (Y x₁) u := by
    intro w hw hAw hwc hwv
    have hAuv : 0 < A u v := by rw [hq.symm]; exact hAu
    obtain ⟨hN, a1, a2, hd, -, -, -, hex⟩ :=
      hq.trunk_vertex hu hv hw (Ne.symm hwv) hAuv hAw (by omega) (by omega)
    exact ⟨huc, v, w, hv, hw, Ne.symm hwv, hAuv, hAw, by omega, hwc, hN, a1, a2, hd, hex⟩
  have hN1 := (hq.trunk_vertex hx₁ hx₀ hx₂ h02 hA0 hA2 e0 e2)
  have hT1 : TrunkV n A Y (Y x₁) x₁ := by
    obtain ⟨hN, a1, a2, hd, -, -, -, hex⟩ := hN1
    exact ⟨rfl, x₀, x₂, hx₀, hx₂, h02, hA0, hA2, e0, e2, hN, a1, a2, hd, hex⟩
  -- the case `u` in the plateau triple
  have inS : PlS x₀ x₁ x₂ u → ¬ PlS x₀ x₁ x₂ v → TrunkV n A Y (Y x₁) u := by
    intro hSu hSv
    rcases hSu with rfl | rfl | rfl
    · exact trunk_of x₁ hx₁ (by rw [hq.symm]; exact hA0) rfl
        (fun e => hSv (Or.inr (Or.inl e.symm)))
    · exact hT1
    · exact trunk_of x₁ hx₁ (by rw [hq.symm]; exact hA2) rfl
        (fun e => hSv (Or.inr (Or.inl e.symm)))
  obtain ⟨j, hj⟩ := lay_reach (S := PlS x₀ x₁ x₂) hq.supp hr (Or.inr (Or.inl rfl))
  rcases lay_first j v hj with hSv | ⟨j', hj1, hj0⟩
  · rcases hSv with rfl | rfl | rfl
    · -- `v = x₀`: its label-`c` neighbour is `x₁`
      have : x₁ = u := Classical.byContradiction fun hne => by
        have := hbelow x₁ hx₁ (by rw [hq.symm]; exact hA0) hne; omega
      subst this; exact hT1
    · exfalso
      by_cases e : x₀ = u
      · subst e; have := hbelow x₂ hx₂ hA2 (Ne.symm h02); omega
      · have := hbelow x₀ hx₀ hA0 e; omega
    · have : x₁ = u := Classical.byContradiction fun hne => by
        have := hbelow x₁ hx₁ (by rw [hq.symm]; exact hA2) hne; omega
      subst this; exact hT1
  · have hSv : ¬ PlS x₀ x₁ x₂ v := fun h => hj0 (by
      cases j' with
      | zero => exact h
      | succ k =>
        have : ∀ m, Lay n A (PlS x₀ x₁ x₂) m v := by
          intro m; induction m with
          | zero => exact h
          | succ m ih => exact Or.inl ih
        exact this _)
    rcases hj1 with h | ⟨z, hz, hzL, hA⟩
    · exact absurd h hj0
    obtain ⟨hle, heq⟩ := hq.lay_mono _ hS hexit j' v z hv hz hj0 hzL hA
    have hzc := hq.lay_bound _ hS hexit j' z hz hzL
    have hzu : z = u := Classical.byContradiction fun hne => by
      have := hbelow z hz (by rw [hq.symm]; exact hA) hne; omega
    subst hzu
    rcases hq.labc_back hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 j' z hz hzL huc with hSz |
      ⟨w, hw, hwL, hAw, hwc, -⟩
    · exact inS hSz hSv
    · exact trunk_of w hw hAw hwc (fun e => hj0 (e ▸ hwL))

/-- The subgraph of the vertices of label `y`. -/
def resL (A : Nat → Nat → Nat) (Y : Nat → Nat) (y : Nat) (i j : Nat) : Nat :=
  if Y i = y ∧ Y j = y then A i j else 0

/-- **The label-`c` vertices of the component of a plateau are joined to it by label-`c`
paths.** -/
theorem CQ.labc_reach : ∀ j z, z < n → Lay n A (PlS x₀ x₁ x₂) j z → Y z = Y x₁ →
    Reach (resL A Y (Y x₁)) x₁ z := by
  have hS := CQ.plS_lab hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hexit := hq.plS_exit hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  intro j
  induction j with
  | zero =>
    intro z _ h _
    rcases h with rfl | rfl | rfl
    · exact Reach.step (Reach.refl _) (by unfold resL; rw [if_pos ⟨rfl, e0⟩]; exact hA0)
    · exact Reach.refl _
    · exact Reach.step (Reach.refl _) (by unfold resL; rw [if_pos ⟨rfl, e2⟩]; exact hA2)
  | succ j ih =>
    intro z hz h hyz
    by_cases hj : Lay n A (PlS x₀ x₁ x₂) j z
    · exact ih z hz hj hyz
    · rcases h with h | ⟨z', hz', hzL, hA⟩
      · exact absurd h hj
      · obtain ⟨hle, heq⟩ := hq.lay_mono _ hS hexit j z z' hz hz' hj hzL hA
        have hb := hq.lay_bound _ hS hexit j z' hz' hzL
        have hy' : Y z' = Y x₁ := by omega
        exact Reach.step (ih z' hz' hzL hy') (by unfold resL; rw [if_pos ⟨hy', hyz⟩]; exact hA)

end Plateau

/-! ## Restriction to a component -/

/-- The restriction of `A` to the vertices listed in `ws` (re-indexed `0, …, ws.length - 1`). -/
def resA (ws : List Nat) (A : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if i < ws.length ∧ j < ws.length then A (ws.getD i 0) (ws.getD j 0) else 0

/-- `ws` lists the component of `a₀` without repetition. -/
structure CompList (n : Nat) (A : Nat → Nat → Nat) (a₀ : Nat) (ws : List Nat) : Prop where
  nodup : ws.Nodup
  mem : ∀ v, v ∈ ws ↔ Reach A a₀ v
  lt : ∀ v ∈ ws, v < n

open Classical in
theorem compList_exists (hsupp : Supported n A) {a₀ : Nat} (ha₀ : a₀ < n) :
    ∃ ws, CompList n A a₀ ws := by
  let ws := (List.range n).filter (fun v => decide (Reach A a₀ v))
  have hlt : ∀ {v}, Reach A a₀ v → v < n := fun hr => reach_lt hsupp ha₀ hr
  have hmem : ∀ v, v ∈ ws ↔ Reach A a₀ v := by
    intro v
    simp only [ws, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt h, h⟩⟩
  exact ⟨ws, List.Nodup.sublist List.filter_sublist List.nodup_range, hmem,
    fun v hv => hlt ((hmem v).mp hv)⟩

section Comp
variable {a₀ : Nat} {ws : List Nat} (hW : CompList n A a₀ ws)
include hW

theorem CompList.getD_reach {i : Nat} (hi : i < ws.length) : Reach A a₀ (ws.getD i 0) :=
  (hW.mem _).mp (getD_mem ws i hi)

theorem CompList.getD_lt {i : Nat} (hi : i < ws.length) : ws.getD i 0 < n :=
  hW.lt _ (getD_mem ws i hi)

theorem CompList.idx {v : Nat} (hv : Reach A a₀ v) : ∃ i, i < ws.length ∧ ws.getD i 0 = v :=
  exists_index ((hW.mem v).mpr hv)

theorem CompList.inj {i j : Nat} (hi : i < ws.length) (hj : j < ws.length)
    (he : ws.getD i 0 = ws.getD j 0) : i = j :=
  getD_inj_of_nodup ws hW.nodup hi hj he

omit hW in
theorem CompList.res {i j : Nat} (hi : i < ws.length) (hj : j < ws.length) :
    resA ws A i j = A (ws.getD i 0) (ws.getD j 0) := by
  unfold resA; rw [if_pos ⟨hi, hj⟩]

/-- Rows of component vertices live on the component. -/
theorem CompList.row {u : Nat} (hu : u ∈ ws) (F : Nat → Nat) :
    fsum n (fun j => A u j * F j) = fsum ws.length (fun i => A u (ws.getD i 0) * F (ws.getD i 0)) := by
  have h := lsum_add_fsum_compl n ws hW.nodup hW.lt (fun j => A u j * F j)
  have hz : fsum n (fun j => if j ∈ ws then 0 else A u j * F j) = 0 := by
    apply fsum_zero_of_lt; intro j _
    split
    · rfl
    · rename_i hj
      have : A u j = 0 := Nat.eq_zero_of_not_pos fun hA =>
        hj ((hW.mem j).mpr (Reach.step ((hW.mem u).mp hu) hA))
      rw [this, Nat.zero_mul]
  rw [hz, Nat.add_zero, lsum_map_eq_fsum] at h
  exact h.symm

theorem CompList.nbr {u j : Nat} (hu : Reach A a₀ u) (hA : 0 < A u j) :
    ∃ j', j' < ws.length ∧ ws.getD j' 0 = j := hW.idx (Reach.step hu hA)

theorem CompList.conn (hsymm : ∀ i j, A i j = A j i) : Connected ws.length (resA ws A) := by
  have hR : Reach A a₀ a₀ := Reach.refl a₀
  obtain ⟨i0, hi0, hg0⟩ := hW.idx hR
  have hreach' : ∀ v, Reach A a₀ v → ∃ i, i < ws.length ∧ ws.getD i 0 = v ∧
      Reach (resA ws A) i0 i := by
    intro v hr
    induction hr with
    | refl => exact ⟨i0, hi0, hg0, Reach.refl _⟩
    | @step j v hrj hA ih =>
        obtain ⟨i, hi, hgi, hri⟩ := ih
        obtain ⟨i', hi', hgi'⟩ := hW.idx (Reach.step hrj hA)
        refine ⟨i', hi', hgi', Reach.step hri ?_⟩
        rw [CompList.res (ws := ws) (A := A) hi hi', hgi, hgi']; exact hA
  have hsymm' : ∀ i j, resA ws A i j = resA ws A j i := by
    intro i j; unfold resA
    by_cases h1 : i < ws.length <;> by_cases h2 : j < ws.length <;> simp [h1, h2, hsymm]
  have hfrom : ∀ i < ws.length, Reach (resA ws A) i0 i := by
    intro i hi
    obtain ⟨i', hi', hgi', hr⟩ := hreach' _ (hW.getD_reach hi)
    rw [hW.inj hi' hi hgi'] at hr
    exact hr
  exact fun i j hi hj => reach_trans (reach_symm hsymm' (hfrom i hi)) (hfrom j hj)

theorem CompList.deg_eq {i : Nat} (hi : i < ws.length) :
    deg ws.length (resA ws A) i = deg n A (ws.getD i 0) := by
  unfold deg
  have := hW.row (getD_mem ws i hi) (fun _ => 1)
  simp only [Nat.mul_one] at this
  rw [this]
  exact fsum_congr _ (fun j hj => CompList.res (ws := ws) (A := A) hi hj)

/-- **The restriction of a clean quiver to a component is a clean quiver.** -/
theorem CQ.restrict (hq : CQ n A Y) : CQ ws.length (resA ws A) (fun i => Y (ws.getD i 0)) where
  symm := by
    intro i j; unfold resA
    by_cases h1 : i < ws.length <;> by_cases h2 : j < ws.length <;> simp [h1, h2, hq.symm]
  supp := by
    intro i j hp; unfold resA at hp
    split at hp
    · assumption
    · omega
  lo := fun i hi => hq.lo _ (hW.getD_lt hi)
  lo1 := fun i hi e => by rw [hW.deg_eq hi]; exact hq.lo1 _ (hW.getD_lt hi) e
  bal := by
    intro i hi
    have := hq.bal _ (hW.getD_lt hi)
    rw [hW.row (getD_mem ws i hi) Y] at this
    rw [fsum_congr _ (fun j hj => by rw [CompList.res (ws := ws) (A := A) hi hj])]
    have hc : cl ws.length (resA ws A) (fun i => Y (ws.getD i 0)) i = cl n A Y (ws.getD i 0) := by
      unfold cl; rw [hW.deg_eq hi]
    have hd : df n A Y (ws.getD i 0) ≤ df ws.length (resA ws A) (fun i => Y (ws.getD i 0)) i := by
      unfold df
      split
      · rename_i h
        obtain ⟨h1, h2, j, hj, hA, hyj⟩ := h
        obtain ⟨j', hj', hgj'⟩ := hW.nbr (hW.getD_reach hi) hA
        rw [if_pos ⟨by rw [hW.deg_eq hi]; exact h1, h2, j', hj', by
          rw [CompList.res (ws := ws) (A := A) hi hj', hgj']; exact hA, by show Y (ws.getD j' 0) = 1; rw [hgj']; exact hyj⟩]
        exact Nat.le_refl 1
      · exact Nat.zero_le _
    rw [hc]; omega

/-! ### Transport of the local predicates -/

theorem CompList.nbIn {i : Nat} (hi : i < ws.length) {l : List Nat}
    (h : NbIn ws.length (resA ws A) i l) : NbIn n A (ws.getD i 0) (l.map fun a => ws.getD a 0) := by
  intro j hj hA
  obtain ⟨j', hj', hgj'⟩ := hW.nbr (hW.getD_reach hi) hA
  have := h j' hj' (by rw [CompList.res (ws := ws) (A := A) hi hj', hgj']; exact hA)
  rw [← hgj']; exact List.mem_map_of_mem this

theorem CompList.leaf {i w : Nat} (hi : i < ws.length)
    (h : Leaf ws.length (resA ws A) i w) : Leaf n A (ws.getD i 0) (ws.getD w 0) := by
  intro j hj hA
  obtain ⟨j', hj', hgj'⟩ := hW.nbr (hW.getD_reach hi) hA
  have := h j' hj' (by rw [CompList.res (ws := ws) (A := A) hi hj', hgj']; exact hA)
  rw [← hgj', this]

omit hW in
theorem CompList.pos {i j : Nat} (hi : i < ws.length) (hj : j < ws.length)
    (h : 0 < resA ws A i j) : 0 < A (ws.getD i 0) (ws.getD j 0) := by
  rw [CompList.res (ws := ws) (A := A) hi hj] at h; exact h

theorem CompList.ne {i j : Nat} (hi : i < ws.length) (hj : j < ws.length) (h : i ≠ j) :
    ws.getD i 0 ≠ ws.getD j 0 := fun e => h (hW.inj hi hj e)

theorem CompList.endV {c i : Nat} (hi : i < ws.length)
    (h : EndV ws.length (resA ws A) (fun i => Y (ws.getD i 0)) c i) :
    EndV n A Y c (ws.getD i 0) := by
  obtain ⟨hyc, u, hu, hA, huc, hb⟩ := h
  refine ⟨hyc, ws.getD u 0, hW.getD_lt hu, CompList.pos hi hu hA, huc, fun j hj hAj hne => ?_⟩
  obtain ⟨j', hj', hgj'⟩ := hW.nbr (hW.getD_reach hi) hAj
  subst hgj'
  exact hb j' hj' (by rw [CompList.res hi hj']; exact hAj) (fun e => hne (by rw [e]))

theorem CompList.endE2 {i u : Nat} (hi : i < ws.length) (hu : u < ws.length)
    (h : EndE2 ws.length (resA ws A) (fun i => Y (ws.getD i 0)) i u) :
    EndE2 n A Y (ws.getD i 0) (ws.getD u 0) := by
  obtain ⟨hy, x₁, x₂, x₃, h1, h2, h3, hnd, a1, a2, a3, hN, L1, L2, L3, y1, y2, y3⟩ := h
  have hnd' := nodup_map_on (f := fun a => ws.getD a 0) (fun x hx y hy he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have bx : x < ws.length := by rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have by' : y < ws.length := by rcases hy with rfl | rfl | rfl | rfl <;> assumption
    exact hW.inj bx by' he) hnd
  exact ⟨hy, _, _, _, hW.getD_lt h1, hW.getD_lt h2, hW.getD_lt h3, by simpa using hnd',
    CompList.pos hi h1 a1, CompList.pos hi h2 a2, CompList.pos hi h3 a3,
    by simpa using hW.nbIn hi hN, hW.leaf h1 L1, hW.leaf h2 L2, hW.leaf h3 L3, y1, y2, y3⟩

theorem CompList.endE1 {i u : Nat} (hi : i < ws.length) (hu : u < ws.length)
    (h : EndE1 ws.length (resA ws A) (fun i => Y (ws.getD i 0)) i u) :
    EndE1 n A Y (ws.getD i 0) (ws.getD u 0) := by
  obtain ⟨c4, c10, x₁, x₂, g, h1, h2, hg, h12, h1u, h2u, hgv, a1, a2, ag, hN, L1, hN2, s1, s2, s3,
    hT⟩ := h
  refine ⟨c4, c10, _, _, _, hW.getD_lt h1, hW.getD_lt h2, hW.getD_lt hg, hW.ne h1 h2 h12,
    hW.ne h1 hu h1u, hW.ne h2 hu h2u, hW.ne hg hi hgv, CompList.pos hi h1 a1, CompList.pos hi h2 a2,
    CompList.pos h2 hg ag, by simpa using hW.nbIn hi hN, hW.leaf h1 L1,
    by simpa using hW.nbIn h2 hN2, s1, s2, s3, ?_⟩
  rcases hT with Lg | ⟨e1, e2, e3, e4, hh, hhn, hhx, ahh, hNg, Lh, yh⟩
  · exact Or.inl (hW.leaf hg Lg)
  · exact Or.inr ⟨e1, e2, e3, e4, _, hW.getD_lt hhn, hW.ne hhn h2 hhx, CompList.pos hg hhn ahh,
      by simpa using hW.nbIn hg hNg, hW.leaf hhn Lh, yh⟩

theorem CompList.endDD {i u : Nat} (hi : i < ws.length) (hu : u < ws.length)
    (h : EndDD ws.length (resA ws A) (fun i => Y (ws.getD i 0)) i u) :
    EndDD n A Y (ws.getD i 0) (ws.getD u 0) := by
  obtain ⟨hy, x₁, x₂, g₁, g₂, h1, h2, k1, k2, h12, h1u, h2u, g1v, g2v, a1, a2, b1, b2, hN, hN1,
    hN2, L1, L2, y1, y2, z1, z2⟩ := h
  exact ⟨hy, _, _, _, _, hW.getD_lt h1, hW.getD_lt h2, hW.getD_lt k1, hW.getD_lt k2,
    hW.ne h1 h2 h12, hW.ne h1 hu h1u, hW.ne h2 hu h2u, hW.ne k1 hi g1v, hW.ne k2 hi g2v,
    CompList.pos hi h1 a1, CompList.pos hi h2 a2, CompList.pos h1 k1 b1, CompList.pos h2 k2 b2,
    by simpa using hW.nbIn hi hN, by simpa using hW.nbIn h1 hN1, by simpa using hW.nbIn h2 hN2,
    hW.leaf k1 L1, hW.leaf k2 L2, y1, y2, z1, z2⟩

end Comp

/-- A connected loop-free clean quiver that is neither a finite nor an affine ADE diagram contains
a `D̃` or `Ẽ` non-isomorphically. -/
theorem CQ.nonADE_core (hq : CQ n A Y) (hn : 0 < n) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i = 0)
    (hnd : ¬ ∃ P vs, (IsFiniteADE P ∨ IsAffineADE P) ∧ IsoTo n A P vs) :
    ∃ P vs, ((∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) ∧ Embeds n A P vs ∧
      ¬ IsoTo n A P vs := by
  by_cases hex : ∃ P vs, IsAffineADE P ∧ Embeds n A P vs
  · obtain ⟨P, vs, hP, hemb⟩ := hex
    have hni : ¬ IsoTo n A P vs := fun hi => hnd ⟨P, vs, Or.inr hP, hi⟩
    rcases hP with ⟨m, hm, rfl⟩ | h
    · exact absurd (hq.cycle_iso hconn hm hemb) hni
    · exact ⟨P, vs, h, hemb, hni⟩
  · exfalso
    have hna : Graph.NoAff n A := fun P vs hP he => hex ⟨P, vs, hP, he⟩
    have hloop' : ∀ i < n, A i i ≠ 1 := fun i hi => by rw [hloop i hi]; omega
    obtain ⟨l, G, h, hcov⟩ := Graph.grow hq.symm hloop' hq.supp hconn hna _ _ _
      (Graph.trep_base hn (hloop 0 hn)) rfl
    obtain ⟨P, vs, hP, hiso⟩ := Graph.classify_tree hna h hcov
    exact hnd ⟨P, vs, Or.inl hP, hiso⟩

/-- The component of `a₀` is a finite or affine ADE diagram. -/
def CompADE (A : Nat → Nat → Nat) (a₀ : Nat) : Prop :=
  ∃ (P : Pattern) (vs : List Nat), (IsFiniteADE P ∨ IsAffineADE P) ∧ vs.length = P.m ∧
    vs.Nodup ∧ (∀ v, v ∈ vs ↔ Reach A a₀ v) ∧
    ∀ i j, i < P.m → j < P.m → A (vs.getD i 0) (vs.getD j 0) = P.adj i j

theorem CompList.compADE {a₀ : Nat} {ws : List Nat} (hW : CompList n A a₀ ws) {P : Pattern}
    (hP : IsFiniteADE P ∨ IsAffineADE P) {vs' : List Nat} (hiso : IsoTo ws.length (resA ws A) P vs') :
    CompADE A a₀ := by
  obtain ⟨hlen, hnd', hlt', hall, hadj⟩ := hiso
  have hgd : ∀ a < P.m, (vs'.map fun i => ws.getD i 0).getD a 0 = ws.getD (vs'.getD a 0) 0 := by
    intro a ha
    have ha' : a < vs'.length := by omega
    simp [List.getD_eq_getElem?_getD, ha']
  refine ⟨P, vs'.map fun i => ws.getD i 0, hP, by simp [hlen], ?_, fun v => ⟨fun hv => ?_,
    fun hv => ?_⟩, fun i j hi hj => ?_⟩
  · exact nodup_map_on (fun x hx y hy he => hW.inj (hlt' x hx) (hlt' y hy) he) hnd'
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact hW.getD_reach (hlt' i hi)
  · obtain ⟨i, hi, hgi⟩ := hW.idx hv
    exact List.mem_map.mpr ⟨i, hall i hi, hgi⟩
  · rw [hgd i hi, hgd j hj, ← CompList.res (ws := ws) (A := A) (hlt' _ (getD_mem vs' i (by omega)))
      (hlt' _ (getD_mem vs' j (by omega)))]
    exact hadj i j hi hj

/-- **Non-Dynkin clean components with a plateau** (component form of `clean_plateau_ends`).
Let `x₀ – x₁ – x₂` be a plateau of label `c` in a loop-free clean quiver whose component is not a
finite or affine ADE diagram. On that component: every label is `≤ c`, every vertex is a trunk,
descending or end vertex, all edges are simple, descending vertices are `Forky`, `4 ≤ c ≤ 10`,
and some end vertex `v` (label-`c` neighbour `u`, a trunk vertex) has the clean shape (E2), (E1)
or the double defect. -/
theorem clean_plateau_ends_comp (hq : CQ n A Y) (hloop : ∀ i, A i i = 0) {x₀ x₁ x₂ : Nat}
    (hx₀ : x₀ < n) (hx₁ : x₁ < n) (hx₂ : x₂ < n) (h02 : x₀ ≠ x₂) (hA0 : 0 < A x₁ x₀)
    (hA2 : 0 < A x₁ x₂) (e0 : Y x₀ = Y x₁) (e2 : Y x₂ = Y x₁) (hnd : ¬ CompADE A x₁) :
    (∀ x, Reach A x₁ x → Y x ≤ Y x₁) ∧ (∀ x, Reach A x₁ x → VTypeC n A Y (Y x₁) x) ∧
      (∀ i j, Reach A x₁ i → A i j ≤ 1) ∧
      (∀ x, x < n → DescV n A Y x → Forky n A x) ∧ 4 ≤ Y x₁ ∧ Y x₁ ≤ 10 ∧
      ∃ v u, Reach A x₁ v ∧ v < n ∧ u < n ∧ EndV n A Y (Y x₁) v ∧ 0 < A v u ∧ Y u = Y x₁ ∧
        TrunkV n A Y (Y x₁) u ∧
        (EndE2 n A Y v u ∨ EndE1 n A Y v u ∨ EndDD n A Y v u) := by
  obtain ⟨hall, hvt⟩ := hq.plateau_classification hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  obtain ⟨ws, hW⟩ := compList_exists hq.supp hx₁
  have hq' := hq.restrict hW
  have hconn := hW.conn hq.symm
  have hloop' : ∀ i < ws.length, resA ws A i i = 0 := fun i hi => by
    rw [CompList.res hi hi]; exact hloop _
  obtain ⟨i1, hi1, g1⟩ := hW.idx (Reach.refl x₁)
  obtain ⟨i0, hi0, g0⟩ := hW.idx (Reach.step (Reach.refl x₁) hA0)
  obtain ⟨i2, hi2, g2⟩ := hW.idx (Reach.step (Reach.refl x₁) hA2)
  have hnd' : ¬ ∃ P vs, (IsFiniteADE P ∨ IsAffineADE P) ∧ IsoTo ws.length (resA ws A) P vs :=
    fun ⟨P, vs, hP, hiso⟩ => hnd (hW.compADE hP hiso)
  obtain ⟨P, vs, hP, hemb, hni⟩ := hq'.nonADE_core (by omega) hconn hloop' hnd'
  have r0 : 0 < resA ws A i1 i0 := by rw [CompList.res hi1 hi0, g1, g0]; exact hA0
  have r2 : 0 < resA ws A i1 i2 := by rw [CompList.res hi1 hi2, g1, g2]; exact hA2
  have n02 : i0 ≠ i2 := fun e => h02 (by rw [← g0, ← g2, e])
  obtain ⟨-, -, hs1, -, h4, h10, v, u, hv, hu, hE, hAu, huc, hS⟩ :=
    clean_plateau_ends hq' hconn hloop' hP hemb hni hi0 hi1 hi2 n02 r0 r2
      (by show Y _ = Y _; rw [g0, g1]; exact e0) (by show Y _ = Y _; rw [g2, g1]; exact e2)
  simp only [g1] at h4 h10 hE huc hS
  have hEv := hW.endV hv hE
  have hrv := hW.getD_reach hv
  refine ⟨hall, hvt, fun i j hi => ?_, fun x hx hD => ?_, h4, h10, ws.getD v 0, ws.getD u 0,
    hrv, hW.getD_lt hv, hW.getD_lt hu, hEv, CompList.pos hv hu hAu, huc,
    hq.end_nbr_trunk hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 hrv hEv (hW.getD_lt hu)
      (CompList.pos hv hu hAu) huc, ?_⟩
  · by_cases hA : A i j = 0
    · omega
    obtain ⟨i', hi', gi⟩ := hW.idx hi
    obtain ⟨j', hj', gj⟩ := hW.nbr hi (Nat.pos_of_ne_zero hA)
    have := hs1 i' j'
    rw [CompList.res hi' hj', gi, gj] at this; exact this
  · obtain ⟨p, hp, hAp, hlt, -⟩ := hD
    exact hq.desc_forky hx hp hAp hlt
  · rcases hS with h | h | h
    · exact Or.inl (hW.endE2 hv hu h)
    · exact Or.inr (Or.inl (hW.endE1 hv hu h))
    · exact Or.inr (Or.inr (hW.endDD hv hu h))

end CleanTrunk
end N2.Quiver
