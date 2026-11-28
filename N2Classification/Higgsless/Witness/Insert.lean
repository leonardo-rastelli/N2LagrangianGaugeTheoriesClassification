import N2Classification.Higgsless.Witness.Loop
import N2Classification.Higgsless.Witness.Spin

/-!
# Trunk insertion: witnesses for chains of every length

Paper §3.5 ("Chain trunk", "Single loops"): a block `Y` on an edge `s – u` (`s` an `SO` node,
`u` a `USp` node) can be *transmitted* along any trunk `s – u₁ – s₁ – u₂ – ⋯ – s_k – u` with
`dim uⱼ = dim u`, `dim sⱼ = dim s`, by placing `Y, iY, Y, iY, …, Y` on its `2k+1` edges: at each
new `USp` node the contributions `YᵀY` and `(iY)ᵀ(iY)` cancel, at each new `SO` node
`YJYᵀ` and `(iY)J(iY)ᵀ` cancel, and the two old endpoints see exactly what they saw before.

`insQ q e0 N k` is `q` with edge `e0` replaced by such a trunk (`2k` new nodes `N, …, N+2k-1`,
`N` above every node of `q`; edge `e0` now ends at `u₁ = N`, the new edges are appended), and
`insC Q e0 n k` the transmitted configuration.  Main results (all `k ≥ 1`):

* `mom_ins_old`: at every old node the moment map is unchanged;
* `mom_ins_new`: at every new node it vanishes;
* `Witness.insert`, `SpinWitness.insert`: a witness on `q` whose walk avoids `e0`, or uses only
  `e0`, gives a witness on `insQ q e0 N k`.

This is the parametric (all lengths) replacement for the families of kernel-checked
certificates `wDtuu3 … wDtuu11`, `wDtoo3 … wDtoo11`, `wDtuo2 … wDtuo10`, `wP1_0 … wP1_10`,
`wU6P2L0 … wU6P2L5`, `wSpinC8 …`.
-/

namespace N2.HW

/-! ## Generalities -/

section
variable {R : Type} [Lean.Grind.CommRing R]

theorem fsum_add_range (n m : Nat) (f : Nat → R) :
    fsum (n + m) f = fsum n f + fsum m (fun j => f (n + j)) := by
  induction m with
  | zero => show fsum n f = fsum n f + 0; grind
  | succ m ih => rw [← Nat.add_assoc, fsum_succ, ih, fsum_succ]; grind

/-- The `SO`-end contribution of a block `A` (`USp` end of dimension `d`). -/
def soC (d : Nat) (A : Mat R) : Mat R := mmul d (mmul d A Jm) (tp A)
/-- The `USp`-end contribution of a block `A` (`SO` end of dimension `d`). -/
def spC (d : Nat) (A : Mat R) : Mat R := mmul d (tp A) A

theorem emom_eq (q : OSQ) (Q : Config R) (v e a b : Nat) :
    emom q Q v e a b =
      (if q.eso e = v then soC (q.dim (q.esp e)) (Q e) a b else 0) +
      (if q.esp e = v then spC (q.dim (q.eso e)) (Q e) a b else 0) := rfl

theorem tp_smul (c : R) (A : Mat R) : tp (msmul c A) = msmul c (tp A) := rfl

theorem soC_smul (d : Nat) (c : R) (A : Mat R) : soC d (msmul c A) = msmul (c * c) (soC d A) := by
  unfold soC; rw [tp_smul, mmul_smul_left, mmul_smul_left, mmul_smul_right, msmul_msmul]

theorem spC_smul (d : Nat) (c : R) (A : Mat R) : spC d (msmul c A) = msmul (c * c) (spC d A) := by
  unfold spC; rw [tp_smul, mmul_smul_left, mmul_smul_right, msmul_msmul]

end

/-! ## The inserted trunk -/

/-- New edge `j < 2k` of the trunk: `j` even joins `s_{j/2+1} = N+j+1` to `u_{j/2+1} = N+j`;
`j` odd joins `s = N+j` to the next `USp` node (`u` itself for the last edge). -/
def insEdge (u N k j : Nat) : Nat × Nat :=
  if j % 2 = 0 then (N + j + 1, N + j) else (N + j, if j + 1 = 2 * k then u else N + j + 1)

/-- `q` with edge `e0` replaced by a trunk with `2k` new nodes `N, …, N+2k-1`. -/
def insQ (q : OSQ) (e0 N k : Nat) : OSQ where
  so v := if v < N then q.so v else (v - N) % 2 == 1
  dim v := if v < N then q.dim v else if (v - N) % 2 = 0 then q.dim (q.esp e0) else q.dim (q.eso e0)
  edges := q.edges.set e0 (q.eso e0, N) ++ (List.range (2 * k)).map (insEdge (q.esp e0) N k)

/-- The transmitted configuration (`n = q.ne`): old edges unchanged, new edges `iY, Y, iY, …, Y`. -/
def insC (Q : Config GI) (e0 n : Nat) : Config GI := fun e =>
  if e < n then Q e else if (e - n) % 2 = 0 then msmul GI.I (Q e0) else Q e0

section
variable (q : OSQ) (e0 N k : Nat)

theorem insQ_ne : (insQ q e0 N k).ne = q.ne + 2 * k := by
  simp [insQ, OSQ.ne]

theorem insQ_getD_old {e : Nat} (he : e < q.ne) :
    (insQ q e0 N k).edges.getD e (0, 0) =
      if e = e0 then (q.eso e0, N) else q.edges.getD e (0, 0) := by
  have hl : e < (q.edges.set e0 (q.eso e0, N)).length := by simpa [OSQ.ne] using he
  simp only [insQ, List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_set]
  have : e < q.edges.length := he
  by_cases h : e = e0
  · subst h; simp [this]
  · simp [Ne.symm h, h]

theorem insQ_getD_new {j : Nat} (hj : j < 2 * k) :
    (insQ q e0 N k).edges.getD (q.ne + j) (0, 0) = insEdge (q.esp e0) N k j := by
  have hl : (q.edges.set e0 (q.eso e0, N)).length = q.ne := by simp [OSQ.ne]
  simp only [insQ, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
  simp [hj]

theorem insQ_eso_old {e : Nat} (he : e < q.ne) : (insQ q e0 N k).eso e = q.eso e := by
  show ((insQ q e0 N k).edges.getD e (0, 0)).1 = (q.edges.getD e (0, 0)).1
  rw [insQ_getD_old q e0 N k he]
  split
  · next h => subst h; rfl
  · rfl

theorem insQ_esp_old {e : Nat} (he : e < q.ne) (hne : e ≠ e0) :
    (insQ q e0 N k).esp e = q.esp e := by
  show ((insQ q e0 N k).edges.getD e (0, 0)).2 = (q.edges.getD e (0, 0)).2
  rw [insQ_getD_old q e0 N k he, if_neg hne]

theorem insQ_esp_e0 (he0 : e0 < q.ne) : (insQ q e0 N k).esp e0 = N := by
  show ((insQ q e0 N k).edges.getD e0 (0, 0)).2 = _
  rw [insQ_getD_old q e0 N k he0, if_pos rfl]

theorem insQ_eso_new {j : Nat} (hj : j < 2 * k) :
    (insQ q e0 N k).eso (q.ne + j) = (insEdge (q.esp e0) N k j).1 := by
  show ((insQ q e0 N k).edges.getD (q.ne + j) (0, 0)).1 = _
  rw [insQ_getD_new q e0 N k hj]

theorem insQ_esp_new {j : Nat} (hj : j < 2 * k) :
    (insQ q e0 N k).esp (q.ne + j) = (insEdge (q.esp e0) N k j).2 := by
  show ((insQ q e0 N k).edges.getD (q.ne + j) (0, 0)).2 = _
  rw [insQ_getD_new q e0 N k hj]

theorem insQ_dim_old {v : Nat} (hv : v < N) : (insQ q e0 N k).dim v = q.dim v := by
  simp [insQ, hv]

theorem insQ_so_old {v : Nat} (hv : v < N) : (insQ q e0 N k).so v = q.so v := by
  simp [insQ, hv]

end

/-! ## Moment maps -/

section
variable {q : OSQ} {e0 N k : Nat}

theorem insC_old (Q : Config GI) {e : Nat} (he : e < q.ne) : insC Q e0 q.ne e = Q e := by
  simp [insC, he]

theorem insC_new (Q : Config GI) (j : Nat) : insC Q e0 q.ne (q.ne + j) =
    if j % 2 = 0 then msmul GI.I (Q e0) else Q e0 := by
  simp [insC, show ¬ (q.ne + j < q.ne) by omega]

theorem ie_fst (u N k j : Nat) : (insEdge u N k j).1 = N + (if j % 2 = 0 then j + 1 else j) := by
  unfold insEdge; split <;> simp; omega

theorem ie_snd (u N k j : Nat) : (insEdge u N k j).2 =
    if j % 2 = 0 then N + j else if j + 1 = 2 * k then u else N + j + 1 := by
  unfold insEdge; split <;> rfl

theorem insQ_dim_esp_new (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    {j : Nat} (hj : j < 2 * k) :
    (insQ q e0 N k).dim ((insEdge (q.esp e0) N k j).2) = q.dim (q.esp e0) := by
  rw [ie_snd]
  have hu := (hN e0 he0).2
  by_cases h : j % 2 = 0
  · simp [h, insQ, show ¬ (N + j < N) by omega]
  · simp only [h, if_false]
    by_cases h2 : j + 1 = 2 * k
    · simp [h2, insQ, hu]
    · simp [h2, insQ, show ¬ (N + j + 1 < N) by omega, show (N + j + 1 - N) % 2 = 0 by omega]

theorem insQ_dim_eso_new {j : Nat} :
    (insQ q e0 N k).dim ((insEdge (q.esp e0) N k j).1) = q.dim (q.eso e0) := by
  rw [ie_fst]
  by_cases h : j % 2 = 0
  · simp [h, insQ, show ¬ (N + (j + 1) < N) by omega, show ¬ ((j + 1) % 2 = 0) by omega]
  · simp [h, insQ, show ¬ (N + j < N) by omega]

/-- Sign of the square of the factor on new edge `j` (`i² = -1` on even edges). -/
def isg (j : Nat) : GI := if j % 2 = 0 then -1 else 1

theorem emom_ins_new (Q : Config GI) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    {j : Nat} (hj : j < 2 * k) (w a b : Nat) :
    emom (insQ q e0 N k) (insC Q e0 q.ne) w (q.ne + j) a b =
      (if (insEdge (q.esp e0) N k j).1 = w then isg j else 0) * soC (q.dim (q.esp e0)) (Q e0) a b +
      (if (insEdge (q.esp e0) N k j).2 = w then isg j else 0) * spC (q.dim (q.eso e0)) (Q e0) a b := by
  rw [emom_eq, insQ_eso_new q e0 N k hj, insQ_esp_new q e0 N k hj,
    insQ_dim_esp_new he0 hN hj, insQ_dim_eso_new, insC_new]
  by_cases hp : j % 2 = 0
  · simp only [hp, if_true, soC_smul, spC_smul, GI.I_mul_I, isg]
    unfold msmul
    split <;> split <;> grind
  · simp only [hp, if_false, isg]
    split <;> split <;> grind

theorem cnt_fst (hk : 1 ≤ k) (u w : Nat) :
    fsum (2 * k) (fun j => if (insEdge u N k j).1 = w then isg j else 0) = 0 := by
  by_cases hw : N ≤ w ∧ w < N + 2 * k ∧ (w - N) % 2 = 1
  · rw [fsum_two (p := w - N) (p' := w - N - 1) (by omega) (by omega) (by omega) (fun j hj h1 h2 => by
      rw [ie_fst]; (repeat' split) <;> first | rfl | omega)]
    rw [ie_fst, ie_fst]
    have h1 : (w - N) % 2 ≠ 0 := by omega
    have h2 : (w - N - 1) % 2 = 0 := by omega
    simp only [h1, h2, if_true, if_false]
    rw [if_pos (by omega), if_pos (by omega)]
    simp only [isg, h1, h2, if_true, if_false]; decide
  · exact fsum_eq_zero _ (fun j hj => by
      rw [ie_fst]; (repeat' split) <;> first | rfl | omega)

theorem cnt_snd (hk : 1 ≤ k) {u : Nat} (hu : u < N) (w : Nat) :
    fsum (2 * k) (fun j => if (insEdge u N k j).2 = w then isg j else 0) =
      (if w = u then 1 else 0) + (if w = N then -1 else 0) := by
  have side : ∀ j, (if (insEdge u N k j).2 = w then isg j else 0) =
      if (if j % 2 = 0 then N + j else if j + 1 = 2 * k then u else N + j + 1) = w then isg j else 0 := by
    intro j; rw [ie_snd]
  by_cases hwu : w = u
  · subst hwu
    rw [fsum_single (p := 2 * k - 1) (by omega) (fun j hj hne => by
      rw [side]; (repeat' split) <;> first | rfl | omega)]
    rw [side]
    have h1 : (2 * k - 1) % 2 ≠ 0 := by omega
    simp only [h1, if_false, show 2 * k - 1 + 1 = 2 * k by omega, if_true, isg]
    rw [if_neg (by omega)]; decide
  · by_cases hwN : w = N
    · subst hwN
      rw [fsum_single (p := 0) (by omega) (fun j hj hne => by
        rw [side]; (repeat' split) <;> first | rfl | omega)]
      rw [side]; simp [isg, hwu] <;> grind
    · rw [if_neg hwu, if_neg hwN]
      by_cases hw : N < w ∧ w < N + 2 * k ∧ (w - N) % 2 = 0
      · rw [fsum_two (p := w - N) (p' := w - N - 1) (by omega) (by omega) (by omega) (fun j hj h1 h2 => by
          rw [side]; (repeat' split) <;> first | rfl | omega)]
        rw [side, side]
        have h1 : (w - N) % 2 = 0 := hw.2.2
        have h2 : (w - N - 1) % 2 ≠ 0 := by omega
        have h3 : ¬ (w - N - 1 + 1 = 2 * k) := by omega
        simp only [h1, h2, h3, if_true, if_false]
        rw [if_pos (by omega), if_pos (by omega)]
        simp only [isg, h1, h2, if_true, if_false]; decide
      · exact fsum_eq_zero _ (fun j hj => by
          rw [side]; (repeat' split) <;> first | rfl | omega)

theorem new_part (Q : Config GI) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    (hk : 1 ≤ k) (w a b : Nat) :
    fsum (2 * k) (fun j => emom (insQ q e0 N k) (insC Q e0 q.ne) w (q.ne + j) a b) =
      ((if w = q.esp e0 then 1 else 0) + (if w = N then -1 else 0)) *
        spC (q.dim (q.eso e0)) (Q e0) a b := by
  rw [fsum_congr _ (fun j hj => emom_ins_new Q he0 hN hj w a b), fsum_add, fsum_mul_right,
    fsum_mul_right, cnt_fst hk, cnt_snd hk (hN e0 he0).2]
  grind

theorem fsum_sub' (n : Nat) (f g : Nat → GI) :
    fsum n (fun e => f e - g e) = fsum n f - fsum n g := by
  have := fsum_add n f (fun e => - g e)
  rw [fsum_neg] at this
  rw [show fsum n f - fsum n g = fsum n f + -fsum n g by grind, ← this]
  exact fsum_congr _ (fun _ _ => by grind)

/-- The old edges, seen from the new quiver. -/
theorem old_part (Q : Config GI) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    (w a b : Nat) :
    fsum q.ne (fun e => emom (insQ q e0 N k) (insC Q e0 q.ne) w e a b) =
      fsum q.ne (fun e => emom q Q w e a b) +
      ((if w = N then 1 else 0) - (if w = q.esp e0 then 1 else 0)) *
        spC (q.dim (q.eso e0)) (Q e0) a b := by
  have hold : ∀ e < q.ne, emom (insQ q e0 N k) (insC Q e0 q.ne) w e a b =
      emom q Q w e a b + (if e = e0 then ((if w = N then 1 else 0) - (if w = q.esp e0 then 1 else 0)) *
        spC (q.dim (q.eso e0)) (Q e0) a b else 0) := by
    intro e he
    rw [emom_eq, emom_eq, insQ_eso_old q e0 N k he, insC_old Q he,
      insQ_dim_old q e0 N k (hN e he).1]
    by_cases h : e = e0
    · subst h
      rw [insQ_esp_e0 q e N k he]
      have hd2 : (insQ q e N k).dim N = q.dim (q.esp e) := by simp [insQ]
      rw [hd2]
      have hu := (hN e he).2
      (repeat' split) <;> (first | omega | grind)
    · rw [insQ_esp_old q e0 N k he h, insQ_dim_old q e0 N k (hN e he).2, if_neg h]
      grind
  rw [fsum_congr _ hold, fsum_add]
  congr 1
  rw [fsum_single he0 (fun e _ he => by rw [if_neg he]), if_pos rfl]

/-- **Old nodes**: the moment map is unchanged. -/
theorem mom_ins_old (Q : Config GI) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    (hk : 1 ≤ k) {w : Nat} (hw : w < N) (a b : Nat) :
    mom (insQ q e0 N k) (insC Q e0 q.ne) w a b = mom q Q w a b := by
  unfold mom
  rw [insQ_ne, fsum_add_range, new_part Q he0 hN hk, old_part Q he0 hN,
    if_neg (by omega : w ≠ N)]
  grind

/-- **New nodes**: the moment map vanishes. -/
theorem mom_ins_new (Q : Config GI) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N)
    (hk : 1 ≤ k) {w : Nat} (hw : N ≤ w) (a b : Nat) :
    mom (insQ q e0 N k) (insC Q e0 q.ne) w a b = 0 := by
  unfold mom
  rw [insQ_ne, fsum_add_range, new_part Q he0 hN hk, old_part Q he0 hN,
    if_neg (by have := (hN e0 he0).2; omega : w ≠ q.esp e0)]
  have h0 : fsum q.ne (fun e => emom q Q w e a b) = 0 :=
    fsum_eq_zero _ (fun e he => by
      rw [emom_eq, if_neg (by have := (hN e he).1; omega), if_neg (by have := (hN e he).2; omega)]
      grind)
  rw [h0]
  grind

end

/-! ## Walks -/

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- Data of a step that the walk matrices see. -/
def StepAgree (q q' : OSQ) (Q Q' : Config R) (t : Step) : Prop :=
  Q t.e = Q' t.e ∧ q.dim (t.src q) = q'.dim (t.src q') ∧ q.so (t.src q) = q'.so (t.src q') ∧
    q.dim (t.tgt q) = q'.dim (t.tgt q') ∧ q.so (t.tgt q) = q'.so (t.tgt q')

theorem Zw_congr2 (q q' : OSQ) (Q Q' : Config R) :
    ∀ (s : Step) (ss : List Step), (∀ t ∈ s :: ss, StepAgree q q' Q Q' t) →
      Zw q Q s ss = Zw q' Q' s ss := by
  intro s ss
  induction ss generalizing s with
  | nil =>
    intro h
    obtain ⟨h1, -⟩ := h s (by simp)
    simp only [Zw, X, h1]
  | cons t ts ih =>
    intro h
    obtain ⟨h1, -, -, h4, h5⟩ := h s (by simp)
    rw [Zw, Zw, ih t (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    simp only [pm, Pf, X, h1, h4, h5]

theorem wtrace_congr2 (q q' : OSQ) (Q Q' : Config R) (s : Step) (ss : List Step)
    (h : ∀ t ∈ s :: ss, StepAgree q q' Q Q' t) : wtrace q Q s ss = wtrace q' Q' s ss := by
  obtain ⟨-, h2, h3, -, -⟩ := h s (by simp)
  unfold wtrace
  rw [Zw_congr2 q q' Q Q' s ss h]
  simp only [pm, Pf, h2, h3]

theorem chain_transport (q q' : OSQ) (f : Nat → Nat) :
    ∀ (s : Step) (ss : List Step),
      (∀ t ∈ s :: ss, t.src q' = f (t.src q) ∧ t.tgt q' = f (t.tgt q)) → Chain q s ss → Chain q' s ss := by
  intro s ss
  induction ss generalizing s with
  | nil => intro _ _; trivial
  | cons t ts ih =>
    intro h hc
    obtain ⟨hst, hc'⟩ := hc
    refine ⟨?_, ih t (fun u hu => h u (List.mem_cons_of_mem _ hu)) hc'⟩
    rw [(h s (by simp)).2, (h t (by simp)).1, hst]

theorem lastTgt_transport (q q' : OSQ) (f : Nat → Nat) :
    ∀ (s : Step) (ss : List Step),
      (∀ t ∈ s :: ss, t.tgt q' = f (t.tgt q)) → lastTgt q' s ss = f (lastTgt q s ss) := by
  intro s ss
  induction ss generalizing s with
  | nil => intro h; exact h s (by simp)
  | cons t ts ih =>
    intro h
    exact ih t (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem closed_transport (q q' : OSQ) (f : Nat → Nat) (s : Step) (ss : List Step)
    (h : ∀ t ∈ s :: ss, t.src q' = f (t.src q) ∧ t.tgt q' = f (t.tgt q)) (hc : Closed q s ss) :
    Closed q' s ss :=
  ⟨chain_transport q q' f s ss h hc.1, by
    rw [lastTgt_transport q q' f s ss (fun t ht => (h t ht).2), hc.2, (h s (by simp)).1]⟩

end

/-- The walks for which insertion is harmless: avoiding `e0`, or running along `e0` only. -/
def InsWalk (q : OSQ) (e0 : Nat) (s : Step) (ss : List Step) : Prop :=
  (∀ t ∈ s :: ss, t.e < q.ne ∧ t.e ≠ e0) ∨ (∀ t ∈ s :: ss, t.e = e0)

section
variable {q : OSQ} {e0 N k : Nat}

theorem ins_step_data (hq : q.WF) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) {s : Step} {ss : List Step}
    (hw : InsWalk q e0 s ss) :
    ∃ f : Nat → Nat, ∀ t ∈ s :: ss, t.e < q.ne ∧
      t.src (insQ q e0 N k) = f (t.src q) ∧ t.tgt (insQ q e0 N k) = f (t.tgt q) ∧
      (insQ q e0 N k).dim (f (t.src q)) = q.dim (t.src q) ∧
      (insQ q e0 N k).so (f (t.src q)) = q.so (t.src q) ∧
      (insQ q e0 N k).dim (f (t.tgt q)) = q.dim (t.tgt q) ∧
      (insQ q e0 N k).so (f (t.tgt q)) = q.so (t.tgt q) := by
  rcases hw with h | h
  · refine ⟨id, fun t ht => ?_⟩
    obtain ⟨hlt, hne⟩ := h t ht
    have e1 := insQ_eso_old q e0 N k hlt
    have e2 := insQ_esp_old q e0 N k hlt hne
    have b := hN t.e hlt
    simp only [Step.src, Step.tgt, id]
    cases t.fwd <;>
      simp [e1, e2, insQ_dim_old q e0 N k b.1, insQ_dim_old q e0 N k b.2,
        insQ_so_old q e0 N k b.1, insQ_so_old q e0 N k b.2, hlt]
  · refine ⟨fun x => if x = q.esp e0 then N else x, fun t ht => ?_⟩
    have hte := h t ht
    have e1 := insQ_eso_old q e0 N k he0
    have e2 := insQ_esp_e0 q e0 N k he0
    have b := hN e0 he0
    have ty := hq.edge_types e0 he0
    have hne : q.eso e0 ≠ q.esp e0 := by
      intro hh; rw [hh] at ty; rw [ty.1] at ty; exact absurd ty.2 (by decide)
    have dN : (insQ q e0 N k).dim N = q.dim (q.esp e0) := by simp [insQ]
    have sN : (insQ q e0 N k).so N = q.so (q.esp e0) := by simp [insQ, ty.2]
    simp only [Step.src, Step.tgt, hte]
    cases t.fwd <;>
      simp [e1, e2, hne, insQ_dim_old q e0 N k b.1, insQ_so_old q e0 N k b.1, dN, sN, he0]

theorem ins_agree (hq : q.WF) (Q : Config GI) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) {s : Step} {ss : List Step}
    (hw : InsWalk q e0 s ss) :
    (∀ t ∈ s :: ss, StepAgree q (insQ q e0 N k) Q (insC Q e0 q.ne) t) ∧
    (Closed q s ss → Closed (insQ q e0 N k) s ss) ∧ (∀ t ∈ s :: ss, t.e < q.ne) := by
  obtain ⟨f, hf⟩ := ins_step_data (k := k) hq he0 hN hw
  refine ⟨fun t ht => ?_, closed_transport _ _ f s ss (fun t ht => ⟨(hf t ht).2.1, (hf t ht).2.2.1⟩),
    fun t ht => (hf t ht).1⟩
  obtain ⟨hlt, h1, h2, h3, h4, h5, h6⟩ := hf t ht
  exact ⟨(insC_old Q hlt).symm, by rw [h1, h3], by rw [h1, h4], by rw [h2, h5], by rw [h2, h6]⟩

end

/-! ## Witnesses -/

theorem insQ_wf {q : OSQ} {e0 N k : Nat} (hq : q.WF) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) : (insQ q e0 N k).WF := by
  have ty0 := hq.edge_types e0 he0
  constructor
  · intro e he
    rw [insQ_ne] at he
    by_cases hlt : e < q.ne
    · rw [insQ_eso_old q e0 N k hlt, insQ_so_old q e0 N k (hN e hlt).1]
      refine ⟨(hq.edge_types e hlt).1, ?_⟩
      by_cases h : e = e0
      · subst h; rw [insQ_esp_e0 q e N k hlt]; simp [insQ]
      · rw [insQ_esp_old q e0 N k hlt h, insQ_so_old q e0 N k (hN e hlt).2]
        exact (hq.edge_types e hlt).2
    · obtain ⟨j, rfl⟩ : ∃ j, e = q.ne + j := ⟨e - q.ne, by omega⟩
      have hj : j < 2 * k := by omega
      rw [insQ_eso_new q e0 N k hj, insQ_esp_new q e0 N k hj, ie_fst, ie_snd]
      by_cases hp : j % 2 = 0
      · simp only [hp, if_true]
        simp [insQ, show ¬ (N + (j + 1) < N) by omega, show ¬ (N + j < N) by omega]; omega
      · simp only [hp, if_false]
        refine ⟨by simp [insQ, show ¬ (N + j < N) by omega]; omega, ?_⟩
        by_cases h2 : j + 1 = 2 * k
        · simp only [h2, if_true]
          rw [insQ_so_old q e0 N k (hN e0 he0).2]; exact ty0.2
        · simp only [h2, if_false]
          simp [insQ, show ¬ (N + j + 1 < N) by omega]; omega
  · intro v hv
    by_cases hlt : v < N
    · rw [insQ_so_old q e0 N k hlt] at hv
      rw [insQ_dim_old q e0 N k hlt]; exact hq.usp_even v hv
    · simp only [insQ, hlt, if_false] at hv ⊢
      have : (v - N) % 2 = 0 := by simpa using hv
      simp only [this, if_true]
      exact hq.usp_even _ ty0.2

theorem insQ_fflat {q : OSQ} {e0 N k : Nat} {Q : Config GI} (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k) (hQ : FFlat q Q) :
    FFlat (insQ q e0 N k) (insC Q e0 q.ne) := by
  intro v a ha b hb
  by_cases hv : v < N
  · rw [mom_ins_old Q he0 hN hk hv]
    rw [insQ_dim_old q e0 N k hv] at ha hb
    exact hQ v a ha b hb
  · exact mom_ins_new Q he0 hN hk (by omega) a b

/-- **Trunk insertion for certificates.** -/
def Witness.insert {q : OSQ} (hq : q.WF) (W : Witness GI q) (e0 N k : Nat) (he0 : e0 < q.ne)
    (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k) (hw : InsWalk q e0 W.s W.ss) :
    Witness GI (insQ q e0 N k) where
  Q := insC W.Q e0 q.ne
  s := W.s
  ss := W.ss
  flat := insQ_fflat he0 hN hk W.flat
  inΓ := by
    have h := (ins_agree (k := k) hq W.Q he0 hN hw).2.2
    rw [insQ_ne]
    exact ⟨by have := h W.s (by simp); omega,
      fun t ht => by have := h t (List.mem_cons_of_mem _ ht); omega⟩
  closed := (ins_agree hq W.Q he0 hN hw).2.1 W.closed
  ne := by
    rw [← wtrace_congr2 _ _ _ _ _ _ (ins_agree hq W.Q he0 hN hw).1]; exact W.ne

/-- Spin nodes of the inserted quiver: the old ones. -/
def insSpin (spin : Nat → Bool) (N : Nat) (v : Nat) : Bool := if v < N then spin v else false

/-- **Trunk insertion for `Spin(7)` certificates.** -/
def SpinWitness.insert {q : OSQ} {spin : Nat → Bool} (hq : q.WF) (W : SpinWitness q spin)
    (e0 N k : Nat) (he0 : e0 < q.ne) (hN : ∀ e < q.ne, q.eso e < N ∧ q.esp e < N) (hk : 1 ≤ k)
    (hw : InsWalk q e0 W.s W.ss) :
    SpinWitness (insQ q e0 N k) (insSpin spin N) where
  Q := insC W.Q e0 q.ne
  s := W.s
  ss := W.ss
  flat := by
    intro v
    by_cases hv : v < N
    · have h := W.flat v
      simp only [insSpin, hv, if_true]
      have hm : mom (insQ q e0 N k) (insC W.Q e0 q.ne) v = mom q W.Q v := by
        funext a b; exact mom_ins_old W.Q he0 hN hk hv a b
      rw [hm, insQ_dim_old q e0 N k hv]
      exact h
    · simp only [insSpin, hv, if_false]
      refine ⟨fun _ a _ b _ => mom_ins_new W.Q he0 hN hk (by omega) a b, fun h => absurd h (by decide)⟩
  closed := (ins_agree hq W.Q he0 hN hw).2.1 W.closed
  ne := by
    rw [← wtrace_congr2 _ _ _ _ _ _ (ins_agree hq W.Q he0 hN hw).1]; exact W.ne

end N2.HW
