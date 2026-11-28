import N2Classification.Higgsless.Classify.DtOK

/-!
# `D̃` placements on the pattern vertices of a tree context (`arm_`)

`ArmDt C M` places `D̃_M` (`USp` ends, `M` even) on the pattern vertices of a tree context
`C : TreeCtx s P`: path vertices `0 … M` and real leaves go to pattern vertices (`p`), real
`D̃` edges to pattern edges (`pe`) with one role per `D̃` vertex (`ρ`); the leaves `M + 2`
(at `0`) and `M + 4` (at `M`) may be virtual: a residual `½□` (`clLeafOK`, so also the
large-rank leaves) at a `USp` end.

`ArmDt.toDt` gives the chain data `ClDt s false M` (`Classify/BigPl.lean`), and
`ArmDt.witness'` a Higgs witness of every flavor-free realisation when no path vertex is an
`SO(8)` (local uniformity `ArmDt.uni_noD4`; no `D4Uniform`).  This is the
uniform `D̃` used along unbounded arms: two interior `½□` vertices of an `A` path, or one on the
long arm of a `D` shape.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- **The skeleton edge of a pattern edge, read from one end.** -/
theorem arm_edgeOK {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b) {ρa ρb : Role}
    (ra : roleOf (C.K a) (C.Rp e a) = some ρa) (rb : roleOf (C.K b) (C.Rp e b) = some ρb) :
    EdgeOK s (s.edges.getD (C.ks e) dE) (decide ((s.edges.getD (C.ks e) dE).a = C.vx a))
      (C.vx a) (C.vx b) ρa ρb := by
  have hl := Ends.lt C he h
  have hab : C.vx a ≠ C.vx b := fun h' => Ends.ne C he h (C.vx_inj hl.1 hl.2 h')
  have ho := Ends.oend C he h
  have hi := Ends.inc C he h
  unfold K Rp at ra rb
  unfold sE at ho hi ra rb
  generalize s.edges.getD (C.ks e) dE = E at ho hi ra rb ⊢
  unfold EdgeOK
  by_cases ha : E.a = C.vx a
  · have hb : E.b = C.vx b := by unfold ade_oend at ho; rw [if_pos ha] at ho; exact ho
    rw [decide_eq_true ha, if_pos rfl]
    unfold ade_crep at ra rb
    rw [if_pos ha] at ra
    rw [if_neg (by rw [ha]; exact hab)] at rb
    exact ⟨ha, hb, by rw [ha]; exact ra, by rw [hb]; exact rb⟩
  · have hb : E.b = C.vx a := by rcases hi with h | h; exact absurd h ha; exact h
    have ha' : E.a = C.vx b := by unfold ade_oend at ho; rw [if_neg ha] at ho; exact ho
    rw [decide_eq_false ha]
    simp only [Bool.false_eq_true, if_false]
    unfold ade_crep at ra rb
    rw [if_neg ha] at ra
    rw [if_pos ha'] at rb
    exact ⟨hb, ha', by rw [hb]; exact ra, by rw [ha']; exact rb⟩

end TreeCtx

/-- **`D̃_M` on the pattern of a tree context** (`USp` ends, `M` even, virtual leaves only at
`M + 2`, `M + 4`). -/
structure ArmDt {s : Skeleton} {P : Pattern} (C : TreeCtx s P) (M : Nat) where
  p : Nat → Nat
  pe : Nat → Nat
  virt : Nat → Bool
  ρ : Nat → Role
  hM : M % 2 = 0
  vv : ∀ v < M + 5, virt v = true → v = M + 2 ∨ v = M + 4
  v1 : M = 0 → virt (M + 2) = true → virt (M + 4) = false
  vp : virt (M + 2) = true → p (M + 2) = p 0
  vp' : virt (M + 4) = true → p (M + 4) = p M
  hp : ∀ v < M + 5, p v < P.m
  inj : ∀ v < M + 5, ∀ v' < M + 5, virt v = false → virt v' = false → p v = p v' → v = v'
  so4 : ∀ v < M + 5, virt v = false → C.K (p v) ≠ .so4
  he : ∀ e < M + 4, virt (pE (dtilde M) e).1 = false → virt (pE (dtilde M) e).2 = false →
    pe e < P.edges.length ∧ C.Ends (pe e) (p (pE (dtilde M) e).1) (p (pE (dtilde M) e).2) ∧
    roleOf (C.K (p (pE (dtilde M) e).1)) (C.Rp (pe e) (p (pE (dtilde M) e).1)) =
      some (ρ (pE (dtilde M) e).1) ∧
    roleOf (C.K (p (pE (dtilde M) e).2)) (C.Rp (pe e) (p (pE (dtilde M) e).2)) =
      some (ρ (pE (dtilde M) e).2)
  t0 : roleSO (ρ 0) = false
  lf0 : virt (M + 2) = true → leafRole (C.K (p 0)) = some (ρ 0) ∧
    clLeafOK (C.K (p 0)) (s.nodes.getD (C.vx (p 0)) dfltNode).residual = true
  lfM : virt (M + 4) = true → leafRole (C.K (p M)) = some (ρ M) ∧
    clLeafOK (C.K (p M)) (s.nodes.getD (C.vx (p M)) dfltNode).residual = true

namespace ArmDt
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {M : Nat} (T : ArmDt C M)

theorem real_path {v : Nat} (hv : v ≤ M) : T.virt v = false := by
  cases h : T.virt v
  · rfl
  · rcases T.vv v (by omega) h with h' | h' <;> omega

theorem real_odd (j : Nat) (hj : j = 0 ∨ j = 2) : T.virt (M + 1 + j) = false := by
  cases h : T.virt (M + 1 + j)
  · rfl
  · rcases T.vv _ (by omega) h with h' | h' <;> omega

/-- A real incident `D̃` edge of every real vertex. -/
theorem inc_real {v : Nat} (hv : v < M + 5) (hr : T.virt v = false) :
    ∃ e < M + 4, T.virt (pE (dtilde M) e).1 = false ∧ T.virt (pE (dtilde M) e).2 = false ∧
      ((pE (dtilde M) e).1 = v ∨ (pE (dtilde M) e).2 = v) := by
  have r0 := T.real_odd 0 (Or.inl rfl)
  have r2 := T.real_odd 2 (Or.inr rfl)
  simp only [Nat.add_zero] at r0
  by_cases hvM : v ≤ M
  · by_cases hlt : v < M
    · refine ⟨4 + v, by omega, ?_⟩
      rw [dt_pE_path M hlt]
      exact ⟨T.real_path (by omega), T.real_path (by omega), Or.inl rfl⟩
    · have : v = M := by omega
      subst this
      refine ⟨2, by omega, ?_⟩
      rw [dt_pE_leaf v (by omega)]
      simp only [show ¬ (2 < 2) from by omega, if_false]
      exact ⟨r2, T.real_path (Nat.le_refl _), by simp⟩
  · refine ⟨v - M - 1, by omega, ?_⟩
    rw [dt_pE_leaf M (by omega), show M + 1 + (v - M - 1) = v by omega]
    exact ⟨hr, T.real_path (by split <;> omega), Or.inl rfl⟩

variable {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- Roles at the two ends of a real `D̃` edge: self-dual, of opposite types, dimension `≥ 2`. -/
theorem edge_roles {e : Nat} (he : e < M + 4) (h1 : T.virt (pE (dtilde M) e).1 = false)
    (h2 : T.virt (pE (dtilde M) e).2 = false) :
    (ade_SD (T.ρ (pE (dtilde M) e).1)).isSome ∧ (ade_SD (T.ρ (pE (dtilde M) e).2)).isSome ∧
    roleSO (T.ρ (pE (dtilde M) e).2) = !roleSO (T.ρ (pE (dtilde M) e).1) ∧
    2 ≤ roleDim (T.ρ (pE (dtilde M) e).1) ∧ 2 ≤ roleDim (T.ρ (pE (dtilde M) e).2) := by
  obtain ⟨hpe, hE, ra, rb⟩ := T.he e he h1 h2
  obtain ⟨-, -, F3⟩ := C.view D hfs hff hpe hE
  have hv1 : (pE (dtilde M) e).1 < M + 5 := by
    rcases fir_dt_ends M he with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp only <;> (try split) <;> omega
  have hv2 : (pE (dtilde M) e).2 < M + 5 := by
    rcases fir_dt_ends M he with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp only <;> (try split) <;> omega
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, -, d1, d2, -⟩ :=
    F3 (T.so4 _ hv1 h1) (T.so4 _ hv2 h2)
  rw [ra] at r1; rw [rb] at r2
  injection r1 with r1; injection r2 with r2
  subst r1 r2
  exact ⟨s1, s2, so, d2, d1⟩

/-- **Types**: `USp` on the even path vertices, `SO` on the odd ones and on the leaves. -/
theorem types {v : Nat} (hv : v < M + 5) (hr : T.virt v = false) :
    roleSO (T.ρ v) = dtT false M v := by
  have path : ∀ i ≤ M, roleSO (T.ρ i) = dtT false M i := by
    intro i
    induction i with
    | zero => intro _; rw [T.t0, dtT_path (by omega)]; rfl
    | succ i ih =>
      intro hi
      have hp := dt_pE_path M (i := i) (by omega)
      have := (T.edge_roles D hfs hff (e := 4 + i) (by omega) (by rw [hp]; exact T.real_path (by omega))
        (by rw [hp]; exact T.real_path (by omega))).2.2.1
      rw [hp] at this
      simp only at this
      rw [this, ih (by omega), dtT_path (by omega), dtT_path (by omega)]
      by_cases h2 : i % 2 = 0
      · rw [if_pos h2, if_neg (by omega)] <;> rfl
      · rw [if_neg h2, if_pos (by omega)] <;> rfl
  by_cases hvM : v ≤ M
  · exact path v hvM
  · have hj : v - M - 1 < 4 := by omega
    have hp := dt_pE_leaf M hj
    rw [show M + 1 + (v - M - 1) = v by omega] at hp
    have h2 : T.virt (if v - M - 1 < 2 then 0 else M) = false := T.real_path (by split <;> omega)
    have := (T.edge_roles D hfs hff (e := v - M - 1) (by omega) (by rw [hp]; exact hr)
      (by rw [hp]; exact h2)).2.2.1
    rw [hp] at this
    simp only at this
    have hend := path (if v - M - 1 < 2 then 0 else M) (by split <;> omega)
    rw [hend] at this
    have hM := T.hM
    by_cases h' : v ≤ M + 2
    · rw [dtT_l0 (by omega) h']
      rw [if_pos (by omega), dtT_path (by omega), if_pos (by omega)] at this
      revert this; cases roleSO (T.ρ v) <;> simp
    · rw [dtT_lM (by omega), if_pos hM]
      rw [if_neg (by omega), dtT_path (Nat.le_refl _), if_pos hM] at this
      revert this; cases roleSO (T.ρ v) <;> simp

/-- **The chain data.** -/
def toDt : ClDt s false M where
  nd v := C.vx (T.p v)
  virt := T.virt
  sk e := C.ks (T.pe e)
  fw e := decide ((s.edges.getD (C.ks (T.pe e)) dE).a = C.vx (T.p (pE (dtilde M) e).1))
  ρ := T.ρ
  vleaf v hv h := by
    have hM := T.hM
    rcases T.vv v hv h with rfl | rfl
    · refine ⟨by omega, ?_, ?_⟩
      · unfold dtD; rw [if_pos ⟨rfl, hM⟩, if_neg (by omega)]
      · rw [dtT_l0 (by omega) (Nat.le_refl _)]; rfl
    · refine ⟨by omega, ?_, ?_⟩
      · unfold dtD; rw [if_pos ⟨rfl, hM⟩, if_neg (by omega)]
      · rw [dtT_lM (by omega), if_pos hM]; rfl
  node v hv h := ⟨C.vx_lt (T.hp v hv), T.so4 v hv h⟩
  ndinj v hv v' hv' h h' heq := T.inj v hv v' hv' h h' (C.vx_inj (T.hp v hv) (T.hp v' hv') heq)
  sd v hv h := by
    obtain ⟨e, he, h1, h2, hinc⟩ := T.inc_real hv h
    obtain ⟨s1, s2, -, d1, d2⟩ := T.edge_roles D hfs hff he h1 h2
    have hd : dtD false M v ≤ 2 := by
      unfold dtD; rw [if_pos ⟨rfl, T.hM⟩]; split <;> omega
    refine ⟨?_, T.types D hfs hff hv h, ?_⟩
    · rcases hinc with rfl | rfl
      · exact s1
      · exact s2
    · rcases hinc with rfl | rfl
      · omega
      · omega
  edge e he h1 h2 := by
    obtain ⟨hpe, hE, ra, rb⟩ := T.he e he h1 h2
    exact ⟨C.ks_lt _ hpe, C.sE_half hpe, C.arm_edgeOK hpe hE ra rb⟩
  leaf j hj h := by
    rcases T.vv _ (by omega) h with h' | h'
    · have : j = 1 := by omega
      subst this
      rw [h'] at h
      simp only [show (1 < 2) = True from by simp, if_true]
      exact T.lf0 h
    · have : j = 3 := by omega
      subst this
      rw [h'] at h
      simp only [show ¬ (3 < 2) by omega, if_false]
      exact T.lfM h
  vone j hj j' hj' h h' he := by
    rcases T.vv _ (by omega) h with a | a <;> rcases T.vv _ (by omega) h' with b | b
    · omega
    · have hj1 : j = 1 := by omega
      have hj3 : j' = 3 := by omega
      subst hj1 hj3
      simp only [show (1 < 2) = True from by simp, show ¬ (3 < 2) by omega, if_true,
        if_false] at he
      have := T.v1 he.symm (by rw [← a]; exact h)
      rw [← b] at this; rw [this] at h'; exact absurd h' (by simp)
    · have hj1 : j' = 1 := by omega
      have hj3 : j = 3 := by omega
      subst hj1 hj3
      simp only [show (1 < 2) = True from by simp, show ¬ (3 < 2) by omega, if_true,
        if_false] at he
      have := T.v1 he (by rw [← b]; exact h')
      rw [← a] at this; rw [this] at h; exact absurd h (by simp)
    · omega

include T in
/-- **Local uniformity** of the placement when no path vertex is an `SO(8)`: an `SO(8)` can only
be a leaf, with a single pattern edge. -/
theorem uni_noD4 (hno : ∀ v ≤ M, C.K (T.p v) ≠ .fac (.D 4)) :
    (T.toDt D hfs hff).toPl.Uni D := by
  intro e he e' he' _ _ _ _ v hv hv' h4
  rw [dt_len] at he he'
  have hvlt : v < M + 5 := by
    rcases fir_dt_ends M he with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hv <;> simp only at hv <;>
      rcases hv with rfl | rfl <;> (try split) <;> omega
  have hK : C.K (T.p v) = .fac (.D 4) := by
    have hlt : C.vx (T.p v) < s.nodes.length := C.vx_lt (T.hp v hvlt)
    have hk := D.kind (C.vx (T.p v)) hlt (D.φ (C.vx (T.p v))) (self_mem_nodeFacs _)
    have h4' : fs.getD (D.φ (C.vx (T.p v))) .G2 = .D 4 := h4
    rw [h4'] at hk
    show kindAt s (C.vx (T.p v)) = .fac (.D 4)
    cases hkv : kindAt s (C.vx (T.p v)) with
    | so4 => rw [hkv] at hk; exact absurd hk (by simp [KindOK])
    | fac g =>
      rw [hkv] at hk
      obtain ⟨_, h1 | ⟨_, h2⟩⟩ := hk
      · rw [h1]
      · cases h2
  have hvM : M < v := by
    by_cases h : v ≤ M
    · exact absurd hK (hno v h)
    · omega
  have key : ∀ x < M + 4, ((pE (dtilde M) x).1 = v ∨ (pE (dtilde M) x).2 = v) → x = v - M - 1 := by
    intro x hx hxv
    rcases fir_dt_ends M hx with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h] at hxv <;> simp only at hxv
    · rcases hxv with rfl | h'
      · omega
      · exfalso; split at h' <;> omega
    · exfalso; rcases hxv with h' | h' <;> omega
  rw [key e he hv, key e' he' hv']

include T in
/-- **A placed `D̃` without `SO(8)` path vertex gives a Higgs witness** (no uniformity). -/
theorem witness' (hD : D.ResEq) (hno : ∀ v ≤ M, C.K (T.p v) ≠ .fac (.D 4)) :
    HasHiggsWitness fs c :=
  (T.toDt D hfs hff).toPl.witness D hfs hff hD (T.uni_noD4 D hfs hff hno)
    (Classical.choice (fir_dtW false M))

end ArmDt

end N2.HU
