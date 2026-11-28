import N2Classification.Higgsless.Mixed.DtAll

/-!
# `mxu_dtilde_witness`: every `D̃_{M+4}` member (`mxu_`)

See `Mixed/DtAll.lean`.  No `D4Uniform`, no `ade_NoMixB3`: the `SO(8)` and `SO(7)` vertices are
split edge by edge (`TreeCtx.mxu_split`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

set_option maxHeartbeats 4000000

/-- **`D̃_{M+4}`, `M ≥ 1`: a Higgs witness for every flavor-free realisation**, whatever the
`SO(8)` and `SO(7)` nodes do on their edges. -/
theorem mxu_dtilde_witness {s : Skeleton} {M : Nat} {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde M)) (hM : 1 ≤ M)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨vs, hiso⟩ := hS
  obtain ⟨C, -⟩ := treeCtx_of hiso hf (tree_simple (Or.inr (Or.inl ⟨M, rfl⟩))).1
    (tree_simple (Or.inr (Or.inl ⟨M, rfl⟩))).2 (by
      intro e he
      rw [dt_m]
      simp only [dtilde, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl | rfl) | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · unfold chainEdges at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp at hi; exact ⟨by omega, by omega⟩)
  have hso4 : ∀ a < (dtilde M).m, kindAt s (C.vx a) ≠ .so4 :=
    fun a ha => dt_no_so4 C D hfs hff hb hM ha
  -- per-edge roles
  let rl : Nat → Nat → Role := fun e a => (roleOf (C.K a) (C.Rp e a)).getD .g2F
  have hrl : ∀ e < (dtilde M).edges.length, ∀ a b, C.Ends e a b →
      roleOf (C.K a) (C.Rp e a) = some (rl e a) := by
    intro e he a b h
    obtain ⟨ρ, r, -⟩ := dt_role C D hfs hff hb hM he h
    show _ = some ((roleOf (C.K a) (C.Rp e a)).getD .g2F); rw [r]; rfl
  have hrho : ∀ a < M + 5, roleOf (C.K a) (C.Rp (dtFe M a) a) = some (dtRho C a) := by
    intro a ha
    obtain ⟨hfe, b, hb'⟩ := dt_fe C hM ha
    obtain ⟨ρ, r, -⟩ := dt_role C D hfs hff hb hM hfe hb'
    unfold dtRho; rw [r]; rfl
  -- the type of a vertex does not depend on the edge
  have htyE : ∀ e < (dtilde M).edges.length, ∀ a b, C.Ends e a b →
      roleSO (rl e a) = roleSO (dtRho C a) := by
    intro e he a b h
    have hl := TreeCtx.Ends.lt C he h
    rw [dt_m] at hl
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM hl.1
    by_cases hB : C.K a = .fac (.B 3)
    · have r1 := hrl e he a b h
      have r2 := hrho a hl.1
      rw [hB] at r1 r2
      rcases mxu_roleB3 r1 with h1 | h1 <;> rcases mxu_roleB3 r2 with h2 | h2 <;>
        rw [h1, h2] <;> rfl
    · have := mxu_single C D hfs hff hb hM he h hfe hb' hB
      rw [hrl e he a b h, hrho a hl.1] at this
      rw [Option.some.inj this]
  have halt : ∀ e < (dtilde M).edges.length, ∀ a b, C.Ends e a b →
      roleSO (dtRho C a) = !roleSO (dtRho C b) := by
    intro e he a b h
    have hl := TreeCtx.Ends.lt C he h
    rw [dt_m] at hl
    obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
    obtain ⟨ρ, σ, r1, r2, -, -, so, -⟩ := F3 (hso4 a (by rw [dt_m]; exact hl.1))
      (hso4 b (by rw [dt_m]; exact hl.2))
    have hb' : C.Ends e b a := by
      rcases h with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inr ⟨y, x⟩
      · exact Or.inl ⟨y, x⟩
    rw [← htyE e he a b h, ← htyE e he b a hb', hrl e he a b h |>.symm.trans r1 |> Option.some.inj,
      hrl e he b a hb' |>.symm.trans r2 |> Option.some.inj, so]
    cases roleSO ρ <;> rfl
  generalize hb0 : roleSO (dtRho C 0) = b0
  have hpath : ∀ i ≤ M, roleSO (dtRho C i) = dtT b0 M i := by
    intro i hi
    induction i with
    | zero => rw [dtT_path (by omega)]; simp [hb0]
    | succ i ih =>
      have a := halt (4 + i) (dt_lt (M := M) (e := 4 + i) (by omega)) i (i + 1)
        (dt_E_fwd C (by omega))
      rw [ih (by omega), dtT_path (by omega)] at a
      rw [dtT_path hi]
      revert a
      generalize roleSO (dtRho C (i + 1)) = x
      by_cases hp : i % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
        cases b0 <;> cases x <;> decide
      · rw [if_neg hp, if_pos (by omega)]
        cases b0 <;> cases x <;> decide
  have hleaf : ∀ j < 4, roleSO (dtRho C (M + 1 + j)) = dtT b0 M (M + 1 + j) := by
    intro j hj
    have a := halt j (dt_lt (M := M) (e := j) (by omega)) _ _ (dt_E_leaf C hj)
    unfold dtEnd at a
    by_cases hj2 : j < 2
    · rw [if_pos hj2] at a
      rw [a, hpath 0 (by omega), dtT_path (by omega), dtT_l0 (by omega) (by omega)]
      simp
    · rw [if_neg hj2] at a
      rw [a, hpath M (Nat.le_refl M), dtT_path (Nat.le_refl M), dtT_lM (by omega)]
      by_cases hM2 : M % 2 = 0
      · rw [if_pos hM2, if_pos hM2]
      · rw [if_neg hM2, if_neg hM2]; simp
  have htype : ∀ a < M + 5, roleSO (dtRho C a) = dtT b0 M a := by
    intro a ha
    by_cases hp : a ≤ M
    · exact hpath a hp
    · have := hleaf (a - M - 1) (by omega)
      rwa [show M + 1 + (a - M - 1) = a by omega] at this
  -- the selection and the reference ranks
  let sel : Nat → Bool := fun a => decide (C.K a = .fac (.D 4) ∨ C.K a = .fac (.B 3))
  let dref : Nat → Nat := fun a => if a < M + 5 then
    (if sel a then (if C.K a = .fac (.D 4) then 8 else 7) else roleDim (dtRho C a)) else mxdD M a
  have hsdR : ∀ a < M + 5, (ade_SD (dtRho C a)).isSome ∧ 2 ≤ roleDim (dtRho C a) ∧
      (roleSO (dtRho C a) = true → 5 ≤ roleDim (dtRho C a)) ∧
      (roleSO (dtRho C a) = false → a ≤ M → 4 ≤ roleDim (dtRho C a)) := by
    intro a ha
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
    obtain ⟨ρ, r, rest⟩ := dt_role C D hfs hff hb hM hfe hb'
    have : dtRho C a = ρ := by unfold dtRho; rw [r]; rfl
    rw [this]; exact rest
  have hselT : ∀ a < M + 5, sel a = true → dtT b0 M a = true := by
    intro a ha hs
    rw [← htype a ha]
    have r := hrho a ha
    rcases (by simpa [sel] using hs : C.K a = .fac (.D 4) ∨ C.K a = .fac (.B 3)) with hk | hk
    · rw [hk] at r; rw [mxu_roleD4 r]; rfl
    · rw [hk] at r; rcases mxu_roleB3 r with h | h <;> rw [h] <;> rfl
  have hdd : ∀ a, mxdD M a ≤ dref a := by
    intro a
    show _ ≤ if a < M + 5 then _ else _
    by_cases ha : a < M + 5
    · rw [if_pos ha]
      split
      · unfold mxdD; split <;> split <;> omega
      · obtain ⟨-, d2, d5, d4⟩ := hsdR a ha
        unfold mxdD
        split
        · rename_i hp
          cases hso : roleSO (dtRho C a)
          · exact d4 hso hp
          · have := d5 hso; omega
        · exact d2
    · rw [if_neg ha]; exact Nat.le_refl _
  have hwf : (patQ (dtilde M) (dtT b0 M) dref).WF := patQ_wf _ _ _ (fun e he => by
      have h := halt e he _ _ (Or.inl ⟨rfl, rfl⟩)
      rw [← htype _ (by have := C.rng e he; rw [dt_m] at this; exact this.1),
        ← htype _ (by have := C.rng e he; rw [dt_m] at this; exact this.2), h]
      cases roleSO (dtRho C (pE (dtilde M) e).2) <;> simp)
    (fun v hv => by
      show (if v < M + 5 then _ else _) % 2 = 0
      by_cases hvm : v < M + 5
      · rw [if_pos hvm]
        split
        · rename_i hs; rw [hselT v hvm hs] at hv; cases hv
        · obtain ⟨s1, -⟩ := hsdR v hvm
          exact AdeSub.roleDim_even s1 (by rw [htype v hvm]; exact hv)
      · rw [if_neg hvm]; unfold mxdD; split <;> rfl)
  have hsmall : (patQ (dtilde M) (dtT b0 M) (mxdD M)).WF := patQ_wf _ _ _ (fun e he => by
      have h := halt e he _ _ (Or.inl ⟨rfl, rfl⟩)
      rw [← htype _ (by have := C.rng e he; rw [dt_m] at this; exact this.1),
        ← htype _ (by have := C.rng e he; rw [dt_m] at this; exact this.2), h]
      cases roleSO (dtRho C (pE (dtilde M) e).2) <;> simp)
    (fun v _ => by unfold mxdD; split <;> rfl)
  have hdrefin : ∀ a < M + 5, dref a =
      if sel a then (if C.K a = .fac (.D 4) then 8 else 7) else roleDim (dtRho C a) :=
    fun a ha => if_pos ha
  obtain ⟨X⟩ := mxd_dtW b0 M hM
  let E := mxu_idEmb (dtilde M) (dtT b0 M) hdd
  let Y := MxdW.ofEmb hsmall hwf E X
  obtain ⟨e₀, hs0, hss0⟩ := Y.walk
  have hrows : ∀ e < (dtilde M).edges.length, ∀ i, 4 ≤ i → ∀ j, Y.W.Q e i j = 0 := by
    intro e he i hi j
    have hx : Y.W.Q e = pad (mxdD M ((patQ (dtilde M) (dtT b0 M) (mxdD M)).eso e))
        (mxdD M ((patQ (dtilde M) (dtT b0 M) (mxdD M)).esp e)) (X.W.Q e) :=
      E.ext_at X.W.Q (by rw [patQ_ne]; exact he)
    rw [hx]
    have : mxdD M ((patQ (dtilde M) (dtT b0 M) (mxdD M)).eso e) ≤ 4 := by
      unfold mxdD; split <;> omega
    unfold pad
    rw [if_neg (by omega)]
  have hrows2 : ∀ e < (dtilde M).edges.length, ∀ i, 4 ≤ i → ∀ j, msmul 2 (Y.W.Q e) i j = 0 := by
    intro e he i hi j; show 2 * Y.W.Q e i j = 0; rw [hrows e he i hi j]; grind
  -- the edge facts at the `SO` end
  have hso_end : ∀ e < (dtilde M).edges.length,
      dtT b0 M ((patQ (dtilde M) (dtT b0 M) dref).eso e) = true := fun e he =>
    (hwf.edge_types e (by rw [patQ_ne]; exact he)).1
  let cd : Nat → Nat := fun e => roleDim (rl e ((patQ (dtilde M) (dtT b0 M) dref).eso e))
  have hcd : ∀ e < (dtilde M).edges.length, ∃ ρ,
      roleOf (C.K ((patQ (dtilde M) (dtT b0 M) dref).eso e))
        (C.Rp e ((patQ (dtilde M) (dtT b0 M) dref).eso e)) = some ρ ∧
      cov_roleSD ρ = some (true, cd e) := by
    intro e he
    have hE := C.mxu_ends (dtT b0 M) dref he
    have hl := TreeCtx.Ends.lt C he hE
    rw [dt_m] at hl
    refine ⟨_, hrl e he _ _ hE, mxu_cov_SD ?_ ?_⟩
    · obtain ⟨ρ, r, s1, -⟩ := dt_role C D hfs hff hb hM he hE
      have : rl e ((patQ (dtilde M) (dtT b0 M) dref).eso e) = ρ := by
        show (roleOf _ _).getD _ = _; rw [r]; rfl
      rw [this]; exact s1
    · rw [htyE e he _ _ hE, htype _ hl.1]; exact hso_end e he
  -- `SO(8)`: soV 8 (8), `SO(7)`: soV 7 (7) or so7S (8)
  have hsel' : ∀ a < M + 5, sel a = true → C.K a = .fac (.D 4) ∨ C.K a = .fac (.B 3) := by
    intro a _ hs; simpa [sel] using hs
  let T : Nat → List Nat → Mat GI := fun e w =>
    mmul 8 (mxdG (soC (dref ((patQ (dtilde M) (dtT b0 M) dref).esp e)) (Y.W.Q e))
      (if cd e = 7 then 0 else if w = [0, 0, 1] then 1 else mx_lab w)) (Y.W.Q e)
  refine C.mxu_split D (dtT b0 M) dref sel cd (dtRho C) (dtFe M) hfs hff hso4 hwf ?_ ?_ ?_ ?_ hcd
    ?_ (fun e => msmul 2 (Y.W.Q e)) (mxd_fflat_smul 2 Y.W.flat) T ?_ ?_ (e₀ := e₀) ?_ ?_
  · -- selected vertices
    intro a ha hs
    rw [dt_m] at ha
    refine ⟨hselT a ha hs, ?_⟩
    rw [hdrefin a ha, if_pos hs]
    rcases hsel' a ha hs with hk | hk
    · exact Or.inl ⟨hk, by rw [if_pos hk]⟩
    · exact Or.inr ⟨hk, by rw [if_neg (by rw [hk]; decide)]⟩
  · -- one role at the other vertices
    intro e he a b h hs
    have hl := TreeCtx.Ends.lt C he h
    rw [dt_m] at hl
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM hl.1
    have hB : C.K a ≠ .fac (.B 3) := fun hk => by simp [sel, hk] at hs
    rw [mxu_single C D hfs hff hb hM he h hfe hb' hB]; exact hrho a hl.1
  · intro a ha hs h8
    rw [dt_m] at ha
    have r := hrho a ha
    rw [h8] at r
    have := mxu_soV8_kind r
    simp [sel, this] at hs
  · intro a ha hs
    rw [dt_m] at ha
    obtain ⟨s1, -⟩ := hsdR a ha
    exact ⟨s1, htype a ha, by rw [hdrefin a ha, if_neg (by simp [hs])]⟩
  · intro a ha
    rw [dt_m] at ha
    exact dt_fe C hM ha
  · -- transports
    intro e he hs A hA
    have hE := C.mxu_ends (dtT b0 M) dref he
    have hl := TreeCtx.Ends.lt C he hE
    rw [dt_m] at hl
    generalize hv : (patQ (dtilde M) (dtT b0 M) dref).eso e = v at hE hl hs hA ⊢
    have hm := Y.mom e (by rw [patQ_ne]; exact he)
    have hdv : dref v = 8 ∨ dref v = 7 := by
      rw [hdrefin v hl.1, if_pos hs]; split <;> simp
    have hMC : MomCls (soC (dref ((patQ (dtilde M) (dtT b0 M) dref).esp e)) (Y.W.Q e)) := by
      refine MomCls_congr (fun i hi j hj => ?_) hm
      show pad ((patQ (dtilde M) (dtT b0 M) dref).dim ((patQ (dtilde M) (dtT b0 M) dref).eso e))
        _ _ i j = _
      unfold pad
      split
      · rfl
      · rename_i hij
        rw [mxu_soC_rows (hrows e he) _ (by
          show 4 ≤ i ∨ 4 ≤ j
          have : 7 ≤ (patQ (dtilde M) (dtT b0 M) dref).dim ((patQ (dtilde M) (dtT b0 M) dref).eso e) := by
            show 7 ≤ dref _; rw [hv]; omega
          omega)]
    have r := hrl e he _ _ hE
    have mem := C.mxu_mem D hso4 he hE r
    have hφ := D.φ_lt (C.vx_lt (by rw [dt_m]; exact hl.1))
    rcases hsel' v hl.1 hs with hk | hk
    · have hf : fs.getD (D.φ (C.vx v)) .G2 = .D 4 := mxu_fac D (C.vx_lt (by rw [dt_m]; exact hl.1)) hk (by decide)
      rw [hk] at r
      have h8 := mxu_roleD4 r
      have hcd8 : cd e = 8 := by show roleDim (rl e _) = 8; rw [hv, h8]; rfl
      rw [hf, h8] at mem
      have hw := (mx_soV8 mem).2
      have hw3 : wAt (D.hyp (C.ks e)) (D.φ (C.vx v)) ≠ [0, 0, 1] := by
        rcases hw with h | h | h <;> rw [h] <;> decide
      rw [hf] at hA
      have hA' : A < 64 := hA
      show tr (cd e) _ = _
      rw [hcd8]
      unfold TreeCtx.mxuRd TreeCtx.mxuR
      rw [if_pos hf, if_pos hf, tr_congr (mmul_congr (mx_gen hφ hf mem A) (MEq.refl _ _ _))]
      show tr 8 (mmul 8 _ (soC _ (mmul 8 (mxdG _ (if cd e = 7 then 0 else
        if wAt (D.hyp (C.ks e)) (D.φ (C.vx v)) = [0, 0, 1] then 1 else _)) _))) = _
      rw [hcd8, if_neg (by decide), if_neg hw3]
      exact mxd_htr hMC _ hA'
    · have hf : fs.getD (D.φ (C.vx v)) .G2 = .B 3 := mxu_fac D (C.vx_lt (by rw [dt_m]; exact hl.1)) hk (by decide)
      rw [hk] at r
      rw [hf] at hA mem
      have hA' : A < 49 := hA
      unfold TreeCtx.mxuRd TreeCtx.mxuR
      rw [if_neg (by rw [hf]; decide), if_neg (by rw [hf]; decide)]
      rcases mxu_roleB3 r with h7 | h7
      · have hrl7 : rl e v = .soV 7 := h7
        rw [hrl7] at mem
        have hw := mxu_soV7_w mem
        have hcd7 : cd e = 7 := by show roleDim (rl e _) = 7; rw [hv, hrl7]; rfl
        show tr (cd e) (mmul (cd e) ((nodeM fs (D.φ (C.vx v)) (wAt (D.hyp (C.ks e)) (D.φ (C.vx v)))).gen A)
          (soC _ (mmul 8 (mxdG _ (if cd e = 7 then 0 else _)) _))) = _
        rw [hcd7, if_pos rfl, hw]
        have hn : nodeM fs (D.φ (C.vx v)) [1, 0, 0] = vecM 7 := by
          unfold nodeM; rw [if_pos hφ, hf]; rfl
        rw [hn]
        have hG : mxdG (soC (dref ((patQ (dtilde M) (dtT b0 M) dref).esp e)) (Y.W.Q e)) 0 = mxdTwo := by
          unfold mxdG; rw [if_pos rfl]
        rw [hG]
        exact tr_congr (mmul_congr (MEq.refl _ _ _) (fun i hi j hj =>
          mxd_two_MEq _ _ i (by omega) j (by omega)))
      · have hrlS : rl e v = .so7S := h7
        rw [hrlS] at mem
        have hw := (TrkPat.so7S_mem mem).2
        have hcd8 : cd e = 8 := by show roleDim (rl e _) = 8; rw [hv, hrlS]; rfl
        show tr (cd e) (mmul (cd e) ((nodeM fs (D.φ (C.vx v)) (wAt (D.hyp (C.ks e)) (D.φ (C.vx v)))).gen A)
          (soC _ (mmul 8 (mxdG _ (if cd e = 7 then 0 else if wAt (D.hyp (C.ks e)) (D.φ (C.vx v)) = [0, 0, 1]
            then 1 else _)) _))) = _
        rw [hcd8, if_neg (by decide), hw, if_pos rfl]
        have hn : nodeM fs (D.φ (C.vx v)) [0, 0, 1] = spin7M := by
          unfold nodeM; rw [if_pos hφ, hf]; rfl
        rw [hn, mxd_soC_G, soC_smul, show (2 : GI) * 2 = 4 by decide]
        exact mxd_G_tr7 hMC A hA'
  · -- the `USp` sides
    intro e he hs w a ha b hb
    have hE := C.mxu_ends (dtT b0 M) dref he
    have hl := TreeCtx.Ends.lt C he hE
    rw [dt_m] at hl
    have hdv : 4 ≤ dref ((patQ (dtilde M) (dtT b0 M) dref).eso e) := by
      rw [hdrefin _ hl.1, if_pos hs]; split <;> omega
    rw [mxd_spC_rows (hrows2 e he) hdv, ← mxd_spC_rows (hrows2 e he) (d := 8) (by omega)]
    have hcd78 : cd e = 7 ∨ cd e = 8 := by
      obtain ⟨ρ, r, hsd⟩ := hcd e he
      have hk := hsel' _ hl.1 hs
      rcases hk with hk | hk
      · rw [hk] at r; rw [mxu_roleD4 r] at hsd; simp [cov_roleSD] at hsd; omega
      · rw [hk] at r
        rcases mxu_roleB3 r with h | h <;> rw [h] at hsd <;> simp [cov_roleSD] at hsd <;> omega
    rcases hcd78 with h7 | h8
    · have hT : T e w = mmul 8 mxdTwo (Y.W.Q e) := by
        show mmul 8 (mxdG _ (if cd e = 7 then 0 else _)) _ = _
        rw [if_pos h7]; unfold mxdG; rw [if_pos rfl]
      rw [h7, hT, mxd_spC_rows (mxd_two_rows (hrows e he)) (d := 7) (by omega),
        ← mxd_spC_rows (mxd_two_rows (hrows e he)) (d := 8) (by omega)]
      exact mxd_hsp mxd_isoTwo (hrows e he) a b
    · rw [h8]
      exact mxd_hsp (mxdG_iso _ _) (hrows e he) a b
  · have := Y.W.inΓ.1; rw [hs0] at this; rw [patQ_ne] at this; exact this
  · rw [wtrace_smul]
    have := Y.W.ne
    rw [hs0, hss0] at this
    exact mxd_gi16 this

end N2.HU
