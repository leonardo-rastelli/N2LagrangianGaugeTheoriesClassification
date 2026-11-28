import N2Classification.Higgsless.Cover.EtMix

/-!
# The mixed `Ẽ` placement (`mxe_`)

`mxe_et_witness`: the analogue of `et_witness` (`Cover/ADEEtilde.lean`) **without** `D4Uniform`.
For each type `b` of the centre, the data `MxeEt P par al b` provide a witness `W` of
`patQ P (etT par b) (etD P)` and, for the pattern edges whose `SO` end may be an `SO(8)` (`al`, the
vertices allowed by `mxe_excl6/7/8`), either a vanishing `SO`-moment (`hzero`) or exact triality
transports of `4 W` (`T`, `htr`, `hsp`).  The invariant walk of `W` passes through no allowed
`SO` node except by bouncing (`hmeet`), and either uses no transported edge or is a bounce walk
from a `USp` node (`hwalk`).  `AdeSub.mxe_witness` then gives a Higgs witness of every
realisation.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

theorem mxe_four_mul_ne {z : GI} (h : z ≠ 0) : (4 : GI) * z ≠ 0 := by
  intro h0; apply h
  have h1 := congrArg GI.re h0
  have h2 := congrArg GI.im h0
  have e1 : ((4 : GI) * z).re = 4 * z.re := by show (4 : Int) * z.re - 0 * z.im = _; omega
  have e2 : ((4 : GI) * z).im = 4 * z.im := by show (4 : Int) * z.im + 0 * z.re = _; omega
  have z0 : (0 : GI).re = 0 ∧ (0 : GI).im = 0 := ⟨rfl, rfl⟩
  ext <;> omega

theorem mxe_pow4_ne : ∀ (n : Nat) {z : GI}, z ≠ 0 → (4 : GI) ^ n * z ≠ 0
  | 0, z, h => by
    have : (4 : GI) ^ 0 * z = z := by grind
    rw [this]; exact h
  | n + 1, z, h => by
    have : (4 : GI) ^ (n + 1) * z = (4 : GI) ^ n * (4 * z) := by grind
    rw [this]; exact mxe_pow4_ne n (mxe_four_mul_ne h)

theorem mxe_fflat_smul (q : OSQ) (c : GI) {Q : Config GI} (h : FFlat q Q) :
    FFlat q (fun e => msmul c (Q e)) := by
  intro v a ha b hb
  have : mom q (fun e => msmul c (Q e)) v a b = (c * c) * mom q Q v a b := by
    unfold mom; rw [← HW.fsum_mul_left]; refine HW.fsum_congr _ fun e _ => ?_
    rw [emom_eq, emom_eq, soC_smul, spC_smul]; unfold msmul; split <;> split <;> grind
  rw [this, h v a ha b hb]; grind

/-- The pattern quiver of type `b`. -/
abbrev etQ (P : Pattern) (par : List Nat) (b : Bool) : OSQ := patQ P (etT par b) (etD P)

/-- **Mixed data for one centre type.** -/
structure MxeEt (P : Pattern) (par : List Nat) (al : List Nat) (b : Bool) where
  W : Witness GI (etQ P par b)
  T : Nat → Config GI
  need : List Nat
  hlt : ∀ e ∈ need, e < P.edges.length
  hzero : ∀ e < P.edges.length, (etQ P par b).eso e ∈ al → e ∉ need → ∀ i < 8, ∀ j < 8,
    pad (etD P ((etQ P par b).eso e)) (etD P ((etQ P par b).eso e))
      (soC (etD P ((etQ P par b).esp e)) (W.Q e)) i j = 0
  htr : ∀ e ∈ need, ∀ l, (l = 1 ∨ l = 2) → ∀ A < 64,
    tr 8 (mmul 8 (ml_so8Gen l A) (soC (etD P ((etQ P par b).esp e)) (T l e))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (msmul 16 (pad (etD P ((etQ P par b).eso e))
        (etD P ((etQ P par b).eso e)) (soC (etD P ((etQ P par b).esp e)) (W.Q e)))))
  hsp : ∀ e ∈ need, ∀ l, (l = 1 ∨ l = 2) → ∀ a < etD P ((etQ P par b).esp e),
    ∀ a' < etD P ((etQ P par b).esp e),
    spC 8 (T l e) a a' = msmul 16 (spC (etD P ((etQ P par b).eso e)) (W.Q e)) a a'
  hchain : Chain (etQ P par b) W.s (W.ss ++ [W.s])
  hmeet : mxeMeet (etQ P par b) (fun v => decide (v ∈ al)) W.s (W.ss ++ [W.s])
  hwalk : (∀ t ∈ W.s :: W.ss, (etQ P par b).eso t.e ∈ al → t.e ∉ need) ∨
    (∃ e1 es, W.s = ⟨e1, false⟩ ∧ W.ss = ⟨e1, true⟩ :: mxeBw es ∧
      ∀ x ∈ e1 :: es, (etQ P par b).esp x = (etQ P par b).esp e1)


section
open TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- **The mixed `Ẽ` placement.** -/
theorem mxe_et_witness {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (par : List Nat)
    (hord : PatOrd P) (hpar0 : par.getD 0 0 = 0) (hpar : ∀ e < P.edges.length,
      etT par true (pE P e).1 ≠ etT par true (pE P e).2)
    (hinc : ∀ a < P.m, ∃ e < P.edges.length, (pE P e).1 = a ∨ (pE P e).2 = a)
    (al : List Nat) (hal : ∀ a < P.m, C.K a = .fac (.D 4) → a ∈ al)
    (M : ∀ b, MxeEt P par al b)
    (hreg : ade_EtReg s P C.vs) : HasHiggsWitness fs c := by
  obtain ⟨hso4, hsing, hdim⟩ := hreg
  have hso4' : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4 := hso4
  have hex : ∀ e < P.edges.length, ∀ a b, C.Ends e a b →
      ∃ ρ, roleOf (C.K a) (C.Rp e a) = some ρ ∧ (ade_SD ρ).isSome := by
    intro e he a b h
    have hl := Ends.lt C he h
    obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
    obtain ⟨ρ, -, r1, -, s1, -⟩ := F3 (hso4 a hl.1) (hso4 b hl.2)
    exact ⟨ρ, r1, s1⟩
  let ρ : Nat → Role := fun a => (roleOf (C.K a) (C.Rp (fe (P := P) a) a)).getD .g2F
  have hfe : ∀ a < P.m, fe (P := P) a < P.edges.length ∧
      ((pE P (fe (P := P) a)).1 = a ∨ (pE P (fe (P := P) a)).2 = a) := by
    intro a ha
    have h : ∃ e, e < P.edges.length ∧ ((pE P e).1 = a ∨ (pE P e).2 = a) := by
      obtain ⟨e, he, h⟩ := hinc a ha; exact ⟨e, he, h⟩
    unfold fe; rw [dif_pos h]; exact Classical.choose_spec h
  have hEnds : ∀ e < P.edges.length, ∀ a, ((pE P e).1 = a ∨ (pE P e).2 = a) →
      ∃ b, C.Ends e a b := by
    intro e he a h
    rcases h with h | h
    · exact ⟨_, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h.symm, rfl⟩⟩
  have hρ : ∀ e < P.edges.length, ∀ a b, C.Ends e a b →
      roleOf (C.K a) (C.Rp e a) = some (ρ a) ∧ (ade_SD (ρ a)).isSome := by
    intro e he a b h
    have hl := Ends.lt C he h
    obtain ⟨f1, f2⟩ := hfe a hl.1
    obtain ⟨b', hb'⟩ := hEnds _ f1 a f2
    have hs : roleOf (C.K a) (C.Rp e a) = roleOf (C.K a) (C.Rp (fe (P := P) a) a) :=
      hsing _ _ _ (C.ks_lt e he) (C.ks_lt _ f1) (Ends.inc C he h) (Ends.inc C f1 hb')
    obtain ⟨σ, r, sσ⟩ := hex _ f1 a b' hb'
    have : ρ a = σ := by show (roleOf (C.K a) (C.Rp (fe (P := P) a) a)).getD .g2F = σ; rw [r]; rfl
    rw [hs, r, this]; exact ⟨rfl, sσ⟩
  have hR : C.Roles ρ := fun e he =>
    ⟨(hρ e he _ _ (Or.inl ⟨rfl, rfl⟩)).1, (hρ e he _ _ (Or.inr ⟨rfl, rfl⟩)).1⟩
  have halt := fun e (he : e < P.edges.length) => C.alt D hfs hff hR hso4' he
  generalize hb0 : roleSO (ρ 0) = b0
  have ht : ∀ a < P.m, roleSO (ρ a) = etT par b0 a := by
    refine patOrd_types hord _ _ (fun e he => by rw [halt e he]; cases roleSO (ρ (pE P e).2) <;> simp)
      (fun e he => ?_) ?_
    · have := hpar e he
      unfold etT at this ⊢
      revert this
      cases b0 <;> split <;> split <;> simp
    · rw [hb0]; unfold etT; rw [if_pos hpar0]
  have hsd : ∀ a < P.m, (ade_SD (ρ a)).isSome ∧ roleSO (ρ a) = etT par b0 a ∧
      etD P a ≤ roleDim (ρ a) := by
    intro a ha
    obtain ⟨f1, f2⟩ := hfe a ha
    obtain ⟨b', hb'⟩ := hEnds _ f1 a f2
    obtain ⟨r, sσ⟩ := hρ _ f1 a b' hb'
    exact ⟨sσ, ht a ha, hdim a ha _ (C.ks_lt _ f1) (Ends.inc C f1 hb') _ r⟩
  -- an `SO(8)` pattern node is at an allowed vertex
  have hselK : ∀ a < P.m, ρ a = .soV 8 → C.K a = .fac (.D 4) := by
    intro a ha h8
    obtain ⟨f1, f2⟩ := hfe a ha
    obtain ⟨b', hb'⟩ := hEnds _ f1 a f2
    have r := (hρ _ f1 a b' hb').1
    rw [h8] at r
    rcases ade_roleOf_inv r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨n, -, -, h⟩ | ⟨-, -, h⟩ | ⟨n, -, -, h⟩ |
      ⟨-, -, h⟩ | ⟨n, -, -, h⟩ | ⟨n, hk, -, h⟩ | ⟨-, -, h⟩ <;> simp at h
    · omega
    · obtain rfl : n = 4 := by omega
      exact hk
  let MB := M b0
  let Γ := etQ P par b0
  have hwf : Γ.WF := patQ_wf P (etT par b0) (etD P) (fun e he => by
    have h := C.alt D hfs hff hR hso4' he
    rw [← (hsd _ (C.rng e he).1).2.1, ← (hsd _ (C.rng e he).2).2.1, h]
    cases roleSO (ρ (pE P e).2) <;> simp) (etD_even P par b0)
  let A := C.sub (etT par b0) (etD P) ρ hR hso4' hsd hinc hwf
  have hnV : A.nV = P.m := rfl
  have hne' : Γ.ne = P.edges.length := patQ_ne _ _ _
  have hsel : ∀ v < A.nV, A.mxeSel v = true → v ∈ al := fun v hv h =>
    hal v hv (hselK v hv (by simp [AdeSub.mxeSel] at h; exact h))
  let W := MB.W
  let E := A.emb
  have hext : ∀ e < Γ.ne, E.ext W.Q e = pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.esp e)) (W.Q e) :=
    fun e he => E.ext_at W.Q he
  let Q0 : Config GI := fun e => msmul 4 (E.ext W.Q e)
  have hflat : FFlat A.big Q0 := mxe_fflat_smul _ _ (E.fflat hwf A.big_wf W.Q W.flat)
  let T : Nat → Nat → Mat GI := fun e l => if l = 0 ∨ e ∉ MB.need then Q0 e else
    pad 8 (Γ.dim (Γ.esp e)) (MB.T (if l = 1 then 1 else 2) e)
  have h16 : (4 : GI) * 4 = 16 := by decide
  have hk2 : ∀ e < Γ.ne, Γ.dim (Γ.esp e) % 2 = 0 := fun e he =>
    hwf.usp_even _ (hwf.edge_types e he).2
  have hkK : ∀ e < Γ.ne, Γ.dim (Γ.esp e) ≤ A.big.dim (Γ.esp e) := fun e _ => E.dim_le _
  have hQ0 : ∀ e < Γ.ne, soC (A.big.dim (Γ.esp e)) (Q0 e) =
      msmul 16 (pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e)) (soC (Γ.dim (Γ.esp e)) (W.Q e))) := by
    intro e he
    show soC _ (msmul 4 _) = _
    rw [soC_smul, hext e he]
    unfold soC; rw [Emb.so_part_pad (hk2 e he) (hkK e he), h16]
  have hTn : ∀ e < Γ.ne, ∀ l, (l = 0 ∨ e ∉ MB.need) → T e l = Q0 e := fun e _ l h => by
    show (if l = 0 ∨ e ∉ MB.need then Q0 e else _) = _; rw [if_pos h]
  have hTy : ∀ e < Γ.ne, ∀ l, l ≠ 0 → e ∈ MB.need →
      T e l = pad 8 (Γ.dim (Γ.esp e)) (MB.T (if l = 1 then 1 else 2) e) := fun e _ l h0 h => by
    show (if l = 0 ∨ e ∉ MB.need then Q0 e else _) = _
    rw [if_neg (by simp [h0, h])]
  have hGen : ∀ l, l ≠ 0 → ∀ A', ml_so8Gen l A' = ml_so8Gen (if l = 1 then 1 else 2) A' := by
    intro l h0 A'
    by_cases h1 : l = 1
    · subst h1; rfl
    · rw [if_neg h1]; exact ml_so8Gen_ge2 h0 h1 A'
  have htr : ∀ e < Γ.ne, A.mxeSel (Γ.eso e) = true → ∀ l A', A' < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A') (soC (A.big.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A') (soC (A.big.dim (Γ.esp e)) (Q0 e))) := by
    intro e he hs l A' hA
    have hes := (A.bnd e he).1
    have hal' : Γ.eso e ∈ al := hsel _ hes hs
    by_cases hl0 : l = 0
    · rw [hTn e he l (Or.inl hl0), hl0]
    by_cases hn : e ∈ MB.need
    · rw [hTy e he l hl0 hn]
      have hT' : ∀ X : Mat GI, soC (A.big.dim (Γ.esp e)) (pad 8 (Γ.dim (Γ.esp e)) X) =
          pad 8 8 (soC (Γ.dim (Γ.esp e)) X) := fun X => by
        unfold soC; exact Emb.so_part_pad (hk2 e he) (hkK e he) X
      rw [hT']
      have := MB.htr e hn (if l = 1 then 1 else 2) (by split <;> simp) A' hA
      have e1 : tr 8 (mmul 8 (ml_so8Gen l A') (pad 8 8 (soC (Γ.dim (Γ.esp e))
          (MB.T (if l = 1 then 1 else 2) e)))) = tr 8 (mmul 8 (ml_so8Gen (if l = 1 then 1 else 2) A')
          (soC (Γ.dim (Γ.esp e)) (MB.T (if l = 1 then 1 else 2) e))) := by
        rw [hGen l hl0]
        exact tr_congr (mmul_congr (MEq.refl _ _ _) (fun i hi j hj => by simp [pad, hi, hj]))
      rw [e1, hQ0 e he]; exact this
    · rw [hTn e he l (Or.inr hn), hQ0 e he]
      have hz : ∀ i < 8, ∀ j < 8, msmul 16 (pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e))
          (soC (Γ.dim (Γ.esp e)) (W.Q e))) i j = 0 := by
        intro i hi j hj
        have hz0 : pad (Γ.dim (Γ.eso e)) (Γ.dim (Γ.eso e)) (soC (Γ.dim (Γ.esp e)) (W.Q e)) i j = 0 :=
          MB.hzero e (hne' ▸ he) hal' hn i hi j hj
        unfold msmul; rw [hz0]; grind
      rw [mx_tr_zero _ _ _ hz, mx_tr_zero _ _ _ hz]
  have hsp : ∀ e < Γ.ne, A.mxeSel (Γ.eso e) = true → ∀ l, ∀ a < A.big.dim (Γ.esp e),
      ∀ b < A.big.dim (Γ.esp e), spC 8 (T e l) a b = spC 8 (Q0 e) a b := by
    intro e he hs l a ha b hb
    by_cases hl0 : l = 0
    · rw [hTn e he l (Or.inl hl0)]
    by_cases hn : e ∈ MB.need
    · have hes := (A.bnd e he).1
      have h8 := (A.mxe_sel_so (fun _ _ => rfl) hes hs).2
      have hr8 : Γ.dim (Γ.eso e) ≤ 8 := h8 ▸ E.dim_le _
      rw [hTy e he l hl0 hn]
      show spC 8 _ a b = spC 8 (msmul 4 _) a b
      rw [spC_smul, hext e he]
      unfold spC; rw [Emb.sp_part_pad (Nat.le_refl 8), Emb.sp_part_pad hr8, h16]
      have := MB.hsp e hn (if l = 1 then 1 else 2) (by split <;> simp)
      simp only [pad, msmul]
      by_cases hab : a < Γ.dim (Γ.esp e) ∧ b < Γ.dim (Γ.esp e)
      · simp only [hab, and_self, if_true]; exact this a hab.1 b hab.2
      · simp only [hab, if_false]; grind
    · rw [hTn e he l (Or.inr hn)]
  -- the base invariant
  have hbase : wtrace A.big Q0 W.s W.ss ≠ 0 := by
    have hm : E.mapS = id := funext fun t => rfl
    have h := E.wtrace_map hwf A.big_wf W.Q W.s W.ss W.inΓ W.closed
    rw [hm, List.map_id] at h
    show wtrace A.big (fun e => msmul 4 (E.ext W.Q e)) W.s W.ss ≠ 0
    rw [wtrace_smul]
    exact mxe_pow4_ne _ (by rw [show id W.s = W.s from rfl] at h; rw [h]; exact W.ne)
  have hN2 : ∀ e < A.big.ne, A.big.eso e < A.nV ∧ A.big.esp e < A.nV := A.bnd
  refine A.mxe_witness (fun _ _ => rfl) D hfs hff Q0 hflat T htr hsp W.s W.ss W.inΓ ?_ ?_
  · exact mxe_closed A.big A.big_wf A.nV A.mxeSel (fun v => decide (v ∈ al))
      (fun e he => (A.bnd e he).1) (fun v hv h => by simpa using hsel v hv h) W.s W.ss W.inΓ
      (mxe_chain_congr (q := etQ P par b0) (q' := A.big) rfl _ _ MB.hchain)
      (mxe_meet_congr (q := etQ P par b0) (q' := A.big) rfl (fun _ => rfl) _ _ _ MB.hmeet)
  · intro lab
    rcases MB.hwalk with hag | ⟨e1, es, hs, hss, hesp⟩
    · have hst : ∀ t ∈ W.s :: W.ss, StepAgree A.mxeS A.big
          (fun e => if A.mxeSel (Γ.eso e) then T e (lab e) else Q0 e) Q0 t := by
        intro t ht
        have hte : t.e < Γ.ne := by
          rcases List.mem_cons.mp ht with rfl | h
          · exact W.inΓ.1
          · exact W.inΓ.2 t h
        refine mxe_step_agree A.big A.big_wf A.nV A.mxeSel hN2 hte ?_
        show (if A.mxeSel (Γ.eso t.e) then T t.e (lab t.e) else Q0 t.e) = Q0 t.e
        split
        · rename_i h
          exact hTn _ hte _ (Or.inr (hag t ht (hsel _ (A.bnd _ hte).1 h)))
        · rfl
      rw [wtrace_congr2 _ _ _ _ _ _ hst]; exact hbase
    · have hin1 : ∀ x ∈ e1 :: es, x < Γ.ne := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · have := W.inΓ.1; rw [hs] at this; exact this
        · have := W.inΓ.2 ⟨x, false⟩ (by rw [hss]; exact List.mem_cons_of_mem _ (mxeBw_mem h))
          exact this
      have hwfS : A.mxeS.WF := mxeQ_wf _ _ _ A.big_wf A.bnd
      have he1 := hin1 e1 (by simp)
      have key := mxe_Zw_bw A.mxeS A.big (fun e => if A.mxeSel (Γ.eso e) then T e (lab e) else Q0 e)
        Q0 (A.big.dim (Γ.esp e1)) e1 es (by
          intro x hx
          have hx' := hin1 x hx
          have hxS : x < A.mxeS.ne := by rw [AdeSub.mxeS_ne]; exact hx'
          obtain ⟨q1, q2⟩ := A.mxeS_edge hx'
          have d1 := mxeSo_so_dim A.big A.nV A.mxeSel A.big_wf A.bnd hx'
          have d2 := mxeQ_old A.big A.nV A.mxeSel (A.bnd x hx').2
          have hde : A.big.dim (Γ.esp x) = A.big.dim (Γ.esp e1) := by
            rw [show Γ.esp x = Γ.esp e1 from hesp x hx]
          refine ⟨(hwfS.edge_types x hxS).1, (A.big_wf.edge_types x hx').1,
            (hwfS.edge_types x hxS).2, (A.big_wf.edge_types x hx').2, ?_, hde, ?_⟩
          · rw [q2, d2.2]; exact hde
          · intro a ha b hb
            rw [q1, show A.mxeS.dim (mxeSo A.big A.nV A.mxeSel x) = A.big.dim (Γ.eso x) from d1.2]
            show spC _ (if A.mxeSel (Γ.eso x) then T x (lab x) else Q0 x) a b = _
            split
            · rename_i h
              have h8 : A.big.dim (A.big.eso x) = 8 := (A.mxe_sel_so (fun _ _ => rfl) (A.bnd x hx').1 h).2
              have h8' : A.big.dim (Γ.eso x) = 8 := h8
              rw [h8, h8']
              exact hsp x hx' h _ a (hde ▸ ha) b (hde ▸ hb)
            · rfl)
      rw [hs, hss] at hbase ⊢
      have hsrc : (⟨e1, false⟩ : Step).src A.mxeS = Γ.esp e1 := by
        simp only [Step.src, Bool.false_eq_true, if_false]; exact (A.mxeS_edge he1).2
      have hsrc' : (⟨e1, false⟩ : Step).src A.big = Γ.esp e1 := rfl
      unfold wtrace at hbase ⊢
      rw [hsrc]; rw [hsrc'] at hbase
      have d2 := mxeQ_old A.big A.nV A.mxeSel (A.bnd e1 he1).2
      have hPf : Pf A.mxeS (Γ.esp e1) = (Pf A.big (Γ.esp e1) : Mat GI) := by
        unfold Pf; rw [d2.1]
      unfold pm at hbase ⊢
      rw [d2.2, hPf, tr_congr (mmul_congr (MEq.refl _ _ _) key)]
      exact hbase


end

end N2.HU
