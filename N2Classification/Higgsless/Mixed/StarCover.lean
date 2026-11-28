import N2Classification.Higgsless.Mixed.Star

/-!
# The mixed `D̃₄` star on a skeleton (`mx_`)

`mx_star_witness`: a node `i` joined by four half edges through the role `soV 8` (an `SO(8)`
acting through any `8` on each edge) to four distinct non-`so4` nodes has a Higgs witness, for
every flavor-free realisation, **without** `D4Uniform`.  This is `adeH_so8MixStar` (and it covers
the uniform case as well).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- Reordering the four edges of a star. -/
theorem StarAt.perm {i : Nat} {ρ : Role} {ks js : Nat → Nat} (H : StarAt s i ρ ks js)
    (π : Nat → Nat) (hπ : ∀ t < 4, π t < 4) (hinj : ∀ t < 4, ∀ t' < 4, π t = π t' → t = t') :
    StarAt s i ρ (fun t => ks (π t)) (fun t => js (π t)) where
  hi := H.hi
  hk t ht := H.hk (π t) (hπ t ht)
  hend t ht := H.hend (π t) (hπ t ht)
  hj t ht := H.hj (π t) (hπ t ht)
  hjinj t ht t' ht' h := hinj t ht t' ht' (H.hjinj _ (hπ t ht) _ (hπ t' ht') h)

/-- **Pigeonhole**: two of four `8`s coincide; `π` puts them first. -/
theorem mx_pair (w : Nat → List Nat)
    (hw : ∀ t < 4, w t = [1, 0, 0, 0] ∨ w t = [0, 0, 1, 0] ∨ w t = [0, 0, 0, 1]) :
    ∃ π : Nat → Nat, (∀ t < 4, π t < 4) ∧ (∀ t < 4, ∀ t' < 4, π t = π t' → t = t') ∧
      w (π 0) = w (π 1) := by
  by_cases h01 : w 0 = w 1
  · exact ⟨fun t => [0, 1, 2, 3].getD t 0, by decide, by decide, h01⟩
  by_cases h02 : w 0 = w 2
  · exact ⟨fun t => [0, 2, 1, 3].getD t 0, by decide, by decide, h02⟩
  by_cases h03 : w 0 = w 3
  · exact ⟨fun t => [0, 3, 1, 2].getD t 0, by decide, by decide, h03⟩
  by_cases h12 : w 1 = w 2
  · exact ⟨fun t => [1, 2, 0, 3].getD t 0, by decide, by decide, h12⟩
  by_cases h13 : w 1 = w 3
  · exact ⟨fun t => [1, 3, 0, 2].getD t 0, by decide, by decide, h13⟩
  by_cases h23 : w 2 = w 3
  · exact ⟨fun t => [2, 3, 0, 1].getD t 0, by decide, by decide, h23⟩
  exfalso
  rcases hw 0 (by omega) with a | a | a <;> rcases hw 1 (by omega) with b | b | b <;>
    rcases hw 2 (by omega) with d | d | d <;> rcases hw 3 (by omega) with e | e | e <;>
    simp_all

/-- The split star placed at `i`: copies `0, 1, 2 ↦ i` (edges `0, 1 | 2 | 3`), leaf `3 + t ↦ js t`. -/
def mxStarSub {i : Nat} {ks js : Nat → Nat} (H : StarAt s i (.soV 8) ks js) (σ : Nat → Role)
    (hσ : LeafRoles s (.soV 8) ks js σ) (hne : ∀ t < 4, js t ≠ i) : AdeSub s mxStarQ where
  nV := 7
  node v := if v < 3 then i else js (v - 3)
  virt _ := false
  sk := ks
  fwd e := decide ((s.edges.getD (ks e) dE).a = i)
  ρ v := if v < 3 then .soV 8 else σ (v - 3)
  inc v := if v = 0 then 0 else if v = 1 then 2 else if v = 2 then 3 else v - 3
  wf := mxStarQ_wf
  bnd e he := by
    rw [mxStarQ_ne] at he
    obtain ⟨h1, h2, -⟩ := mxStarQ_ends e he
    omega
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := by
    by_cases h : v < 3
    · simp only [h, if_true]; exact H.hi
    · simp only [h, if_false]; exact H.hj _ (by omega)
  sd v hv _ := by
    have hso := mxStarQ_so v hv
    by_cases h : v < 3
    · simp only [h, if_true]
      refine ⟨by decide, by rw [hso]; simp [h, roleSO, ade_SD, cov_roleSD], ?_⟩
      have : mxStarQ.dim v = 8 := by
        have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      rw [this]; decide
    · simp only [h, if_false]
      obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hσ (v - 3) (by omega)
      refine ⟨a3, ?_, ?_⟩
      · rw [a5, hso]; simp [h, roleSO, ade_SD, cov_roleSD]
      · have : mxStarQ.dim v = 2 := by
          have : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> rfl
        rw [this]; exact a6
  sk_lt e he _ := by
    rw [mxStarQ_ne] at he
    refine ⟨(H.hk e he).1, (H.hk e he).2, ?_⟩
    obtain ⟨h1, h2, -⟩ := mxStarQ_ends e he
    have hn := hne e he
    obtain ⟨σa, σb, -⟩ := hσ e he
    unfold EdgeOK
    simp only [h1, if_true, h2, show ¬ (e + 3 < 3) by omega, if_false, Nat.add_sub_cancel]
    rcases H.hend e he with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · rw [if_pos (by simpa using e1)]
      exact ⟨e1, e2, e3, σb e2⟩
    · rw [if_neg (by rw [e2]; simpa using hn)]
      exact ⟨e1, e2, e3, σa e2⟩
  sk_inj e he e' he' _ _ h := by
    rw [mxStarQ_ne] at he he'
    apply H.hjinj e he e' he'
    have hn := hne e he; have hn' := hne e' he'
    rcases H.hend e he with ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩ <;>
      rcases H.hend e' he' with ⟨a2, b2, -⟩ | ⟨a2, b2, -⟩ <;> rw [h] at a1 b1 <;> omega
  leaf_inj _ _ _ _ h := absurd h (by decide)
  inc_ok v hv _ := by
    have hv7 : v < 7 := hv
    refine ⟨?_, rfl, ?_⟩
    · rw [mxStarQ_ne]; split
      · omega
      · split
        · omega
        · split <;> omega
    · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end

/-- `tr(G · pad Y) = tr(G · Y)` on `d × d`. -/
theorem mx_tr_pad (d : Nat) (G Y : Mat GI) : tr d (mmul d G (pad d d Y)) = tr d (mmul d G Y) := by
  unfold tr mmul pad
  exact fsum_congr _ fun a ha => fsum_congr _ fun b hb => by rw [if_pos ⟨hb, ha⟩]

theorem mxStar_inP : Emb.InP (P := mxStarQ) mxStarS mxStarSS := ⟨by decide, by decide⟩

section
variable {s : Skeleton} {fs : List Factor} {c : List SHyper}

/-- **The mixed `D̃₄` star.** -/
theorem mx_star_witness (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    {i : Nat} {ks js : Nat → Nat} (H0 : StarAt s i (.soV 8) ks js) : HasHiggsWitness fs c := by
  -- the four `8`s at the centre
  have hrole : ∀ t < 4, Role.soV 8 ∈ roles (fs.getD (D.φ i) .G2) (wAt (D.hyp (ks t)) (D.φ i)) := by
    intro t ht
    obtain ⟨hk, hh⟩ := H0.hk t ht
    have hbso : kindAt s (s.edges.getD (ks t) dE).b ≠ .so4 := by
      rcases H0.hend t ht with ⟨_, hb, _⟩ | ⟨hb, _, _⟩
      · rw [hb]; exact (H0.hj t ht).2
      · rw [hb]; exact H0.hi.2
    obtain ⟨_, ⟨ρa, ha, ma⟩, ⟨ρb, hb, mb⟩⟩ := cov_edge_roles D hk hh hbso
    rcases H0.hend t ht with ⟨e1, _, e3⟩ | ⟨e1, _, e3⟩
    · rw [ha] at e3; cases e3; rw [e1] at ma; exact ma
    · rw [hb] at e3; cases e3; rw [e1] at mb; exact mb
  have hD4 : fs.getD (D.φ i) .G2 = .D 4 := (mx_soV8 (hrole 0 (by omega))).1
  obtain ⟨π, hπ, hinj, hpair⟩ := mx_pair (fun t => wAt (D.hyp (ks t)) (D.φ i))
    (fun t ht => (mx_soV8 (hrole t ht)).2)
  have H := H0.perm π hπ hinj
  obtain ⟨σ, hσ⟩ := leafRoles_exist D H hfs hff
  have hne := fun t (ht : t < 4) => star_ne D H hfs hff ht
  let A := mxStarSub H σ hσ hne
  have hleaf : A.pat.Leaves D (A.wt D) := fun _ _ h => nomatch h
  have hu : ∀ e < mxStarQ.ne, A.virt (mxStarQ.eso e) = false →
      wAt (D.hyp (A.sk e)) (D.φ (A.node (mxStarQ.eso e))) = A.wt D (mxStarQ.eso e) := by
    intro e he _
    rw [mxStarQ_ne] at he
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rfl
    · exact hpair.symm
    · rfl
    · rfl
  let P := A.mx_cpat D hfs hff hleaf hu
  let lab : Nat → Nat := fun v => mx_lab (A.wt D v)
  let E := A.emb
  have hbig : ∀ v < 7, A.big.dim v = if v < 3 then 8 else roleDim (σ (v - 3)) := by
    intro v hv
    show (if v < 7 ∧ false = false then roleDim (if v < 3 then Role.soV 8 else σ (v - 3)) else _) = _
    rw [if_pos ⟨hv, rfl⟩]; split <;> rfl
  have hφi : ∀ v < 3, P.slot v = D.φ i := fun v hv => by
    change (if (false : Bool) = true then fs.length else
      D.φ (if v < 3 then i else js (π (v - 3)))) = D.φ i
    simp [hv]
  have hext : ∀ (C : Config GI), ∀ e < 4, E.ext C e = pad 8 2 (C e) := by
    intro C e he
    have := E.ext_at C (e := e) (by rw [mxStarQ_ne]; exact he)
    obtain ⟨-, -, d1, d2⟩ := mxStarQ_ends e he
    rw [d1, d2] at this; exact this
  have hsoC : ∀ (C : Config GI), ∀ e < 4, soC (A.big.dim (A.big.esp e)) (E.ext C e) =
      pad 8 8 (soC 2 (C e)) := by
    intro C e he
    rw [hext C e he]
    obtain ⟨-, h2, -⟩ := mxStarQ_ends e he
    have hd : 2 ≤ A.big.dim (A.big.esp e) := by
      show 2 ≤ A.big.dim (mxStarQ.esp e)
      rw [h2, hbig _ (by omega), if_neg (by omega), Nat.add_sub_cancel]
      exact (hσ e he).2.2.2.2.2.1
    exact Emb.so_part_pad (by decide) hd _
  refine mx_witness P (fun v => decide (3 ≤ v)) (E.ext (mxStarC lab))
    (E.ext (fun e => mxStarT e 0)) (E.mapS mxStarS) (mxStarSS.map E.mapS) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the copies
    intro v hv hs
    have hv3 : v < 3 := by simpa using hs
    have hv' : v < 7 := hv
    refine ⟨by rw [show A.big.so v = mxStarQ.so v from rfl, mxStarQ_so v hv']; simpa using hv3,
      by rw [hbig v hv', if_pos hv3], by rw [hφi v hv3]; exact D.φ_lt H.hi.1,
      by rw [hφi v hv3]; exact hD4, ?_⟩
    obtain ⟨hi, hiv, hio⟩ := A.inc_ok v hv' rfl
    obtain ⟨_, _, _, r⟩ := A.endFacts D hi hiv (v := v) (by rcases hio with h | h <;> simp [h])
    have hn : A.node v = i := by show (if v < 3 then i else _) = i; simp [hv3]
    have hρ : A.ρ v = .soV 8 := by show (if v < 3 then Role.soV 8 else _) = _; simp [hv3]
    rw [hρ, hn, hD4] at r
    have hw : P.wt v = wAt (D.hyp (A.sk (A.inc v))) (D.φ i) := by
      show A.wt D v = _; unfold AdeSub.wt; rw [hn]
    rw [hw]; exact r
  · -- the leaves
    intro v hv hs r hr t ht
    have hv' : v < 7 := hv
    have hv3 : 3 ≤ v := by simpa using hs
    have hend : ∃ e0 < mxStarQ.ne, mxStarQ.eso e0 = v ∨ mxStarQ.esp e0 = v :=
      ⟨v - 3, by rw [mxStarQ_ne]; omega, Or.inr ((mxStarQ_ends (v - 3) (by omega)).2.1.trans
        (by omega))⟩
    rw [show v = E.φ v from rfl, E.mom_ext_img mxStarQ_wf A.big_wf _ v hend r t]
    split
    · next hrt =>
      have hso : mxStarQ.so v = false := by rw [mxStarQ_so v hv']; simp; omega
      rw [mx_mom_sp mxStarQ_wf _ hso]
      refine fsum_eq_zero _ fun e he => ?_
      split
      · next he' =>
        rw [mxStarQ_ne] at he
        obtain ⟨-, h2, h3, h4⟩ := mxStarQ_ends e he
        rw [h3]
        rw [← he', h4] at hrt
        exact mxStar_iso he _ hrt.1 hrt.2
      · rfl
    · rfl
  · -- transport, edge by edge
    intro e he _ A' hA'
    have he4 : e < 4 := he
    rw [hsoC _ e he4, hsoC _ e he4, mx_tr_pad, mx_tr_pad]
    exact mxStar_tr he4 _ hA'
  · -- the reference configuration is flat at the centre
    intro a _ r hr t ht
    by_cases ha : a = D.φ i
    · subst ha
      have : ∀ e < A.big.ne, (if P.slot (A.big.eso e) = D.φ i ∧
          decide (3 ≤ A.big.eso e) = false then
            soC (A.big.dim (A.big.esp e)) (E.ext (fun e => mxStarT e 0) e) r t else 0) =
          soC 2 (mxStarT e 0) r t := by
        intro e he
        have he4 : e < 4 := he
        obtain ⟨h1, -⟩ := mxStarQ_ends e he4
        have h1' : A.big.eso e < 3 := h1
        rw [if_pos ⟨hφi _ h1, by simpa using h1'⟩, hsoC _ e he4]
        simp [pad, hr, ht]
      rw [fsum_congr _ this]
      exact mxStar_base r hr t ht
    · refine fsum_eq_zero _ fun e he => ?_
      have he4 : e < 4 := he
      obtain ⟨h1, -⟩ := mxStarQ_ends e he4
      rw [if_neg (fun h => ha (h.1.symm.trans (hφi _ h1)))]
  · refine ⟨E.ψ_lt _ mxStar_inP.1, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact E.ψ_lt _ (mxStar_inP.2 u hu)
  · exact E.closed_map _ _ mxStar_inP mxStar_closed
  · rw [E.wtrace_map mxStarQ_wf A.big_wf _ _ _ mxStar_inP mxStar_closed]
    exact mxStar_inv lab

end

end N2.HU
