import N2Classification.Higgsless.Upper.Realize
import N2Classification.Higgsless.Witness.ExBasic
import N2Classification.Higgsless.Witness.Usp6Spin
import N2Classification.Higgsless.Witness.Loop

/-!
# Adapters: every certificate type ⇒ `NodeFlat` ⇒ `HasHiggsWitness`

`QModel.nodeFlat_of_tr`: `NodeFlat` follows from
* `mom v = 0` at the nodes with `std v = true`, and
* for every factor `a` and spanning element `A`, `∑_{v at a, std v = false} tr(Π_v(A) · mom_v) = 0`
  with `Π_v(A) = ρ_v(T_A)` (`SO` node) or `ρ_v(T_A)ᵀ Jm` (`USp` node), which is `SNode.pi`.
(At an `SO` node `mom` is antisymmetric, so `⟨Π, mom⟩ = -tr(Π mom)`; at a `USp` node
`⟨Jm ρ, mom⟩ = -tr(ρᵀ Jm mom)` for any `mom`.)

Adapters:
* `QModel.ofExWitness` (`hl-exact`'s `ExWitness`, `Witness/ExBasic.lean`): each special node
  `sn` is the set of non-standard nodes at one factor, with the content's generators;
* `QModel.ofSpinWitness` (`Witness/Spin.lean`): `Spin(7)` nodes at `SO(7)` factors acting through
  `[0,0,1]`;
* `QModel.ofMixWitness` (`Witness/Usp6Spin.lean`): mixed `SO(7)` nodes (spinor + vector copies).
Each has a `CPat` form (`CPat.of…`), which is what a cover proof uses with `SkPat.toCPat`.
-/

namespace N2.HU
open N2.HW Semisimple

section
variable {S : Type} [Lean.Grind.CommRing S]

theorem Jm_anti (i j : Nat) : (Jm i j : S) = - Jm j i := by
  unfold Jm
  by_cases h1 : i % 2 = 0 ∧ j = i + 1
  · have h2 : ¬ (j % 2 = 0 ∧ i = j + 1) := by omega
    simp only [h1, h2, and_self, if_true, if_false]; grind
  · by_cases h2 : j % 2 = 0 ∧ i = j + 1
    · simp only [h1, h2, and_self, if_true, if_false]; grind
    · simp only [h1, h2, if_false]; grind

theorem so_part_anti (d : Nat) (A : Mat S) (r t : Nat) :
    mmul d (mmul d A Jm) (tp A) r t = - mmul d (mmul d A Jm) (tp A) t r := by
  unfold mmul tp
  rw [← fsum_neg]
  have e1 : (fsum d fun l => (fsum d fun m => A r m * Jm m l) * A t l) =
      fsum d fun l => fsum d fun m => A r m * Jm m l * A t l :=
    fsum_congr _ fun l _ => (fsum_mul_right _ _ _).symm
  have e2 : (fsum d fun l => -((fsum d fun m => A t m * Jm m l) * A r l)) =
      fsum d fun l => fsum d fun m => -(A t m * Jm m l * A r l) :=
    fsum_congr _ fun l _ => by rw [← fsum_mul_right, ← fsum_neg]
  rw [e1, e2, fsum_comm]
  exact fsum_congr _ fun m _ => fsum_congr _ fun l _ => by rw [Jm_anti m l]; grind

end

/-- At an `SO` node the moment map is antisymmetric. -/
theorem mom_anti {Γ : OSQ} (hΓ : Γ.WF) (Q : Config GI) {v : Nat} (hv : Γ.so v = true)
    (r t : Nat) : mom Γ Q v r t = - mom Γ Q v t r := by
  unfold mom
  rw [← fsum_neg]
  refine fsum_congr _ fun e he => ?_
  have hne : Γ.esp e ≠ v := by
    intro h; have := (hΓ.edge_types e he).2; rw [h, hv] at this; exact absurd this (by decide)
  unfold emom
  simp only [hne, if_false]
  split
  · rw [so_part_anti]; grind
  · grind

/-- `⟨K, M⟩ = -tr(K M)` for antisymmetric `M`. -/
theorem fro_so {d : Nat} (K M : Mat GI) (hM : ∀ r < d, ∀ t < d, M r t = - M t r) :
    fro d K M = - tr d (mmul d K M) := by
  unfold fro tr mmul
  rw [← fsum_neg]
  exact fsum_congr _ fun r _ => by
    rw [← fsum_neg]; exact fsum_congr _ fun t ht => by rw [hM t ht r ‹_›]; grind

/-- `⟨Jm G, M⟩ = -tr(Gᵀ Jm M)` for every `M`. -/
theorem fro_sp (d : Nat) (G M : Mat GI) :
    fro d (mmul d Jm G) M = - tr d (mmul d (mmul d (tp G) Jm) M) := by
  unfold fro tr mmul tp
  rw [← fsum_neg]
  -- RHS: ∑_r ∑_t (∑_l G l r J l t) M t r; swap r and t
  have : (fsum d fun r => -fsum d fun t => (fsum d fun l => G l r * Jm l t) * M t r) =
      fsum d fun t => fsum d fun r => -((fsum d fun l => G l r * Jm l t) * M t r) := by
    rw [← fsum_comm]
    exact fsum_congr _ fun r _ => (fsum_neg _ _).symm
  rw [this]
  refine fsum_congr _ fun t _ => fsum_congr _ fun r _ => ?_
  rw [← fsum_mul_right, ← fsum_mul_right, ← fsum_neg]
  exact fsum_congr _ fun l _ => by rw [Jm_anti t l]; grind

namespace QModel
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel Γ fs c)

/-- The trace pairing matrix of node `v` (`SNode.pi`). -/
def Pi (v A : Nat) : Mat GI :=
  if Γ.so v then (nodeM fs (M.slot v) (M.w v)).gen A
  else mmul (Γ.dim v) (tp ((nodeM fs (M.slot v) (M.w v)).gen A)) Jm

theorem fro_Kn (Q : Config GI) (v A : Nat) :
    fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) = - tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) := by
  unfold Kn Pi
  cases h : Γ.so v
  · simp only [Bool.false_eq_true, if_false]; exact fro_sp _ _ _
  · simp only [if_true]
    exact fro_so _ _ fun r _ t _ => mom_anti M.wf Q h r t

/-- **`NodeFlat` from standard nodes and trace F-terms of the special nodes.** -/
theorem nodeFlat_of_tr {Q : Config GI} (std : Nat → Bool)
    (hstd : ∀ v < M.nV, std v = true → ∀ r < Γ.dim v, ∀ t < Γ.dim v, mom Γ Q v r t = 0)
    (hsp : ∀ a < fs.length, ∀ A < ng (fs.getD a .G2),
      fsum M.nV (fun v => if M.slot v = a ∧ std v = false then
        tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) = 0) :
    M.NodeFlat Q := by
  intro a ha A hA
  have h := hsp a ha A hA
  have : (fsum M.nV fun v => if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) =
      - fsum M.nV (fun v => if M.slot v = a ∧ std v = false then
        tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) := by
    rw [← fsum_neg]
    refine fsum_congr _ fun v hv => ?_
    by_cases hs : M.slot v = a
    · cases hstdv : std v
      · simp only [hs, hstdv, and_self, if_true]; exact M.fro_Kn Q v A
      · simp only [hs, if_true, hstdv, Bool.true_eq_false, and_false, if_false]
        have := hstd v hv hstdv
        rw [show (0 : GI) = -0 by grind]; congr 1
        exact fsum_eq_zero _ fun r hr => fsum_eq_zero _ fun t ht => by rw [this r hr t ht]; grind
    · simp only [hs, false_and, if_false]; grind
  rw [this, h]; grind

/-! ### `ExWitness` -/

theorem fsum_mem_list (f : Nat → GI) :
    ∀ (L : List Nat) (n : Nat), L.Nodup → (∀ x ∈ L, x < n) →
      fsum n (fun v => if v ∈ L then f v else 0) = fsum L.length (fun i => f (L.getD i 0))
  | [], n, _, _ => by simp only [List.not_mem_nil, if_false, List.length_nil]; exact fsum_const_zero n
  | x :: L, n, hnd, hlt => by
    have hx : x ∉ L := (List.nodup_cons.mp hnd).1
    have ih := fsum_mem_list f L n (List.nodup_cons.mp hnd).2 (fun y hy => hlt y (by simp [hy]))
    have hsplit : (fsum n fun v => if v ∈ x :: L then f v else 0) =
        (fsum n fun v => if v = x then f v else 0) + fsum n (fun v => if v ∈ L then f v else 0) := by
      rw [← fsum_add]
      exact fsum_congr _ fun v _ => by
        by_cases h1 : v = x
        · subst h1; simp [hx]; grind
        · by_cases h2 : v ∈ L <;> simp [h1, h2] <;> grind
    rw [hsplit, ih, fsum_single (hlt x (by simp)) (fun v _ hv => by simp [hv])]
    simp only [if_true, List.length_cons]
    -- shift
    have shift : ∀ (m : Nat) (g : Nat → GI), fsum (m + 1) g = g 0 + fsum m (fun i => g (i + 1)) := by
      intro m g
      induction m with
      | zero => rw [fsum_succ, fsum_zero, fsum_zero]; grind
      | succ m ihm => rw [fsum_succ, ihm, fsum_succ]; grind
    rw [shift]
    simp

/-- **`ExWitness` adapter.** Every factor either has only standard nodes, or its non-standard
nodes are exactly the copies of a special node `sn ∈ sns` whose generators are the content's. -/
theorem ofExWitness {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hfac : ∀ a < fs.length, (∀ v < M.nV, M.slot v = a → std v = true) ∨
      ∃ sn ∈ sns, ng (fs.getD a .G2) ≤ sn.ng ∧ sn.cs.Nodup ∧
        (∀ v, v ∈ sn.cs ↔ (v < M.nV ∧ M.slot v = a ∧ std v = false)) ∧
        ∀ i < sn.cs.length, ∀ A < ng (fs.getD a .G2),
          MEq (Γ.dim (sn.c i)) (Γ.dim (sn.c i)) (sn.gen i A)
            ((nodeM fs (M.slot (sn.c i)) (M.w (sn.c i))).gen A)) :
    HasHiggsWitness fs c := by
  refine M.hasWitness W.Q W.s W.ss W.inΓ W.closed W.ne (M.nodeFlat_of_tr std
    (fun v _ hs r hr t ht => W.flat v hs r hr t ht) ?_)
  intro a ha A hA
  rcases hfac a ha with hall | ⟨sn, hsn, hng, hnd, hiff, hgen⟩
  · exact fsum_eq_zero _ fun v hv => by
      rw [if_neg]
      intro h
      have := hall v hv h.1
      rw [this] at h; exact absurd h.2 (by decide)
  · have hF := W.sflat sn hsn A (by omega)
    have e1 : (fsum M.nV fun v => if M.slot v = a ∧ std v = false then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ W.Q v)) else 0) =
        fsum M.nV (fun v => if v ∈ sn.cs then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ W.Q v)) else 0) :=
      fsum_congr _ fun v hv => by
        by_cases h : M.slot v = a ∧ std v = false
        · rw [if_pos h, if_pos ((hiff v).mpr ⟨hv, h⟩)]
        · rw [if_neg h, if_neg (fun hm => h ((hiff v).mp hm).2)]
    rw [e1, fsum_mem_list _ sn.cs M.nV hnd (fun x hx => ((hiff x).mp hx).1)]
    rw [← hF]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    obtain ⟨_, hsl, _⟩ := (hiff _).mp hci
    have hg := hgen i hi A hA
    show tr (Γ.dim (sn.c i)) (mmul (Γ.dim (sn.c i)) (M.Pi (sn.c i) A) (mom Γ W.Q (sn.c i))) =
      tr (Γ.dim (sn.c i)) (mmul (Γ.dim (sn.c i)) (sn.pi Γ i A) (mom Γ W.Q (sn.c i)))
    refine tr_congr (mmul_congr ?_ (MEq.refl _ _ _))
    unfold Pi SNode.pi
    cases Γ.so (sn.c i)
    · simp only [Bool.false_eq_true, if_false]
      exact mmul_congr (fun r hr t ht => (hg t ht r hr).symm) (MEq.refl _ _ _)
    · simp only [if_true]; exact MEq.symm hg

/-! ### `Spin(7)` nodes -/

theorem nodeM_spin7 {v : Nat} (hs : M.slot v < fs.length) (hB : fs.getD (M.slot v) .G2 = .B 3)
    (hw : M.w v = [0, 0, 1]) : nodeM fs (M.slot v) (M.w v) = spin7M := by
  unfold nodeM; rw [if_pos hs, hB, hw]; rfl

theorem nodeM_vec7 {v : Nat} (hs : M.slot v < fs.length) (hB : fs.getD (M.slot v) .G2 = .B 3)
    (hw : M.w v = [1, 0, 0]) : nodeM fs (M.slot v) (M.w v) = vecM 7 := by
  unfold nodeM; rw [if_pos hs, hB, hw]; rfl

theorem tr_msmul (d : Nat) (k : GI) (X : Mat GI) : tr d (msmul k X) = k * tr d X := by
  unfold tr msmul; rw [fsum_mul_left]

theorem spin7_gen {A : Nat} (h : A / 7 ≠ A % 7) :
    spin7M.gen A = msmul (-1) (mmul 8 (Lmat (A / 7)) (Lmat (A % 7))) := by
  funext r t; simp only [spin7M, h, if_false, msmul, mmul, Lmat]; grind

theorem tr_spin7 (A : Nat) (X : Mat GI) :
    tr 8 (mmul 8 (spin7M.gen A) X) =
      if A / 7 = A % 7 then 0 else - tr 8 (mmul 8 (mmul 8 (Lmat (A / 7)) (Lmat (A % 7))) X) := by
  by_cases h : A / 7 = A % 7
  · rw [if_pos h]
    have : spin7M.gen A = fun _ _ => 0 := by funext r t; simp [spin7M, h]
    rw [this, mmul_zero_left]; unfold tr; exact fsum_const_zero _
  · rw [if_neg h, spin7_gen h, mmul_smul_left, tr_msmul]; grind

/-- **`SpinWitness` adapter**: the `Spin(7)` nodes (`spin v`) are at `SO(7)` factors acting
through the spinor `[0,0,1]`. -/
theorem ofSpinWitness {spin : Nat → Bool} (W : SpinWitness Γ spin)
    (hin : W.s.e < Γ.ne ∧ ∀ t ∈ W.ss, t.e < Γ.ne)
    (hspin : ∀ v < M.nV, spin v = true → M.slot v < fs.length ∧
      fs.getD (M.slot v) .G2 = .B 3 ∧ M.w v = [0, 0, 1] ∧ Γ.so v = true) :
    HasHiggsWitness fs c := by
  refine M.hasWitness W.Q W.s W.ss hin W.closed W.ne (M.nodeFlat_of_tr (fun v => !spin v)
    (fun v _ hs r hr t ht => (W.flat v).1 (by simpa using hs) r hr t ht) ?_)
  intro a _ A hA
  refine fsum_eq_zero _ fun v hv => ?_
  by_cases hc : M.slot v = a ∧ (!spin v) = false
  · rw [if_pos hc]
    have hsv : spin v = true := by simpa using hc.2
    obtain ⟨hs, hB, hw, hso⟩ := hspin v hv hsv
    have hd := M.ndim v hv
    rw [M.nodeM_spin7 hs hB hw] at hd
    have hPi : M.Pi v A = spin7M.gen A := by unfold Pi; rw [if_pos hso, M.nodeM_spin7 hs hB hw]
    rw [hPi, ← hd]
    show tr 8 (mmul 8 (spin7M.gen A) (mom Γ W.Q v)) = 0
    rw [tr_spin7]
    split
    · rfl
    · have hA' : A < 49 := by rw [← hc.1, hB] at hA; exact hA
      rw [(W.flat v).2 hsv (A / 7) (by omega) (A % 7) (by omega)]; grind
  · rw [if_neg hc]

/-! ### Mixed `SO(7)` nodes -/

theorem tr_vec7 (A : Nat) (X : Mat GI) (hX : ∀ r < 7, ∀ t < 7, X r t = - X t r) (hA : A < 49) :
    tr 7 (mmul 7 (vecGen 7 A) X) = if A / 7 = A % 7 then 0 else -4 * X (A / 7) (A % 7) := by
  have hi : A / 7 < 7 := by omega
  have hj : A % 7 < 7 := by omega
  unfold tr mmul
  by_cases h : A / 7 = A % 7
  · rw [if_pos h]
    exact fsum_eq_zero _ fun r _ => fsum_eq_zero _ fun l _ => by simp [vecGen, h]; grind
  · rw [if_neg h]
    rw [fsum_two hi hj h (fun r _ h1 h2 => fsum_eq_zero _ fun l _ => by
      simp [vecGen, h, h1, h2]; grind)]
    rw [fsum_single hj (fun l _ hl => by simp [vecGen, h, hl]; grind),
      fsum_single hi (fun l _ hl => by simp [vecGen, h, hl, Ne.symm h]; grind)]
    simp only [vecGen, h, not_false_eq_true, and_self, if_true, true_and, Ne.symm h, and_true]
    rw [hX _ hj _ hi]
    simp; grind

/-- **`MixWitness` adapter**: each pair `(s, v)` is the spinor and vector copy of one `SO(7)`
factor (weights `[0,0,1]`, `[1,0,0]`), and they are the only non-standard nodes there. -/
theorem ofMixWitness {std : Nat → Bool} {sv : List (Nat × Nat)} (W : MixWitness Γ std sv)
    (hin : W.s.e < Γ.ne ∧ ∀ t ∈ W.ss, t.e < Γ.ne)
    (hpair : ∀ p ∈ sv, p.1 < M.nV ∧ p.2 < M.nV ∧ p.1 ≠ p.2 ∧ std p.1 = false ∧ std p.2 = false ∧
      M.slot p.1 = M.slot p.2 ∧ M.slot p.1 < fs.length ∧ fs.getD (M.slot p.1) .G2 = .B 3 ∧
      M.w p.1 = [0, 0, 1] ∧ M.w p.2 = [1, 0, 0] ∧
      ∀ v < M.nV, M.slot v = M.slot p.1 → std v = true ∨ v = p.1 ∨ v = p.2) :
    HasHiggsWitness fs c := by
  refine M.hasWitness W.Q W.s W.ss hin W.closed W.ne (M.nodeFlat_of_tr std
    (fun v _ hs r hr t ht => W.flat v hs r hr t ht) ?_)
  intro a _ A hA
  by_cases hex : ∃ p ∈ sv, M.slot p.1 = a
  · obtain ⟨p, hp, hpa⟩ := hex
    obtain ⟨h1, h2, h12, hs1, hs2, hsl, hlt, hB, hw1, hw2, honly⟩ := hpair p hp
    obtain ⟨hd1, hd2, hso1, hso2⟩ := W.dims p hp
    rw [fsum_two h1 h2 h12 (fun v hv hv1 hv2 => by
      rw [if_neg]; intro hc
      rcases honly v hv (by rw [hc.1, hpa]) with h | h | h
      · rw [h] at hc; exact absurd hc.2 (by decide)
      · exact hv1 h
      · exact hv2 h)]
    rw [if_pos ⟨hpa, hs1⟩, if_pos ⟨by rw [← hsl, hpa], hs2⟩]
    have hB2 : fs.getD (M.slot p.2) .G2 = .B 3 := by rw [← hsl]; exact hB
    have hPi1 : M.Pi p.1 A = spin7M.gen A := by unfold Pi; rw [if_pos hso1, M.nodeM_spin7 hlt hB hw1]
    have hPi2 : M.Pi p.2 A = vecGen 7 A := by
      unfold Pi; rw [if_pos hso2, M.nodeM_vec7 (by rw [← hsl]; exact hlt) hB2 hw2]; rfl
    rw [hPi1, hPi2, hd1, hd2, tr_spin7]
    have hA' : A < 49 := by rw [← hpa, hB] at hA; exact hA
    rw [tr_vec7 A _ (fun r _ t _ => mom_anti M.wf W.Q hso2 r t) hA']
    by_cases h : A / 7 = A % 7
    · simp only [h, if_true]; grind
    · simp only [h, if_false]
      have hm := W.mix p hp (A / 7) (by omega) (A % 7) (by omega)
      have hrt : MEq 8 8 (mmul 8 (Lmat (A / 7)) (Lmat (A % 7))) (Rt (A / 7) (A % 7)) :=
        fun r hr t ht => by rw [Rt_eq _ (by omega) _ (by omega) r hr t ht, if_neg h]
      rw [tr_congr (mmul_congr hrt (MEq.refl 8 8 (mom Γ W.Q p.1)))]
      grind
  · refine fsum_eq_zero _ fun v hv => ?_
    rw [if_neg]; intro hc
    obtain ⟨p, hp, hvp⟩ := W.cover v hc.2
    obtain ⟨_, _, _, _, _, hsl, _⟩ := hpair p hp
    rcases hvp with rfl | rfl
    · exact hex ⟨p, hp, hc.1⟩
    · exact hex ⟨p, hp, by rw [hsl]; exact hc.1⟩

end QModel

end N2.HU
