import N2Classification.Semisimple.SULower
import N2Classification.Semisimple.FixedTriples

/-!
# Multi-charged matter between `SU` factors, at arbitrary rank

All statements are rank-free. The only inputs are `pair_bound`/`triple_bound` (and a product
version over any list of partners, `prod_bound`), and the lower bounds of `SULower.lean`:
`dim R ≥ N`, `ind R ≥ ind □` for every non-trivial irrep of `SU(N)`, and
`2 dim R ≥ N(N-1)`, `ind R ≥ (N-2) ind □` (`≥ 4 ind □` for `SU(2)`) if `R ≠ □, □̄`.

* `su_pair_large`: a hyper charged under `SU(Nₐ)` with `Nₐ ≥ 14` and under another `SU(N_b)` is
  a full bifundamental `□ ⊗ □` (any of `□`, `□̄` on each side) with `N_a ≤ 2 N_b`, `N_b ≤ 2 N_a`.
* `su_multi_charged_pair`: **[BT] Table 3 for two `SU` factors at all ranks**: if both ranks are
  `≤ 12` this is `multi_fixed_pair`; otherwise `su_pair_large`.
* `su_triple_small`: three `SU` factors sharing a hyper have `N ≤ 4`; hence
  `su_multi_charged_triple` (**[BT] Table 4**) from `multi_fixed_triple`: only the `SU(2)³`
  trifundamental.
* `su_no_four_gons`: **no 4-gons**: a hyper charged only under `SU` factors is charged under at
  most three of them. (Four charged factors force `SU(2)⁴` and `(2,2,2,2)`, which is real, so
  it cannot be a half-hyper; a fifth charged factor violates the bound.)
-/

namespace N2
namespace Semisimple

/-! ## Arithmetic helpers -/

theorem key_ineq {m I D u T c : Nat} (hI : c * u ≤ I) (hP : m * I * D ≤ T * u) (hu : 0 < u) :
    m * c * D ≤ T := by
  apply Nat.le_of_mul_le_mul_right _ hu
  calc m * c * D * u = m * (c * u) * D := by
        simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ m * I * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left m hI)
    _ ≤ T * u := hP

theorem mulH_cases (h : SHyper) : (h.half = true ∧ mulH h = 1) ∨ (h.half = false ∧ mulH h = 2) := by
  unfold mulH; cases h.half <;> simp

theorem one_le_mulH (h : SHyper) : 1 ≤ mulH h := by
  rcases mulH_cases h with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

/-- `x ≤ 4`-type bound from two cross inequalities. -/
theorem cross_bound {x y z : Nat} (h1 : y * z ≤ 4 * x) (h2 : x * z ≤ 4 * y) (hy : 0 < y) :
    z ≤ 4 := by
  refine Classical.byContradiction fun hz => ?_
  have a1 : y * 5 ≤ y * z := Nat.mul_le_mul_left y (by omega)
  have a2 : x * 5 ≤ x * z := Nat.mul_le_mul_left x (by omega)
  omega

/-! ## Products over lists of partners -/

theorem fprod_ge_list {f : Nat → Nat} : ∀ {n : Nat}, (∀ b < n, 1 ≤ f b) → ∀ L : List Nat,
    L.Nodup → (∀ b ∈ L, b < n) → lprod (L.map f) ≤ fprod n f
  | 0, _, L, _, hL => by
      cases L with
      | nil => exact Nat.le_refl _
      | cons x _ => exact absurd (hL x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, hf, L, hnd, hL => by
      rw [fprod_succ]
      by_cases hn : n ∈ L
      · have hp := (List.perm_cons_erase hn).map f
        rw [lprod_perm hp, List.map_cons]
        have ih := fprod_ge_list (n := n) (fun b hb => hf b (by omega)) (L.erase n)
          (hnd.erase n) (fun b hb => by
            have := (hnd.mem_erase_iff).mp hb
            have := hL b this.2; omega)
        show f n * lprod ((L.erase n).map f) ≤ _
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ ih
      · have ih := fprod_ge_list (n := n) (fun b hb => hf b (by omega)) L hnd (fun b hb => by
          have := hL b hb
          have : b ≠ n := fun e => hn (e ▸ hb)
          omega)
        calc lprod (L.map f) = lprod (L.map f) * 1 := (Nat.mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul ih (hf n (by omega))

section
variable {gs : List SimpleData} {c : List SHyper}

theorem dimExcept_ge_list (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper} (hv : Valid gs h)
    {a : Nat} (L : List Nat) (hnd : L.Nodup) (hL : ∀ b ∈ L, b < gs.length) (haL : a ∉ L) :
    lprod (L.map fun b => (fac gs b).dim (wAt h b)) ≤ dimExcept gs h a := by
  have := fprod_ge_list (dims_pos hwf hv a) L hnd hL
  have e : L.map (fun b => if b = a then 1 else (fac gs b).dim (wAt h b)) =
      L.map fun b => (fac gs b).dim (wAt h b) := by
    apply List.map_congr_left; intro b hb
    have : b ≠ a := fun e => haL (e ▸ hb)
    simp [this]
  rw [e] at this; exact this

/-- The basic inequality with any list of partners. -/
theorem prod_bound (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a : Nat} (ha : a < gs.length)
    (L : List Nat) (hnd : L.Nodup) (hL : ∀ b ∈ L, b < gs.length) (haL : a ∉ L) :
    mulH h * (fac gs a).ind (wAt h a) * lprod (L.map fun b => (fac gs b).dim (wAt h b)) ≤
      targetAt gs a :=
  Nat.le_trans (Nat.mul_le_mul_left _ (dimExcept_ge_list hwf hv L hnd hL haL))
    (contribAt_le_target hc hh ha)

/-! ## `SU` factors -/

/-- `w` is `□` or `□̄`. -/
def IsFund (n : Nat) (w : List Nat) : Prop := w = fw n false ∨ w = fw n true

theorem isFund_ind {n : Nat} (hn : 1 ≤ n) {w : List Nat} (hw : IsFund n w) :
    (A n).ind w = uA n := by
  rcases hw with rfl | rfl <;> exact ind_fw n hn _

theorem isFund_dim {n : Nat} (hn : 1 ≤ n) {w : List Nat} (hw : IsFund n w) :
    (A n).dim w = n + 1 := by
  rcases hw with rfl | rfl <;> exact dim_fw n hn _

theorem su_len {h : SHyper} (hv : Valid gs h) {a n : Nat} (ha : a < gs.length)
    (hfa : fac gs a = A n) : (wAt h a).length = n := by
  have := hv.2.1 a ha; rw [hfa, rank_A] at this; exact this

theorem su_ne {h : SHyper} {a n : Nat} (hfa : fac gs a = A n) (hnt : ¬ TrivAt gs h a) :
    wAt h a ≠ List.replicate n 0 := by
  intro e; apply hnt; unfold TrivAt; rw [e, hfa, zeroW_A]

theorem su_triv {h : SHyper} {a n : Nat} (hfa : fac gs a = A n) (ht : TrivAt gs h a) :
    wAt h a = List.replicate n 0 := by
  unfold TrivAt at ht; rw [ht, hfa, zeroW_A]

theorem su_target {a n : Nat} (hfa : fac gs a = A n) (hn : 1 ≤ n) :
    targetAt gs a = 4 * (n + 1) * uA n := by
  unfold targetAt; rw [hfa, target_A_uA n hn]

/-- A full bifundamental is never a half-hyper when one side is `SU(N)`, `N ≥ 3`. -/
theorem half_false_of_fund {h : SHyper} (hv : Valid gs h) {a n : Nat} (ha : a < gs.length)
    (hfa : fac gs a = A n) (hn : 2 ≤ n) (hw : IsFund n (wAt h a)) : h.half = false := by
  cases hh : h.half
  · rfl
  · have := (hv.2.2.2 hh).1 a ha
    rw [hfa] at this
    rcases hw with e | e <;> rw [e, selfDual_fw n hn] at this <;> exact absurd this (by simp)

theorem su_pair_ineq (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b na nb : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) (hfa : fac gs a = A na) (hfb : fac gs b = A nb)
    (hna : 1 ≤ na) :
    mulH h * (A na).ind (wAt h a) * (A nb).dim (wAt h b) ≤ 4 * (na + 1) * uA na := by
  have := pair_bound hwf hc hh hv ha hb hab
  rw [hfa, hfb, su_target hfa hna] at this; exact this

/-- **Large `SU` rank.** A hyper charged under `SU(Nₐ)`, `Nₐ ≥ 14`, and under a second
`SU(N_b)` is a full bifundamental with `Nₐ ≤ 2N_b` and `N_b ≤ 2Nₐ`. -/
theorem su_pair_large (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b na nb : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) (hfa : fac gs a = A na) (hfb : fac gs b = A nb)
    (hna : 13 ≤ na) (hnb : 1 ≤ nb) (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b) :
    IsFund na (wAt h a) ∧ IsFund nb (wAt h b) ∧ h.half = false ∧
      na + 1 ≤ 2 * (nb + 1) ∧ nb + 1 ≤ 2 * (na + 1) := by
  have Pa := su_pair_ineq hwf hc hh hv ha hb hab hfa hfb (by omega)
  have Pb := su_pair_ineq hwf hc hh hv hb ha (Ne.symm hab) hfb hfa hnb
  have la := su_len hv ha hfa
  have lb := su_len hv hb hfb
  have nea := su_ne hfa hnta
  have neb := su_ne hfb hntb
  have hua := uA_pos na (by omega)
  have hub := uA_pos nb hnb
  have Da := dim_ind_ge na _ la nea
  have Db := dim_ind_ge nb _ lb neb
  have hm := one_le_mulH h
  by_cases fa : IsFund na (wAt h a)
  · rw [isFund_ind (by omega) fa] at Pa
    rw [isFund_dim (by omega) fa] at Pb
    by_cases fb : IsFund nb (wAt h b)
    · rw [isFund_dim hnb fb] at Pa
      rw [isFund_ind hnb fb] at Pb
      have e1 := key_ineq (c := 1) (by omega) Pa hua
      have e2 := key_ineq (c := 1) (by omega) Pb hub
      have hhalf := half_false_of_fund hv ha hfa (by omega) fa
      have hm2 : mulH h = 2 := by unfold mulH; rw [hhalf]; rfl
      rw [hm2] at e1 e2
      exact ⟨fa, fb, hhalf, by omega, by omega⟩
    · exfalso
      have nf := nonfund_ge nb hnb _ lb neb (fun e => fb (.inl e)) (fun e => fb (.inr e))
      by_cases hnb1 : nb = 1
      · subst hnb1
        have h4 := nonfund_ge_A1 _ lb neb (fun e => fb (.inl e))
        have e := key_ineq (c := 4) (by omega) Pb hub
        have : 1 * 4 * (na + 1) ≤ mulH h * 4 * (na + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
        omega
      · have e := key_ineq (c := nb - 1) nf.2 Pb hub
        have : 1 * (nb - 1) * 14 ≤ mulH h * (nb - 1) * (na + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        omega
  · exfalso
    have nf := nonfund_ge na (by omega) _ la nea (fun e => fa (.inl e)) (fun e => fa (.inr e))
    have e1 := key_ineq (c := na - 1) nf.2 Pa hua
    have hDb : (A nb).dim (wAt h b) ≤ 4 := by
      refine Classical.byContradiction fun hD => ?_
      have : 1 * (na - 1) * 5 ≤ mulH h * (na - 1) * (A nb).dim (wAt h b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
      omega
    have e2 := key_ineq (c := 1) (by omega) Pb hub
    have : 1 * 1 * (A na).dim (wAt h a) ≤ mulH h * 1 * (A na).dim (wAt h a) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    have : 13 * 14 ≤ na * (na + 1) := Nat.mul_le_mul hna (by omega)
    have := nf.1
    omega

/-! ## [BT] Table 3 between `SU` factors -/

theorem btPairOK_fund {na nb : Nat} {wa wb : List Nat} (hwa : IsFund na wa) (hwb : IsFund nb wb)
    (h1 : na + 1 ≤ 2 * (nb + 1)) (h2 : nb + 1 ≤ 2 * (na + 1)) :
    btPairOK (.A na) wa (.A nb) wb false = true := by
  have ra : Role.suF (na + 1) ∈ roles (.A na) wa := by
    simp only [roles, List.mem_append]
    left; left; left; left
    rcases hwa with rfl | rfl <;> simp [fw]
  have rb : Role.suF (nb + 1) ∈ roles (.A nb) wb := by
    simp only [roles, List.mem_append]
    left; left; left; left
    rcases hwb with rfl | rfl <;> simp [fw]
  unfold btPairOK
  rw [List.any_eq_true]
  refine ⟨_, ra, ?_⟩
  rw [List.any_eq_true]
  refine ⟨_, rb, ?_⟩
  simp [btFull, h1, h2]

theorem tabOf_A (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 12) : ∃ t, tabOf (.A n) = some t := by
  match n, h1, h2 with
  | 1, _, _ => exact ⟨_, rfl⟩
  | 2, _, _ => exact ⟨_, rfl⟩
  | 3, _, _ => exact ⟨_, rfl⟩
  | 4, _, _ => exact ⟨_, rfl⟩
  | 5, _, _ => exact ⟨_, rfl⟩
  | 6, _, _ => exact ⟨_, rfl⟩
  | 7, _, _ => exact ⟨_, rfl⟩
  | 8, _, _ => exact ⟨_, rfl⟩
  | 9, _, _ => exact ⟨_, rfl⟩
  | 10, _, _ => exact ⟨_, rfl⟩
  | 11, _, _ => exact ⟨_, rfl⟩
  | 12, _, _ => exact ⟨_, rfl⟩

end

theorem gaugeOf_length (fs : List Factor) : (gaugeOf fs).length = fs.length := by
  simp [gaugeOf]

/-- **[BT] Table 3 for `SU × SU`, all ranks.** In a conformal content (any other factors being
well formed), a hyper charged under exactly two factors `SU(Nₐ)`, `SU(N_b)` is a 2-gon of
[BT] Table 3. For `max(Nₐ, N_b) ≥ 14` it is a full bifundamental with `N/2 ≤ N' ≤ 2N`. -/
theorem su_multi_charged_pair (fs : List Factor) (c : List SHyper)
    (hwf : ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b))
    (hc : Conformal (gaugeOf fs) c) {h : SHyper} (hh : h ∈ c) (hv : Valid (gaugeOf fs) h)
    {a b na nb : Nat} (ha : a < fs.length) (hb : b < fs.length) (hab : a ≠ b)
    (hfa : fs.getD a .G2 = .A na) (hfb : fs.getD b .G2 = .A nb) (hna : 1 ≤ na) (hnb : 1 ≤ nb)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hrest : ∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) :
    btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true := by
  have ga : fac (gaugeOf fs) a = A na := by rw [fac_gaugeOf fs ha, hfa]; rfl
  have gb : fac (gaugeOf fs) b = A nb := by rw [fac_gaugeOf fs hb, hfb]; rfl
  have hl := gaugeOf_length fs
  by_cases hsmall : na ≤ 12 ∧ nb ≤ 12
  · obtain ⟨ta, hta⟩ := tabOf_A na hna hsmall.1
    obtain ⟨tb, htb⟩ := tabOf_A nb hnb hsmall.2
    exact multi_fixed_pair fs c hwf hc hh hv ha hb hab (hfa ▸ hta) (hfb ▸ htb) hnta hntb hrest
  rw [hfa, hfb]
  by_cases hla : 13 ≤ na
  · obtain ⟨fa, fb, hf, h1, h2⟩ := su_pair_large hwf hc hh hv (hl ▸ ha) (hl ▸ hb) hab ga gb
      hla hnb hnta hntb
    rw [hf]; exact btPairOK_fund fa fb h1 h2
  · obtain ⟨fb, fa, hf, h1, h2⟩ := su_pair_large hwf hc hh hv (hl ▸ hb) (hl ▸ ha) (Ne.symm hab)
      gb ga (by omega) hna hntb hnta
    rw [hf]; exact btPairOK_fund fa fb h2 h1

/-! ## Three charged `SU` factors -/

section
variable {gs : List SimpleData} {c : List SHyper}

theorem su_triple_ineq (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b d na nb nd : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hd : d < gs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hfa : fac gs a = A na) (hfb : fac gs b = A nb) (hfd : fac gs d = A nd) (hna : 1 ≤ na)
    (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b) (hntd : ¬ TrivAt gs h d) :
    (nb + 1) * (nd + 1) ≤ 4 * (na + 1) := by
  have P := triple_bound hwf hc hh hv ha hb hd hab had hbd
  rw [hfa, hfb, hfd, su_target hfa hna] at P
  have Ia := (dim_ind_ge na _ (su_len hv ha hfa) (su_ne hfa hnta)).2
  have Db := (dim_ind_ge nb _ (su_len hv hb hfb) (su_ne hfb hntb)).1
  have Dd := (dim_ind_ge nd _ (su_len hv hd hfd) (su_ne hfd hntd)).1
  have e := key_ineq (c := 1) (by omega) P (uA_pos na hna)
  have : 1 * 1 * ((A nb).dim (wAt h b) * (A nd).dim (wAt h d)) ≤
      mulH h * 1 * ((A nb).dim (wAt h b) * (A nd).dim (wAt h d)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (one_le_mulH h))
  have := Nat.mul_le_mul Db Dd
  omega

/-- Three `SU` factors sharing a hyper are all `SU(N)` with `N ≤ 4`. -/
theorem su_triple_small (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b d na nb nd : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hd : d < gs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hfa : fac gs a = A na) (hfb : fac gs b = A nb) (hfd : fac gs d = A nd) (hna : 1 ≤ na)
    (hnb : 1 ≤ nb) (hnd : 1 ≤ nd)
    (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b) (hntd : ¬ TrivAt gs h d) :
    na ≤ 3 ∧ nb ≤ 3 ∧ nd ≤ 3 := by
  have Ea := su_triple_ineq hwf hc hh hv ha hb hd hab had hbd hfa hfb hfd hna hnta hntb hntd
  have Eb := su_triple_ineq hwf hc hh hv hb ha hd (Ne.symm hab) hbd had hfb hfa hfd hnb hntb hnta
    hntd
  have Ed := su_triple_ineq hwf hc hh hv hd ha hb (Ne.symm had) (Ne.symm hbd) hab hfd hfa hfb hnd
    hntd hnta hntb
  -- `Ea : Nb Nd ≤ 4 Na`, `Eb : Na Nd ≤ 4 Nb`, `Ed : Na Nb ≤ 4 Nd`
  have xd := cross_bound (x := na + 1) (y := nb + 1) (z := nd + 1) Ea Eb (by omega)
  have xb := cross_bound (x := na + 1) (y := nd + 1) (z := nb + 1)
    (by rw [Nat.mul_comm (nd + 1)]; exact Ea) Ed (by omega)
  have xa := cross_bound (x := nb + 1) (y := nd + 1) (z := na + 1)
    (by rw [Nat.mul_comm (nd + 1)]; exact Eb) (by simpa only [Nat.mul_comm] using Ed) (by omega)
  omega

end

/-- **[BT] Table 4 for `SU` factors, all ranks.** A hyper charged under three `SU` factors is
the `SU(2)³` trifundamental (half, or full = two halves). -/
theorem su_multi_charged_triple (fs : List Factor) (c : List SHyper)
    (hwf : ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b))
    (hc : Conformal (gaugeOf fs) c) {h : SHyper} (hh : h ∈ c) (hv : Valid (gaugeOf fs) h)
    {a b d na nb nd : Nat} (ha : a < fs.length) (hb : b < fs.length) (hd : d < fs.length)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hfa : fs.getD a .G2 = .A na) (hfb : fs.getD b .G2 = .A nb) (hfd : fs.getD d .G2 = .A nd)
    (hna : 1 ≤ na) (hnb : 1 ≤ nb) (hnd : 1 ≤ nd)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) (fs.getD d .G2) (wAt h d)
      h.half = true := by
  have hl := gaugeOf_length fs
  have ga : fac (gaugeOf fs) a = A na := by rw [fac_gaugeOf fs ha, hfa]; rfl
  have gb : fac (gaugeOf fs) b = A nb := by rw [fac_gaugeOf fs hb, hfb]; rfl
  have gd : fac (gaugeOf fs) d = A nd := by rw [fac_gaugeOf fs hd, hfd]; rfl
  obtain ⟨s1, s2, s3⟩ := su_triple_small hwf hc hh hv (hl ▸ ha) (hl ▸ hb) (hl ▸ hd) hab had hbd
    ga gb gd hna hnb hnd hnta hntb hntd
  obtain ⟨ta, hta⟩ := tabOf_A na hna (by omega)
  obtain ⟨tb, htb⟩ := tabOf_A nb hnb (by omega)
  obtain ⟨td, htd⟩ := tabOf_A nd hnd (by omega)
  exact multi_fixed_triple fs c hwf hc hh hv ha hb hd hab had hbd (hfa ▸ hta) (hfb ▸ htb)
    (hfd ▸ htd) hnta hntb hntd

/-! ## No 4-gons -/

section
variable {gs : List SimpleData} {c : List SHyper}

theorem mem_charged {h : SHyper} {x : Nat} :
    x ∈ charged gs h ↔ x < gs.length ∧ ¬ TrivAt gs h x := by
  simp [charged]

theorem nodup_charged (h : SHyper) : (charged gs h).Nodup :=
  List.nodup_range.filter _

theorem ssum_ite_eq_length (p : Nat → Bool) :
    ∀ n, ssum n (fun x => if p x = true then 1 else 0) = ((List.range n).filter p).length
  | 0 => rfl
  | n + 1 => by
      rw [ssum_succ, ssum_ite_eq_length p n, List.range_succ, List.filter_append,
        List.length_append]
      cases hp : p n <;> simp [hp]

/-- The arithmetic of four charged factors: `m·N_y N_z N_t ≤ 4 N_x` and the same with `x`, `y`
exchanged force `m = 1` and `N_z = N_t = 2`. -/
theorem four_arith {m x y z t : Nat} (hm : 1 ≤ m) (hx : 2 ≤ x) (hz : 2 ≤ z)
    (ht : 2 ≤ t) (h1 : m * (y * (z * t)) ≤ 4 * x) (h2 : m * (x * (z * t)) ≤ 4 * y) :
    m = 1 ∧ z = 2 ∧ t = 2 := by
  have hp : 4 ≤ z * t := Nat.mul_le_mul hz ht
  have e1 : m * (y * (z * t)) = y * (m * (z * t)) := Nat.mul_left_comm _ _ _
  have e2 : m * (x * (z * t)) = x * (m * (z * t)) := Nat.mul_left_comm _ _ _
  have hmp : m * (z * t) ≤ 4 := by
    refine Classical.byContradiction fun hc => ?_
    have a1 : y * 5 ≤ y * (m * (z * t)) := Nat.mul_le_mul_left y (by omega)
    have a2 : x * 5 ≤ x * (m * (z * t)) := Nat.mul_le_mul_left x (by omega)
    omega
  have : 1 * (z * t) ≤ m * (z * t) := Nat.mul_le_mul_right _ hm
  have hm1 : m = 1 := by
    refine Classical.byContradiction fun hc => ?_
    have : 2 * (z * t) ≤ m * (z * t) := Nat.mul_le_mul_right _ (by omega)
    omega
  subst hm1
  have hz2 : z = 2 := by
    refine Classical.byContradiction fun hc => ?_
    have : 3 * 2 ≤ z * t := Nat.mul_le_mul (by omega) ht
    omega
  subst hz2
  omega

/-- Product inequality at an `SU` node `x` with three charged `SU` partners. -/
theorem su_quad_ineq (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {x y z t nx ny nz nt : Nat}
    (hx : x < gs.length) (hy : y < gs.length) (hz : z < gs.length) (ht : t < gs.length)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    (hfx : fac gs x = A nx) (hfy : fac gs y = A ny) (hfz : fac gs z = A nz)
    (hft : fac gs t = A nt) (hnx : 1 ≤ nx) (hntx : ¬ TrivAt gs h x)
    (hnty : ¬ TrivAt gs h y) (hntz : ¬ TrivAt gs h z) (hntt : ¬ TrivAt gs h t) :
    mulH h * (A nx).ind (wAt h x) *
        ((A ny).dim (wAt h y) * ((A nz).dim (wAt h z) * (A nt).dim (wAt h t))) ≤
      4 * (nx + 1) * uA nx ∧
    mulH h * ((ny + 1) * ((nz + 1) * (nt + 1))) ≤ 4 * (nx + 1) := by
  have P := prod_bound hwf hc hh hv hx [y, z, t] (by simp [hyz, hyt, hzt])
    (by intro b hb; simp at hb; rcases hb with rfl | rfl | rfl <;> assumption)
    (by simp [hxy, hxz, hxt])
  simp only [List.map_cons, List.map_nil, lprod, Nat.mul_one] at P
  rw [hfx, hfy, hfz, hft, su_target hfx hnx] at P
  refine ⟨P, ?_⟩
  have Ix : 1 * uA nx ≤ (A nx).ind (wAt h x) := by
    rw [Nat.one_mul]; exact (dim_ind_ge nx _ (su_len hv hx hfx) (su_ne hfx hntx)).2
  have e := key_ineq Ix P (uA_pos nx hnx)
  have Dy := (dim_ind_ge ny _ (su_len hv hy hfy) (su_ne hfy hnty)).1
  have Dz := (dim_ind_ge nz _ (su_len hv hz hfz) (su_ne hfz hntz)).1
  have Dt := (dim_ind_ge nt _ (su_len hv ht hft) (su_ne hft hntt)).1
  have := Nat.mul_le_mul_left (mulH h) (Nat.mul_le_mul Dy (Nat.mul_le_mul Dz Dt))
  rw [Nat.mul_one] at e
  omega

theorem A1_fund_of {w : List Nat} (hlen : w.length = 1) (hne : w ≠ List.replicate 1 0) {K : Nat}
    (hK : 8 ≤ K) (P : 1 * (A 1).ind w * K ≤ 4 * (1 + 1) * uA 1) : w = [1] := by
  refine Classical.byContradiction fun hw => ?_
  have h4 := nonfund_ge_A1 w hlen hne (by rw [fw_A1]; exact hw)
  have := Nat.mul_le_mul h4 hK
  have hu : uA 1 = 6 := by unfold uA; decide
  rw [Nat.one_mul] at P
  omega

/-- **No 4-gons between `SU` factors.** In a conformal content, a hyper whose charged factors
are all `SU` factors is charged under at most three factors. -/
theorem su_no_four_gons (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h)
    (hsu : ∀ a < gs.length, ¬ TrivAt gs h a → ∃ n, 1 ≤ n ∧ fac gs a = A n) :
    (charged gs h).length ≤ 3 := by
  refine Classical.byContradiction fun hlt => ?_
  have hnd := nodup_charged (gs := gs) h
  have hmem : ∀ x, x ∈ charged gs h ↔ x < gs.length ∧ ¬ TrivAt gs h x := fun x => mem_charged
  have hcd : charged gs h = (List.range gs.length).filter fun a => !decide (TrivAt gs h a) := rfl
  generalize hL : charged gs h = L at hlt hnd hmem hcd
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩
  · simp at hlt
  · simp at hlt
  · simp at hlt
  · simp at hlt
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hab, had, hae, har⟩, ⟨hbd, hbe, hbr⟩, ⟨hde, hdr⟩, her, hndr⟩ := hnd
  obtain ⟨ha, hnta⟩ := (hmem a).mp (by simp)
  obtain ⟨hb, hntb⟩ := (hmem b).mp (by simp)
  obtain ⟨hd, hntd⟩ := (hmem d).mp (by simp)
  obtain ⟨he, hnte⟩ := (hmem e).mp (by simp)
  obtain ⟨na, hna, hfa⟩ := hsu a ha hnta
  obtain ⟨nb, hnb, hfb⟩ := hsu b hb hntb
  obtain ⟨nd, hnd, hfd⟩ := hsu d hd hntd
  obtain ⟨ne, hne, hfe⟩ := hsu e he hnte
  have Qa := su_quad_ineq hwf hc hh hv ha hb hd he hab had hae hbd hbe hde hfa hfb hfd hfe hna
    hnta hntb hntd hnte
  have Qb := su_quad_ineq hwf hc hh hv hb ha hd he (Ne.symm hab) hbd hbe had hae hde hfb hfa hfd
    hfe hnb hntb hnta hntd hnte
  have Qd := su_quad_ineq hwf hc hh hv hd he ha hb hde (Ne.symm had) (Ne.symm hbd)
    (Ne.symm hae) (Ne.symm hbe) hab hfd hfe hfa hfb hnd hntd hnte hnta hntb
  have Qe := su_quad_ineq hwf hc hh hv he hd ha hb (Ne.symm hde) (Ne.symm hae) (Ne.symm hbe)
    (Ne.symm had) (Ne.symm hbd) hab hfe hfd hfa hfb hne hnte hntd hnta hntb
  obtain ⟨hm1, hd1, he1⟩ := four_arith (one_le_mulH h) (by omega) (by omega) (by omega)
    Qa.2 Qb.2
  obtain ⟨_, ha1, hb1⟩ := four_arith (one_le_mulH h) (by omega) (by omega) (by omega)
    Qd.2 Qe.2
  obtain rfl : na = 1 := by omega
  obtain rfl : nb = 1 := by omega
  obtain rfl : nd = 1 := by omega
  obtain rfl : ne = 1 := by omega
  have D2 : ∀ x, x < gs.length → fac gs x = A 1 → ¬ TrivAt gs h x → 2 ≤ (A 1).dim (wAt h x) :=
    fun x hx hfx hnt => (dim_ind_ge 1 _ (su_len hv hx hfx) (su_ne hfx hnt)).1
  have K8 : ∀ p q r : Nat, 2 ≤ p → 2 ≤ q → 2 ≤ r → 8 ≤ p * (q * r) :=
    fun p q r h1 h2 h3 => Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  rw [hm1] at Qa Qb Qd Qe
  have wa := A1_fund_of (su_len hv ha hfa) (su_ne hfa hnta)
    (K8 _ _ _ (D2 b hb hfb hntb) (D2 d hd hfd hntd) (D2 e he hfe hnte)) Qa.1
  have wb := A1_fund_of (su_len hv hb hfb) (su_ne hfb hntb)
    (K8 _ _ _ (D2 a ha hfa hnta) (D2 d hd hfd hntd) (D2 e he hfe hnte)) Qb.1
  have wd := A1_fund_of (su_len hv hd hfd) (su_ne hfd hntd)
    (K8 _ _ _ (D2 e he hfe hnte) (D2 a ha hfa hnta) (D2 b hb hfb hntb)) Qd.1
  have we := A1_fund_of (su_len hv he hfe) (su_ne hfe hnte)
    (K8 _ _ _ (D2 d hd hfd hntd) (D2 a ha hfa hnta) (D2 b hb hfb hntb)) Qe.1
  cases rest with
  | cons f rest' =>
    -- a fifth charged factor violates the bound at `a`
    obtain ⟨hf, hntf⟩ := (hmem f).mp (by simp)
    obtain ⟨nf, hnf, hff⟩ := hsu f hf hntf
    have Df := (dim_ind_ge nf _ (su_len hv hf hff) (su_ne hff hntf)).1
    simp only [List.mem_cons, not_or] at har hbr hdr her
    have P := prod_bound hwf hc hh hv ha [b, d, e, f]
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or]
          exact ⟨⟨hbd, hbe, hbr.1, not_false⟩, ⟨hde, hdr.1, not_false⟩, ⟨her.1, not_false⟩,
            not_false, List.nodup_nil⟩)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by simp [hab, had, hae, har.1])
    simp only [List.map_cons, List.map_nil, lprod, Nat.mul_one] at P
    rw [hfa, hfb, hfd, hfe, hff, su_target hfa (by omega), hm1, wa] at P
    have hu : (A 1).ind [1] = uA 1 := rfl
    rw [hu, Nat.one_mul] at P
    have K16 : 16 ≤ (A 1).dim (wAt h b) * ((A 1).dim (wAt h d) *
        ((A 1).dim (wAt h e) * (A nf).dim (wAt h f))) :=
      Nat.mul_le_mul (D2 b hb hfb hntb) (Nat.mul_le_mul (D2 d hd hfd hntd)
        (Nat.mul_le_mul (D2 e he hfe hnte) (show 2 ≤ (A nf).dim (wAt h f) by omega)))
    have := Nat.mul_le_mul_left (uA 1) K16
    have := uA_pos 1 (by omega)
    omega
  | nil =>
    -- exactly four `SU(2)` fundamentals: `(2,2,2,2)` is real
    have hhalf : h.half = true := by
      rcases mulH_cases h with ⟨e1, _⟩ | ⟨_, e2⟩
      · exact e1
      · omega
    have hodd := (hv.2.2.2 hhalf).2
    unfold numPseudo at hodd
    rw [ssum_ite_eq_length (fun x => (fac gs x).pseudoreal (wAt h x))] at hodd
    have hf : (List.range gs.length).filter (fun x => (fac gs x).pseudoreal (wAt h x)) =
        [a, b, d, e] := by
      rw [hcd]
      apply List.filter_congr
      intro x hx
      by_cases ht : TrivAt gs h x
      · have ht' := ht; unfold TrivAt at ht'; rw [ht', pseudoreal_zeroW]; simp [ht]
      · have hxm : x ∈ [a, b, d, e] := by
          rw [← hL]; exact mem_charged.mpr ⟨List.mem_range.mp hx, ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm
        have hpr : (fac gs x).pseudoreal (wAt h x) = true := by
          rcases hxm with rfl | rfl | rfl | rfl
          · rw [hfa, wa]; decide
          · rw [hfb, wb]; decide
          · rw [hfd, wd]; decide
          · rw [hfe, we]; decide
        rw [hpr]; simp [ht]
    rw [hf] at hodd
    simp at hodd

end

end Semisimple
end N2
