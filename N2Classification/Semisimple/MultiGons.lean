import N2Classification.Semisimple.MultiPair

/-!
# 3-gons and 4-gons at arbitrary rank ([BT] Table 4, no 4-gons)

The key inequality is `T ≤ 4·dim·ind` for every `R` with `2·ind R ≤ T` (`entry_facts`). With the
basic bound for a hyper charged under `a` and other factors `S`,
`(1|2)·indₐ · ∏_{b∈S} dim_b ≤ Tₐ` (`multi_bound`), it gives `∏_{b∈S} dim_b ≤ 4·dimₐ`.

* **3-gons**: `d_b d_c ≤ 4 dₐ` and `dₐ d_c ≤ 4 d_b` give `d_c² ≤ 16`, so every charged factor has
  `dim ≤ 4`, hence is of fixed rank (large factors have `dim ≥ 14`), and `multi_fixed_triple`
  applies (`multi_charged_triple'`).
* **4-gons**: for four charged factors `x, y, z, w`, the bounds at `z` and `w` give
  `(dₓ d_y)² ≤ 16`, so all four have `dim = 2` (and are pseudoreal, `T = 8·ind`). A fifth charged
  factor would give `16·ind ≤ T = 8·ind`; with exactly four, `8·(1|2)·ind ≤ 8·ind` forces a
  half-hyper, whose four pseudoreal factors contradict the parity in `Valid`
  (`no_four_gons'`).
-/

namespace N2
namespace Semisimple

theorem fprod_ge_list_mg {f : Nat → Nat} : ∀ {n : Nat}, (∀ b < n, 1 ≤ f b) → ∀ (S : List Nat),
    S.Nodup → (∀ x ∈ S, x < n) → lprod (S.map f) ≤ fprod n f
  | 0, _, [], _, _ => Nat.le_refl _
  | 0, _, x :: _, _, hS => absurd (hS x (by simp)) (by omega)
  | n + 1, h1, S, hnd, hS => by
    rw [fprod_succ]
    by_cases hn : n ∈ S
    · have hp := List.perm_cons_erase hn
      rw [lprod_perm (hp.map f)]
      simp only [List.map_cons, lprod]
      have ih := fprod_ge_list_mg (n := n) (fun b hb => h1 b (by omega)) (S.erase n) (hnd.erase n)
        (fun x hx => by
          have := (List.Nodup.mem_erase_iff hnd).mp hx
          have := hS x this.2; omega)
      rw [Nat.mul_comm (f n)]; exact Nat.mul_le_mul_right _ ih
    · have ih := fprod_ge_list_mg (n := n) (fun b hb => h1 b (by omega)) S hnd (fun x hx => by
        have := hS x hx; have : x ≠ n := fun e => hn (e ▸ hx); omega)
      calc lprod (S.map f) ≤ fprod n f := ih
        _ = fprod n f * 1 := (Nat.mul_one _).symm
        _ ≤ fprod n f * f n := Nat.mul_le_mul_left _ (h1 n (by omega))

/-- The basic inequality with any list `S` of other factors. -/
theorem multi_bound {gs : List SimpleData} {c : List SHyper}
    (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c) {h : SHyper} (hh : h ∈ c)
    (hv : Valid gs h) {a : Nat} (ha : a < gs.length) (S : List Nat) (hnd : S.Nodup)
    (hS : ∀ x ∈ S, x < gs.length) (haS : a ∉ S) :
    mulH h * (fac gs a).ind (wAt h a) * lprod (S.map fun b => (fac gs b).dim (wAt h b)) ≤
      targetAt gs a := by
  have h1 := fprod_ge_list_mg (dims_pos hwf hv a) S hnd hS
  have e : S.map (fun b => if b = a then 1 else (fac gs b).dim (wAt h b)) =
      S.map fun b => (fac gs b).dim (wAt h b) :=
    List.map_congr_left (fun b hb => by rw [if_neg (fun (e : b = a) => haS (e ▸ hb))])
  rw [e] at h1
  exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (contribAt_le_target hc hh ha)

theorem mulH_pos (h : SHyper) : 1 ≤ mulH h := by unfold mulH; split <;> omega

/-! ## Arithmetic -/

theorem le4_of (x y z : Nat) (hx : 0 < x) (hy : 0 < y) (h1 : y * z ≤ 4 * x)
    (h2 : x * z ≤ 4 * y) : z ≤ 4 := by
  have hm := Nat.mul_le_mul h1 h2
  have e1 : y * z * (x * z) = z * z * (x * y) := by grind
  have e2 : 4 * x * (4 * y) = 16 * (x * y) := by grind
  rw [e1, e2] at hm
  have hzz := Nat.le_of_mul_le_mul_right hm (Nat.mul_pos hx hy)
  refine Classical.byContradiction fun hz => ?_
  have := Nat.mul_le_mul (show 5 ≤ z by omega) (show 5 ≤ z by omega)
  omega

theorem eq2_of (x y z w : Nat) (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hw : 2 ≤ w)
    (h1 : x * (y * (w * 1)) ≤ 4 * z) (h2 : x * (y * (z * 1)) ≤ 4 * w) : x = 2 := by
  have hm := Nat.mul_le_mul h1 h2
  have e1 : x * (y * (w * 1)) * (x * (y * (z * 1))) = (x * y) * (x * y) * (z * w) := by grind
  have e2 : 4 * z * (4 * w) = 16 * (z * w) := by grind
  rw [e1, e2] at hm
  have hP := Nat.le_of_mul_le_mul_right hm (Nat.mul_pos (by omega) (by omega))
  have hP4 : x * y ≤ 4 := by
    refine Classical.byContradiction fun hp => ?_
    have := Nat.mul_le_mul (show 5 ≤ x * y by omega) (show 5 ≤ x * y by omega)
    omega
  have : x * 2 ≤ x * y := Nat.mul_le_mul_left _ hy
  omega

theorem lsum_ind_filter (p : Nat → Bool) (f : Nat → Nat) :
    ∀ l : List Nat, (∀ a ∈ l, f a = if p a then 1 else 0) → lsum (l.map f) = (l.filter p).length
  | [], _ => rfl
  | a :: l, h => by
    have ih := lsum_ind_filter p f l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, lsum, List.filter_cons]
    rw [h a List.mem_cons_self, ih]
    cases p a <;> simp; omega

theorem nodup3 {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : [x, y, z].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hxy, hxz], List.nodup_cons.mpr ⟨by simp [hyz],
    List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩⟩

theorem nodup4 {x y z w : Nat} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : [x, y, z, w].Nodup :=
  List.nodup_cons.mpr ⟨by simp [hxy, hxz, hxw], nodup3 hyz hyw hzw⟩

theorem lt3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : ∀ t ∈ [x, y, z], t < n := by
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

theorem lt4 {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) (hw : w < n) :
    ∀ t ∈ [x, y, z, w], t < n := by
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> assumption

theorem nmem3 {a x y z : Nat} (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z) : a ∉ [x, y, z] := by
  simp [hx, hy, hz]

theorem nmem4 {a x y z w : Nat} (hx : a ≠ x) (hy : a ≠ y) (hz : a ≠ z) (hw : a ≠ w) :
    a ∉ [x, y, z, w] := by
  simp [hx, hy, hz, hw]

/-! ## Facts at a charged factor -/

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

theorem charged_facts {h : SHyper} (hh : h ∈ c) {x y : Nat} (hx : x < fs.length)
    (hy : y < fs.length) (hxy : x ≠ y) (hntx : ¬ TrivAt (gaugeOf fs) h x)
    (hnty : ¬ TrivAt (gaugeOf fs) h y) :
    0 < (fac (gaugeOf fs) x).ind (wAt h x) ∧
    (fac (gaugeOf fs) x).target ≤
      4 * (fac (gaugeOf fs) x).dim (wAt h x) * (fac (gaugeOf fs) x).ind (wAt h x) ∧
    2 ≤ (fac (gaugeOf fs) x).dim (wAt h x) ∧
    ((fac (gaugeOf fs) x).dim (wAt h x) ≤ 13 → ∃ t, tabOf (fs.getD x .G2) = some t) ∧
    ((fac (gaugeOf fs) x).dim (wAt h x) = 2 →
      (fac (gaugeOf fs) x).pseudoreal (wAt h x) = true) := by
  have hl := len_gaugeOf fs
  have hwf := hwf_of hfs
  have hfd := hfd_of hfs
  have hvh := hv h hh
  have hx' : x < (gaugeOf fs).length := hl ▸ hx
  have hy' : y < (gaugeOf fs).length := hl ▸ hy
  have t := two_ind_le hwf hc hh hvh hx' hy' hxy (hfd y hy') hnty
  have la := hvh.2.1 x hx'
  rw [targetAt] at t
  unfold TrivAt at hntx
  rw [fac_gaugeOf fs hx] at t la hntx ⊢
  obtain ⟨k1, k2, k3, k4, k5⟩ := entry_facts (prof_at hfs hx) la hntx t
  refine ⟨?_, k2, k3, k4, k5⟩
  rcases Nat.eq_zero_or_pos ((fs.getD x .G2).data.ind (wAt h x)) with e | e
  · rw [e, Nat.mul_zero] at k2; omega
  · exact e

/-- **[BT] Table 4 (3-gons), arbitrary rank.** -/
theorem multi_charged_triple' {h : SHyper} (hh : h ∈ c) {a b d : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hd : d < fs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) (fs.getD d .G2) (wAt h d)
      h.half = true := by
  have hl := len_gaugeOf fs
  have hwf := hwf_of hfs
  have hvh := hv h hh
  have ha' : a < (gaugeOf fs).length := hl ▸ ha
  have hb' : b < (gaugeOf fs).length := hl ▸ hb
  have hd' : d < (gaugeOf fs).length := hl ▸ hd
  obtain ⟨ia, Ta, _, tA, _⟩ := charged_facts hfs hv hc hh ha hb hab hnta hntb
  obtain ⟨ib, Tb, _, tB, _⟩ := charged_facts hfs hv hc hh hb ha (Ne.symm hab) hntb hnta
  obtain ⟨id, Td, _, tD, _⟩ := charged_facts hfs hv hc hh hd ha (Ne.symm had) hntd hnta
  have Ba := triple_bound hwf hc hh hvh ha' hb' hd' hab had hbd
  have Bb := triple_bound hwf hc hh hvh hb' ha' hd' (Ne.symm hab) hbd had
  have Bd := triple_bound hwf hc hh hvh hd' ha' hb' (Ne.symm had) (Ne.symm hbd) hab
  rw [targetAt] at Ba Bb Bd
  have ra := le_of_scaled (mulH_pos h) ia Ba Ta
  have rb := le_of_scaled (mulH_pos h) ib Bb Tb
  have rd := le_of_scaled (mulH_pos h) id Bd Td
  generalize (fac (gaugeOf fs) a).dim (wAt h a) = Da at *
  generalize (fac (gaugeOf fs) b).dim (wAt h b) = Db at *
  generalize (fac (gaugeOf fs) d).dim (wAt h d) = Dd at *
  have hDd := le4_of Da Db Dd (by omega) (by omega) ra rb
  have hDa := le4_of Db Dd Da (by omega) (by omega) (by rw [Nat.mul_comm]; exact rb)
    (by rw [Nat.mul_comm]; exact rd)
  have hDb := le4_of Da Dd Db (by omega) (by omega) (by rw [Nat.mul_comm]; exact ra) rd
  obtain ⟨ta, hta⟩ := tA (by omega)
  obtain ⟨tb, htb⟩ := tB (by omega)
  obtain ⟨td, htd⟩ := tD (by omega)
  exact multi_fixed_triple fs c hwf hc hh hvh ha hb hd hab had hbd hta htb htd hnta hntb hntd

/-- Four distinct charged factors all carry a two-dimensional representation. -/
theorem dim_two_of_four {h : SHyper} (hh : h ∈ c) {x y z w : Nat} (hx : x < fs.length)
    (hy : y < fs.length) (hz : z < fs.length) (hw : w < fs.length) (hxy : x ≠ y) (hxz : x ≠ z)
    (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hntx : ¬ TrivAt (gaugeOf fs) h x) (hnty : ¬ TrivAt (gaugeOf fs) h y)
    (hntz : ¬ TrivAt (gaugeOf fs) h z) (hntw : ¬ TrivAt (gaugeOf fs) h w) :
    (fac (gaugeOf fs) x).dim (wAt h x) = 2 := by
  have hl := len_gaugeOf fs
  have hwf := hwf_of hfs
  have hvh := hv h hh
  obtain ⟨_, _, dx, _, _⟩ := charged_facts hfs hv hc hh hx hy hxy hntx hnty
  obtain ⟨_, _, dy, _, _⟩ := charged_facts hfs hv hc hh hy hx (Ne.symm hxy) hnty hntx
  obtain ⟨iz, Tz, dz, _, _⟩ := charged_facts hfs hv hc hh hz hx (Ne.symm hxz) hntz hntx
  obtain ⟨iw, Tw, dw, _, _⟩ := charged_facts hfs hv hc hh hw hx (Ne.symm hxw) hntw hntx
  have hx' : x < (gaugeOf fs).length := hl ▸ hx
  have hy' : y < (gaugeOf fs).length := hl ▸ hy
  have hz' : z < (gaugeOf fs).length := hl ▸ hz
  have hw' : w < (gaugeOf fs).length := hl ▸ hw
  have Bz := multi_bound hwf hc hh hvh hz' [x, y, w] (nodup3 hxy hxw hyw)
    (lt3 hx' hy' hw') (nmem3 (Ne.symm hxz) (Ne.symm hyz) hzw)
  have Bw := multi_bound hwf hc hh hvh hw' [x, y, z] (nodup3 hxy hxz hyz)
    (lt3 hx' hy' hz') (nmem3 (Ne.symm hxw) (Ne.symm hyw) (Ne.symm hzw))
  simp only [List.map_cons, List.map_nil, lprod, targetAt] at Bz Bw
  have rz := le_of_scaled (mulH_pos h) iz Bz Tz
  have rw' := le_of_scaled (mulH_pos h) iw Bw Tw
  exact eq2_of _ _ _ _ dx dy dz dw rz rw'

/-- **No 4-gons** ([BT] §3.2). -/
theorem no_four_gons' {h : SHyper} (hh : h ∈ c) : (charged (gaugeOf fs) h).length ≤ 3 := by
  have hl := len_gaugeOf fs
  have hwf := hwf_of hfs
  have hvh := hv h hh
  refine Classical.byContradiction fun hlen => ?_
  have hnd : (charged (gaugeOf fs) h).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hmem : ∀ x, x ∈ charged (gaugeOf fs) h ↔ x < fs.length ∧ ¬ TrivAt (gaugeOf fs) h x := by
    intro x; simp [charged, hl]
  have hnum : numPseudo (gaugeOf fs) h =
      lsum ((List.range (gaugeOf fs).length).map
        fun a => if (fac (gaugeOf fs) a).pseudoreal (wAt h a) then 1 else 0) := rfl
  have hch : charged (gaugeOf fs) h =
      (List.range (gaugeOf fs).length).filter fun a => !decide (TrivAt (gaugeOf fs) h a) := rfl
  generalize hL : charged (gaugeOf fs) h = l at hlen hnd hmem hch
  -- facts at the charged factors
  have D2 : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, ∀ w ∈ l, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w →
      z ≠ w → (fac (gaugeOf fs) x).dim (wAt h x) = 2 := by
    intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
    rw [hmem] at hx hy hz hw
    exact dim_two_of_four hfs hv hc hh hx.1 hy.1 hz.1 hw.1 hxy hxz hxw hyz hyw hzw hx.2 hy.2
      hz.2 hw.2
  have FX : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → _ := fun x hx y hy hxy =>
    charged_facts hfs hv hc hh ((hmem x).mp hx).1 ((hmem y).mp hy).1 hxy ((hmem x).mp hx).2
      ((hmem y).mp hy).2
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨n01, n02, n03, n0r⟩, ⟨n12, n13, n1r⟩, ⟨n23, n2r⟩, ⟨n3r, hndr⟩⟩ := hnd
  have m0 : x0 ∈ x0 :: x1 :: x2 :: x3 :: rest := by simp
  have m1 : x1 ∈ x0 :: x1 :: x2 :: x3 :: rest := by simp
  have m2 : x2 ∈ x0 :: x1 :: x2 :: x3 :: rest := by simp
  have m3 : x3 ∈ x0 :: x1 :: x2 :: x3 :: rest := by simp
  have d0 := D2 _ m0 _ m1 _ m2 _ m3 n01 n02 n03 n12 n13 n23
  have d1 := D2 _ m1 _ m0 _ m2 _ m3 (Ne.symm n01) n12 n13 n02 n03 n23
  have d2 := D2 _ m2 _ m0 _ m1 _ m3 (Ne.symm n02) (Ne.symm n12) n23 n01 n03 n13
  have d3 := D2 _ m3 _ m0 _ m1 _ m2 (Ne.symm n03) (Ne.symm n13) (Ne.symm n23) n01 n02 n12
  obtain ⟨i0, T0, _, _, _⟩ := FX _ m0 _ m1 n01
  rw [d0] at T0
  have h0 := (hmem x0).mp m0
  have h1' := (hmem x1).mp m1
  have h2' := (hmem x2).mp m2
  have h3' := (hmem x3).mp m3
  cases rest with
  | cons x4 rest =>
    -- a fifth charged factor
    have m4 : x4 ∈ x0 :: x1 :: x2 :: x3 :: x4 :: rest := by simp
    have n04 : x0 ≠ x4 := fun e => n0r (by simp [e])
    have n14 : x1 ≠ x4 := fun e => n1r (by simp [e])
    have n24 : x2 ≠ x4 := fun e => n2r (by simp [e])
    have n34 : x3 ≠ x4 := fun e => n3r (by simp [e])
    have d4 := D2 _ m4 _ m1 _ m2 _ m3 (Ne.symm n14) (Ne.symm n24) (Ne.symm n34) n12 n13 n23
    have h4' := (hmem x4).mp m4
    have B := multi_bound hwf hc hh hvh (hl ▸ h0.1) [x1, x2, x3, x4] (nodup4 n12 n13 n14 n23 n24 n34)
      (lt4 (hl ▸ h1'.1) (hl ▸ h2'.1) (hl ▸ h3'.1) (hl ▸ h4'.1)) (nmem4 n01 n02 n03 n04)
    simp only [List.map_cons, List.map_nil, lprod, targetAt, d1, d2, d3, d4] at B
    have := le_of_scaled (mulH_pos h) i0 B T0
    omega
  | nil =>
    have B := multi_bound hwf hc hh hvh (hl ▸ h0.1) [x1, x2, x3] (nodup3 n12 n13 n23)
      (lt3 (hl ▸ h1'.1) (hl ▸ h2'.1) (hl ▸ h3'.1)) (nmem3 n01 n02 n03)
    simp only [List.map_cons, List.map_nil, lprod, targetAt, d1, d2, d3] at B
    -- `(1|2) · ind · 8 ≤ 8 · ind`: a half-hyper
    have hm : mulH h ≤ 1 := by
      have : mulH h * (fac (gaugeOf fs) x0).ind (wAt h x0) * 8 ≤
          1 * (fac (gaugeOf fs) x0).ind (wAt h x0) * 8 := by
        rw [Nat.one_mul]; rw [Nat.mul_comm 4 2] at T0; omega
      have := Nat.le_of_mul_le_mul_right this (by omega)
      exact Nat.le_of_mul_le_mul_right this i0
    have hhalf : h.half = true := by
      unfold mulH at hm; cases hh' : h.half <;> simp [hh'] at hm ⊢
    obtain ⟨_, hodd⟩ := hvh.2.2.2 hhalf
    rw [hnum] at hodd
    rw [lsum_ind_filter (fun a => !decide (TrivAt (gaugeOf fs) h a)) _ _ (fun a ha => by
      by_cases ht : TrivAt (gaugeOf fs) h a
      · have : (fac (gaugeOf fs) a).pseudoreal (wAt h a) = false := by
          unfold TrivAt at ht; rw [ht]; exact pseudoreal_zeroW _
        simp [this, ht]
      · have hm' : a ∈ [x0, x1, x2, x3] := (hmem a).mpr ⟨hl ▸ List.mem_range.mp ha, ht⟩
        have hd2 : (fac (gaugeOf fs) a).dim (wAt h a) = 2 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with rfl | rfl | rfl | rfl <;> assumption
        obtain ⟨y, hy, hay⟩ : ∃ y ∈ [x0, x1, x2, x3], a ≠ y := by
          by_cases e : a = x0
          · exact ⟨x1, by simp, by rw [e]; exact n01⟩
          · exact ⟨x0, by simp, e⟩
        obtain ⟨_, _, _, _, hp⟩ := FX _ hm' _ hy hay
        simp [hp hd2, ht]), ← hch] at hodd
    simp at hodd

end Model

end Semisimple
end N2
