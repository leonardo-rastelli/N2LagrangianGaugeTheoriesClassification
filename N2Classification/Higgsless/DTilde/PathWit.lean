import N2Classification.Higgsless.DTilde.PathMap

/-!
# Path-type mixed `SO(7)`, `M ≥ 3`: a Higgs witness at every length (`dpa_`)

`dpa_wit_long`: a flavor-free realised `D̃_{M+4}` skeleton (`M ≥ 3`) with an `SO(7)` vertex acting
through `8_s` towards a path vertex and through another irrep on another edge has a Higgs witness:
the fork structure (`dpa_fork`, `dpa_end0/M`, `dpa_local`) embeds `tkX tkU6` or `tkX tkU7`
(`dpa_embed`), whose `TkEnd` witness transports (`dpa_tkWit`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section DpaWit
open TreeCtx
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

omit D hfs hff hb hM in
theorem dpa_sEnds {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    ((s.edges.getD (C.ks e) dE).a = C.vx a ∧ (s.edges.getD (C.ks e) dE).b = C.vx b) ∨
    ((s.edges.getD (C.ks e) dE).a = C.vx b ∧ (s.edges.getD (C.ks e) dE).b = C.vx a) := by
  have := C.sE_ends he
  unfold sE at this
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · rcases this with h | h
    · exact Or.inr h
    · exact Or.inl h

omit D hfs hff hb hM in
theorem dpa_vx_ne {a b : Nat} (ha : a < M + 5) (hb' : b < M + 5) (h : a ≠ b) : C.vx a ≠ C.vx b :=
  fun h' => h (C.vx_inj (by rw [dt_m]; exact ha) (by rw [dt_m]; exact hb') h')

omit D hfs hff hb hM in
theorem dpa_ks_ne {e e' : Nat} (he : e < (dtilde M).edges.length)
    (he' : e' < (dtilde M).edges.length) (h : e ≠ e') : C.ks e ≠ C.ks e' :=
  fun h' => h (C.ks_inj e he e' he' h')

include C in
theorem dpa_noSo4 : ∀ E ∈ s.edges, kindAt s E.a ≠ .so4 ∧ kindAt s E.b ≠ .so4 := by
  intro E hE
  have hn := D.ends E hE
  have k : ∀ i < s.nodes.length, kindAt s i ≠ .so4 := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := C.aff_vx_surj hi
    exact dt_no_so4 C D hfs hff hb hM (a := a) (by rw [dt_m] at ha; exact ha)
  exact ⟨k _ hn.1, k _ hn.2⟩

/-- **The witness from the local structure**, any orientation. -/
theorem dpa_wit_of_local {u l1 l2 q z w j1 j2 eq ez ew : Nat}
    (hj1 : j1 < (dtilde M).edges.length) (hj2 : j2 < (dtilde M).edges.length)
    (heq : eq < (dtilde M).edges.length) (hez : ez < (dtilde M).edges.length)
    (hew : ew < (dtilde M).edges.length)
    (E1 : C.Ends j1 u l1) (E2 : C.Ends j2 u l2) (Eq : C.Ends eq u q) (Ez : C.Ends ez q z)
    (Ew : C.Ends ew z w) (hB : C.K u = .fac (.B 3)) (hS : C.Rp eq u = .S)
    (zq : dpaZ C q = 6) (zz : dpaZ C z = 6) (zw : dpaZ C w = 6) (zl1 : dpaZ C l1 = 2)
    (zl2 : dpaZ C l2 = 2)
    (Lu : load s (C.vx u) = C.Cn j1 u + C.Cn j2 u + C.Cn eq u)
    (Lq : load s (C.vx q) = C.Cn eq q + C.Cn ez q)
    (Lz : load s (C.vx z) = C.Cn ez z + C.Cn ew z)
    (Ll1 : load s (C.vx l1) = C.Cn j1 l1) (Ll2 : load s (C.vx l2) = C.Cn j2 l2)
    (hd : z ≠ q ∧ z ≠ u ∧ z ≠ l1 ∧ z ≠ l2 ∧ q ≠ u ∧ q ≠ l1 ∧ q ≠ l2 ∧ u ≠ l1 ∧ u ≠ l2 ∧ l1 ≠ l2)
    (hed : ez ≠ eq ∧ ez ≠ j1 ∧ ez ≠ j2 ∧ eq ≠ j1 ∧ eq ≠ j2 ∧ j1 ≠ j2)
    (hmix : C.Rp j1 u = .V ∨ C.Rp j2 u = .V) (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  have lt := fun {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) =>
    (show a < M + 5 ∧ b < M + 5 by have := Ends.lt C he h; rw [dt_m] at this; exact this)
  obtain ⟨kl1, kl2, kq, kz, rl1, rl2, rq1, rq2, rzz, ru1, ru2, resu, resq, resz, resl1, resl2⟩ :=
    dpa_local C D hfs hff hb hM hj1 hj2 heq hez hew E1 E2 Eq Ez Ew hB hS zq zz zw zl1 zl2
      Lu Lq Lz Ll1 Ll2
  have hRn := dpa_realizes_norm (dpa_fl (C.vx z) (C.vx q) (C.vx u))
    (fun E hE _ => dpa_noSo4 C D hfs hff hb hM E hE) hR
  have vl := fun {a : Nat} (ha : a < M + 5) => C.vx_lt (P := dtilde M) (a := a) (by rw [dt_m]; exact ha)
  have vn := fun {a b : Nat} (ha : a < M + 5) (hb' : b < M + 5) (h : a ≠ b) =>
    dpa_vx_ne C (M := M) ha hb' h
  have kn := fun {e e' : Nat} (he : e < (dtilde M).edges.length) (he' : e' < (dtilde M).edges.length)
    (h : e ≠ e') => dpa_ks_ne C he he' h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hd
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hed
  have Lz' := lt hez Ez; have Lq' := lt heq Eq; have L1 := lt hj1 E1; have L2 := lt hj2 E2
  have eD := fun {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) =>
    (⟨dpa_sEnds C he h, rfl, rfl, C.sE_half he⟩ :
      (((s.edges.getD (C.ks e) dE).a = C.vx a ∧ (s.edges.getD (C.ks e) dE).b = C.vx b) ∨
        ((s.edges.getD (C.ks e) dE).a = C.vx b ∧ (s.edges.getD (C.ks e) dE).b = C.vx a)) ∧
      ade_crep (C.vx a) (s.edges.getD (C.ks e) dE) = C.Rp e a ∧
      ade_crep (C.vx b) (s.edges.getD (C.ks e) dE) = C.Rp e b ∧
      (s.edges.getD (C.ks e) dE).half = true)
  obtain ⟨z1, z2, z3, z4⟩ := eD hez (dpa_ends_symm C Ez)
  obtain ⟨q1, q2, q3, q4⟩ := eD heq (dpa_ends_symm C Eq)
  obtain ⟨a1, a2, a3, a4⟩ := eD hj1 E1
  obtain ⟨b1, b2, b3, b4⟩ := eD hj2 E2
  have hn := fun {la lb : Nat} (ha : la < M + 5) (hb' : lb < M + 5) =>
    (⟨vl Lz'.2, vl Lq'.2, vl Lq'.1, vl ha, vl hb'⟩ : C.vx z < s.nodes.length ∧
      C.vx q < s.nodes.length ∧ C.vx u < s.nodes.length ∧ C.vx la < s.nodes.length ∧
      C.vx lb < s.nodes.length)
  rw [rzz] at z2; rw [rq2] at z3; rw [rq1] at q2; rw [hS] at q3; rw [rl1] at a3; rw [rl2] at b3
  rcases ru1 with h1 | h1 <;> rcases ru2 with h2 | h2
  · rw [h1, h2] at hmix; rcases hmix with h | h <;> cases h
  · rw [if_pos h1] at resl1; rw [if_neg (by rw [h2]; decide)] at resl2
    rw [h1] at a2; rw [h2] at b2
    have Mp := dpa_embed (hn L1.2 L2.2)
      ⟨vn Lz'.2 Lq'.2 d1, vn Lz'.2 Lq'.1 d2, vn Lz'.2 L1.2 d3, vn Lz'.2 L2.2 d4,
        vn Lq'.2 Lq'.1 d5, vn Lq'.2 L1.2 d6, vn Lq'.2 L2.2 d7, vn Lq'.1 L1.2 d8, vn Lq'.1 L2.2 d9,
        vn L1.2 L2.2 d10⟩ kz kq hB kl1 kl2 resz resq resu resl1 resl2
      ⟨C.ks_lt _ hez, C.ks_lt _ heq, C.ks_lt _ hj1, C.ks_lt _ hj2⟩
      ⟨kn hez heq f1, kn hez hj1 f2, kn hez hj2 f3, kn heq hj1 f4, kn heq hj2 f5, kn hj1 hj2 f6⟩
      ⟨z1, z2, z3, z4⟩ ⟨q1, q2, q3, q4⟩ ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact dpa_tkWit tkE6 (dpa_tkU6 ▸ Mp) hfs hff hRn
  · rw [if_neg (by rw [h1]; decide)] at resl1; rw [if_pos h2] at resl2
    rw [h1] at a2; rw [h2] at b2
    have Mp := dpa_embed (hn L2.2 L1.2)
      ⟨vn Lz'.2 Lq'.2 d1, vn Lz'.2 Lq'.1 d2, vn Lz'.2 L2.2 d4, vn Lz'.2 L1.2 d3,
        vn Lq'.2 Lq'.1 d5, vn Lq'.2 L2.2 d7, vn Lq'.2 L1.2 d6, vn Lq'.1 L2.2 d9, vn Lq'.1 L1.2 d8,
        vn L2.2 L1.2 (Ne.symm d10)⟩ kz kq hB kl2 kl1 resz resq resu resl2 resl1
      ⟨C.ks_lt _ hez, C.ks_lt _ heq, C.ks_lt _ hj2, C.ks_lt _ hj1⟩
      ⟨kn hez heq f1, kn hez hj2 f3, kn hez hj1 f2, kn heq hj2 f5, kn heq hj1 f4,
        kn hj2 hj1 (Ne.symm f6)⟩
      ⟨z1, z2, z3, z4⟩ ⟨q1, q2, q3, q4⟩ ⟨b1, b2, b3, b4⟩ ⟨a1, a2, a3, a4⟩
    exact dpa_tkWit tkE6 (dpa_tkU6 ▸ Mp) hfs hff hRn
  · rw [if_neg (by rw [h1]; decide)] at resl1; rw [if_neg (by rw [h2]; decide)] at resl2
    rw [h1] at a2; rw [h2] at b2
    have Mp := dpa_embed (hn L1.2 L2.2)
      ⟨vn Lz'.2 Lq'.2 d1, vn Lz'.2 Lq'.1 d2, vn Lz'.2 L1.2 d3, vn Lz'.2 L2.2 d4,
        vn Lq'.2 Lq'.1 d5, vn Lq'.2 L1.2 d6, vn Lq'.2 L2.2 d7, vn Lq'.1 L1.2 d8, vn Lq'.1 L2.2 d9,
        vn L1.2 L2.2 d10⟩ kz kq hB kl1 kl2 resz resq resu resl1 resl2
      ⟨C.ks_lt _ hez, C.ks_lt _ heq, C.ks_lt _ hj1, C.ks_lt _ hj2⟩
      ⟨kn hez heq f1, kn hez hj1 f2, kn hez hj2 f3, kn heq hj1 f4, kn heq hj2 f5, kn hj1 hj2 f6⟩
      ⟨z1, z2, z3, z4⟩ ⟨q1, q2, q3, q4⟩ ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact dpa_tkWit tkE7 (dpa_tkU7 ▸ Mp) hfs hff hRn

/-- **Path-type mixed `SO(7)`, `M ≥ 3`: a Higgs witness.** -/
theorem dpa_wit_long (h3 : 3 ≤ M) {x e q e' w : Nat} (he : e < (dtilde M).edges.length)
    (h : C.Ends e x q) (hq : q ≤ M) (hB : C.K x = .fac (.B 3)) (hS : C.Rp e x = .S)
    (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' x w) (hS' : C.Rp e' x ≠ .S)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  -- an edge at `x` not through `8_s` is through `7`
  have hBV : ∀ {j w'}, j < (dtilde M).edges.length → C.Ends j x w' → C.Rp j x ≠ .S → C.Rp j x = .V := by
    intro j w' hj E hne
    obtain ⟨ρ, r, -⟩ := dpa_rso C D hfs hff hb hM hj E
    rw [hB] at r
    rcases ade_B3_roles r with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hne
    · exact h
  obtain ⟨h2, hx | hx⟩ := dpa_fork C D hfs hff hb hM he h hq hB hS he' h' hS'
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨z1, zl1, zl2, h3'⟩ := dpa_end0 C D hfs hff hb hM h2 hB hS
    obtain ⟨z2, z3⟩ := h3' h3
    obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
    have hmix : C.Rp 0 0 = .V ∨ C.Rp 1 0 = .V := by
      rcases dt_inc C he' h' with ⟨-, h1 | h1 | h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · subst h1; exact Or.inl (hBV he' h' hS')
      · subst h1; exact Or.inr (hBV he' h' hS')
      · subst h1; exact absurd hS hS'
      · omega
      · omega
      · omega
    exact dpa_wit_of_local C D hfs hff hb hM (L (x := 0) (by omega)) (L (x := 1) (by omega))
      (L (x := 4) (by omega)) (L (x := 5) (by omega)) (L (x := 6) (by omega)) E0 E1 E4
      (dt_E_fwd C (i := 1) (by omega)) (dt_E_fwd C (i := 2) (by omega)) hB hS z1 z2 z3 zl1 zl2
      (dpa_load0 C D hM) (dpa_loadMid C D (a := 1) (by omega) (by omega))
      (dpa_loadMid C D (a := 2) (by omega) (by omega)) (dpa_loadLeaf C D (j := 0) (by omega))
      (dpa_loadLeaf C D (j := 1) (by omega)) (by omega) (by omega) hmix hR
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨z1, zl1, zl2, h3'⟩ := dpa_endM C D hfs hff hb hM h2 hB hS
    obtain ⟨z2, z3⟩ := h3' h3
    obtain ⟨E2, E3, E5⟩ := dt_EM C hM
    have hmix : C.Rp 2 x = .V ∨ C.Rp 3 x = .V := by
      rcases dt_inc C he' h' with ⟨h0, -⟩ | ⟨-, h1 | h1 | h1⟩ | ⟨-, h0, -⟩ | ⟨h0, -⟩
      · omega
      · subst h1; exact Or.inl (hBV he' h' hS')
      · subst h1; exact Or.inr (hBV he' h' hS')
      · subst h1; exact absurd hS hS'
      · omega
      · omega
    have Ez : C.Ends (x + 2) (x - 1) (x - 2) := by
      have := (dt_EMid C (a := x - 1) (by omega) (by omega)).2
      have h' := (dt_EMid C (a := x - 1) (by omega) (by omega)).1
      rw [show x - 1 + 3 = x + 2 by omega, show x - 1 - 1 = x - 2 by omega] at h'
      exact h'
    have Ew : C.Ends (x + 1) (x - 2) (x - 3) := by
      have h' := (dt_EMid C (a := x - 2) (by omega) (by omega)).1
      rw [show x - 2 + 3 = x + 1 by omega, show x - 2 - 1 = x - 3 by omega] at h'
      exact h'
    have Lq : load s (C.vx (x - 1)) = C.Cn (x + 3) (x - 1) + C.Cn (x + 2) (x - 1) := by
      have := dpa_loadMid C D (a := x - 1) (by omega) (by omega)
      rw [show x - 1 + 3 = x + 2 by omega, show x - 1 + 4 = x + 3 by omega] at this
      omega
    have Lz : load s (C.vx (x - 2)) = C.Cn (x + 2) (x - 2) + C.Cn (x + 1) (x - 2) := by
      have := dpa_loadMid C D (a := x - 2) (by omega) (by omega)
      rw [show x - 2 + 3 = x + 1 by omega, show x - 2 + 4 = x + 2 by omega] at this
      omega
    exact dpa_wit_of_local C D hfs hff hb hM (L (x := 2) (by omega)) (L (x := 3) (by omega))
      (L (x := x + 3) (by omega)) (L (x := x + 2) (by omega)) (L (x := x + 1) (by omega)) E2 E3 E5
      Ez Ew hB hS z1 z2 z3 zl1 zl2 (dpa_loadM C D hM) Lq Lz
      (dpa_loadLeaf C D (j := 2) (by omega)) (dpa_loadLeaf C D (j := 3) (by omega))
      (by omega) (by omega) hmix hR

end DpaWit

end N2.HU
