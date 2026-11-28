import N2Classification.Quiver.SOUSpDtilde

/-!
# Q5 (b): non-Dynkin SO–USp quivers have reduced labels `≤ 42`

Assembly of `Quiver/SOUSpBound.lean` (layers, local model), `Quiver/SOUSpCores.lean`
(`Ẽ₇`, `Ẽ₈`, `D̃₄`) and `Quiver/SOUSpDtilde.lean` (`D̃_{L+4}`, `L ≥ 2` even); `Ẽ₆` and
`D̃_{L+4}` with `L` odd are rigid (`Q.e6t_rigid`, `Q.dtilde_odd_rigid`).

The bound `42` is sharp: it is attained at the centre of `E₁₀ = T(1,2,6)` (`scripts/
sousp_bounds.py`); every vertex outside the core has a label `≤` that of some core vertex.
-/

namespace N2.Quiver
namespace SOUSpBound

open Shifted SOUSp

variable {n : Nat} {A : Nat → Nat → Nat} {t : Nat → Bool} {d : Nat → Nat}

/-- The two local statements needed for a pattern. -/
structure LocalOK (P : Pattern) (nb : Nat → List Nat) (C : Nat) : Prop where
  nbok : NbOK P nb
  pos : 0 < P.m
  exit : ∀ τ Y X Z, Loc P.m nb τ Y X Z → ∀ a z, a < P.m → z ≤ X a → 1 ≤ Z a → z ≤ Y a
  core : ∀ τ Y X Z, Loc P.m nb τ Y X Z → ∀ a, a < P.m → 1 ≤ X a → 1 ≤ Z a →
    (τ a = true → 2 ≤ X a ∧ Y a ≤ 2 * X a + 2) → (τ a = false → Y a ≤ 2 * X a) →
    ∀ b < P.m, Y b ≤ C

/-- A vertex of the core with excess, and the constraint coming from the excess edge. -/
theorem core_data (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported n A)
    (hconn : Connected n A) {P : Pattern} {vs : List Nat} {nb : Nat → List Nat}
    (hnb : NbOK P nb) (hpos : 0 < P.m) (hemb : Embeds n A P vs) (hni : ¬ IsoTo n A P vs) :
    ∃ a, a < P.m ∧ 1 ≤ LX n A t d vs nb a ∧ 1 ≤ LZ n A vs nb a ∧
      (Lτ t vs a = true → 2 ≤ LX n A t d vs nb a ∧
        LY t d vs a ≤ 2 * LX n A t d vs nb a + 2) ∧
      (Lτ t vs a = false → LY t d vs a ≤ 2 * LX n A t d vs nb a) := by
  have hL := loc_of h hemb hnb
  by_cases hall : ∀ j < n, j ∈ vs
  · have hadj : ¬ ∀ a b, a < P.m → b < P.m → A (vs.getD a 0) (vs.getD b 0) = P.adj a b :=
      fun hadj => hni ⟨hemb.1, hemb.2.1, hemb.2.2.1, hall, hadj⟩
    obtain ⟨a, b, ha, hb, hne⟩ : ∃ a b, a < P.m ∧ b < P.m ∧
        A (vs.getD a 0) (vs.getD b 0) ≠ P.adj a b := by
      apply Classical.byContradiction; intro hc; apply hadj
      intro a b ha hb
      exact Classical.byContradiction (fun hne => hc ⟨a, b, ha, hb, hne⟩)
    have hlt : P.adj a b < A (vs.getD a 0) (vs.getD b 0) := by
      have := hemb.2.2.2 a b ha hb; omega
    have key : ∀ a b, a < P.m → b < P.m → P.adj a b < A (vs.getD a 0) (vs.getD b 0) →
        LY t d vs a ≤ LY t d vs b →
        ∃ a, a < P.m ∧ 1 ≤ LX n A t d vs nb a ∧ 1 ≤ LZ n A vs nb a ∧
          (Lτ t vs a = true → 2 ≤ LX n A t d vs nb a ∧
            LY t d vs a ≤ 2 * LX n A t d vs nb a + 2) ∧
          (Lτ t vs a = false → LY t d vs a ≤ 2 * LX n A t d vs nb a) := by
      intro a b ha hb hlt hle
      obtain ⟨e1, e2⟩ := inner_excess (t := t) (d := d) hemb hnb ha hb hlt
      have ya := hL.lo a ha
      have htne : Lτ t vs a ≠ Lτ t vs b := h.bip _ _ (by omega)
      refine ⟨a, ha, by omega, e2, fun ht => ?_, fun _ => by omega⟩
      have : Lτ t vs b = false := by rw [ht] at htne; cases hb' : Lτ t vs b <;> simp_all
      have := hL.lo2 b hb this
      omega
    rcases Nat.le_total (LY t d vs a) (LY t d vs b) with hle | hle
    · exact key a b ha hb hlt hle
    · exact key b a hb ha (by rw [P.adj_symm, hsymm]; exact hlt) hle
  · obtain ⟨j, hj, hjv⟩ : ∃ j, j < n ∧ j ∉ vs := by
      apply Classical.byContradiction; intro hc; apply hall
      intro j hj
      exact Classical.byContradiction (fun hjv => hc ⟨j, hj, hjv⟩)
    obtain ⟨x, w, hx, hw, hA⟩ := Graph.exit_edge (fun v => v ∈ vs)
      (hconn _ _ (emb_lt hemb hpos) hj) (emb_mem hemb hpos) hjv
    obtain ⟨a, ha, rfl⟩ := exists_getD_of_mem vs x hx
    rw [hemb.1] at ha
    have hwn := (hsupp _ _ hA).2
    obtain ⟨e1, e2⟩ := outer_excess (t := t) (d := d) hemb hnb ha hwn hw hA
    have hnl := Q.nbr_le h hsymm (emb_lt hemb ha) hwn hA
    have htne : t (vs.getD a 0) ≠ t w := h.bip _ _ hA
    have yw := h.y_pos w hwn
    refine ⟨a, ha, by omega, e2, fun ht => ?_, fun ht => ?_⟩
    · unfold Lτ at ht
      have htw : t w = false := by rw [ht] at htne; cases h' : t w <;> simp_all
      have : 2 ≤ y t d w := by
        unfold y; rw [htw]; simpa using h.usp_ge w hwn htw
      rw [htw] at hnl; simp only [Bool.false_eq_true, if_false] at hnl
      unfold LY; omega
    · unfold Lτ at ht
      have htw : t w = true := by rw [ht] at htne; cases h' : t w <;> simp_all
      rw [htw] at hnl; simp only [if_true, Nat.add_zero] at hnl
      unfold LY; omega

/-- **Bound from the local statements.** -/
theorem bound_of_local (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported n A)
    (hconn : Connected n A) {P : Pattern} {vs : List Nat} {nb : Nat → List Nat} {C : Nat}
    (hP : LocalOK P nb C) (hemb : Embeds n A P vs) (hni : ¬ IsoTo n A P vs) :
    ∀ i < n, y t d i ≤ C := by
  have hL := loc_of h hemb hP.nbok
  obtain ⟨a, ha, h1, h2, h3, h4⟩ := core_data h hsymm hsupp hconn hP.nbok hP.pos hemb hni
  have hcore := hP.core _ _ _ _ hL a ha h1 h2 h3 h4
  refine layer_bound (S := fun v => v ∈ vs) hsymm hsupp hconn (emb_lt hemb hP.pos)
    (emb_mem hemb hP.pos) (y t d) C ?_ ?_ ?_
  · intro z x hz hx hzv hxv hA
    obtain ⟨b, hb, rfl⟩ := exists_getD_of_mem vs z hzv
    rw [hemb.1] at hb
    obtain ⟨e1, e2⟩ := outer_excess (t := t) (d := d) hemb hP.nbok hb hx hxv hA
    exact hP.exit _ _ _ _ hL b _ hb e1 e2
  · intro z x x' hz hx hx' hne h1 h2
    exact Q.conc h hz hx hx' hne h1 h2
  · intro z _ hzv
    obtain ⟨b, hb, rfl⟩ := exists_getD_of_mem vs z hzv
    rw [hemb.1] at hb
    exact hcore b hb

/-! ## The patterns -/

theorem local_e7 : LocalOK e7t nb7 42 :=
  ⟨nb7_ok, by decide, fun _ _ _ _ hL _ _ ha hz hZ => e7_exit hL ha hz hZ,
    fun _ _ _ _ hL _ ha h1 hZ hso husp => e7_core hL ha h1 hZ hso husp⟩

theorem local_e8 : LocalOK e8t nb8 42 :=
  ⟨nb8_ok, by decide, fun _ _ _ _ hL _ _ ha hz hZ => e8_exit hL ha hz hZ,
    fun _ _ _ _ hL _ ha h1 hZ hso husp => e8_core hL ha h1 hZ hso husp⟩

theorem local_d4 : LocalOK (dtilde 0) nbd4 42 :=
  ⟨nbd4_ok, by decide, fun _ _ _ _ hL _ _ ha hz hZ => d4_exit hL ha hz hZ,
    fun _ _ _ _ hL _ ha h1 hZ hso husp => d4_core hL ha h1 hZ hso husp⟩

theorem local_dt {L : Nat} (hL2 : 2 ≤ L) (hev : L % 2 = 0) : LocalOK (dtilde L) (nbD L) 18 :=
  ⟨nbD_ok hL2, by show 0 < L + 5; omega,
    fun _ _ _ _ hL _ _ ha hz hZ => dt_exit hL2 hev hL ha hz hZ,
    fun _ _ _ _ hL _ ha h1 hZ hso husp => dt_core hL2 hev hL ha h1 hZ hso husp⟩

/-- **Non-Dynkin SO–USp quivers have bounded labels.** If a non-cycle affine diagram embeds in
a connected SO–USp quiver and the embedding is not an isomorphism, every reduced label is
`≤ 42`, i.e. every gauge group is `SO(d)` with `d ≤ 44` or `USp(d)` with `d ≤ 42`. -/
theorem Q.nondynkin_bound (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) : ∀ i < n, y t d i ≤ 42 := by
  rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
  · rcases Nat.mod_two_eq_zero_or_one L with hev | hodd
    · rcases (show L = 0 ∨ 2 ≤ L by omega) with rfl | hL2
      · exact bound_of_local h hsymm hsupp hconn local_d4 hemb hni
      · intro i hi
        have := bound_of_local h hsymm hsupp hconn (local_dt hL2 hev) hemb hni i hi
        omega
    · exact absurd (h.dtilde_odd_rigid hsupp hconn hodd hemb).1 hni
  · exact absurd (h.e6t_rigid hsupp hconn hemb).1 hni
  · exact bound_of_local h hsymm hsupp hconn local_e7 hemb hni
  · exact bound_of_local h hsymm hsupp hconn local_e8 hemb hni

/-- The same bound for the dimensions: `d ≤ 44`. -/
theorem Q.nondynkin_bound_d (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) : ∀ i < n, d i ≤ 44 := by
  intro i hi
  have := Q.nondynkin_bound h hsymm hsupp hconn hP hemb hni i hi
  unfold y at this
  cases ht : t i
  · rw [ht] at this; simp at this; omega
  · rw [ht] at this; simp at this; omega

/-! ## The maximal label is attained on the core -/

theorem lay_dom {S : Nat → Prop} (hsymm : ∀ i j, A i j = A j i) (Y : Nat → Nat)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z)
    (hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      Y x + Y x' ≤ 2 * Y z) :
    ∀ j x, x < n → Lay n A S j x → ∃ z, z < n ∧ S z ∧ Y x ≤ Y z := by
  intro j
  induction j with
  | zero => intro x hx h; exact ⟨x, hx, h, Nat.le_refl _⟩
  | succ j ih =>
      intro x hx h
      by_cases hj : Lay n A S j x
      · exact ih x hx hj
      · rcases h with h | ⟨z, hz, hzL, hA⟩
        · exact absurd h hj
        · have e1 := lay_step hsymm Y hexit hconc j x z hx hz hj hzL hA
          obtain ⟨z', hz', hS, e2⟩ := ih z hz hzL
          exact ⟨z', hz', hS, Nat.le_trans e1 e2⟩

/-- The local statements are available for every non-rigid non-cycle affine core. -/
theorem local_of (h : Q n A t d) (hsupp : Supported n A) (hconn : Connected n A)
    {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs)
    (hni : ¬ IsoTo n A P vs) : ∃ nb C, LocalOK P nb C := by
  rcases hP with ⟨L, rfl⟩ | rfl | rfl | rfl
  · rcases Nat.mod_two_eq_zero_or_one L with hev | hodd
    · rcases (show L = 0 ∨ 2 ≤ L by omega) with rfl | hL2
      · exact ⟨_, _, local_d4⟩
      · exact ⟨_, _, local_dt hL2 hev⟩
    · exact absurd (h.dtilde_odd_rigid hsupp hconn hodd hemb).1 hni
  · exact absurd (h.e6t_rigid hsupp hconn hemb).1 hni
  · exact ⟨_, _, local_e7⟩
  · exact ⟨_, _, local_e8⟩

/-- **Labels never increase away from an embedded core.** For every embedded non-cycle affine
diagram, every vertex has a reduced label `≤` that of some vertex of the diagram (so the
maximal label is attained on every embedded `D̃`/`Ẽ`). -/
theorem Q.label_le_core (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A) {P : Pattern} {vs : List Nat}
    (hP : (∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) (hemb : Embeds n A P vs) :
    ∀ x < n, ∃ b < P.m, y t d x ≤ y t d (vs.getD b 0) := by
  intro x hx
  by_cases hiso : IsoTo n A P vs
  · obtain ⟨b, hb, he⟩ := exists_getD_of_mem vs x (hiso.2.2.2.1 x hx)
    exact ⟨b, by rw [← hemb.1]; exact hb, he ▸ Nat.le_refl _⟩
  obtain ⟨nb, C, hloc⟩ := local_of h hsupp hconn hP hemb hiso
  have hL := loc_of h hemb hloc.nbok
  obtain ⟨j, hj⟩ := lay_reach (S := fun v => v ∈ vs) hsupp
    (hconn _ _ (emb_lt hemb hloc.pos) hx) (emb_mem hemb hloc.pos)
  obtain ⟨z, _, hzv, hle⟩ := lay_dom (S := fun v => v ∈ vs) hsymm (y t d)
    (fun z x hz hx hzv hxv hA => by
      obtain ⟨b, hb, rfl⟩ := exists_getD_of_mem vs z hzv
      rw [hemb.1] at hb
      obtain ⟨e1, e2⟩ := outer_excess (t := t) (d := d) hemb hloc.nbok hb hx hxv hA
      exact hloc.exit _ _ _ _ hL b _ hb e1 e2)
    (fun z x x' hz hx hx' hne h1 h2 => Q.conc h hz hx hx' hne h1 h2) j x hx hj
  obtain ⟨b, hb, rfl⟩ := exists_getD_of_mem vs z hzv
  exact ⟨b, by rw [← hemb.1]; exact hb, hle⟩

end SOUSpBound
end N2.Quiver
