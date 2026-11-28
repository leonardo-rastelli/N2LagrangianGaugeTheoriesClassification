import N2Classification.Higgsless.DTilde.PathWit
import N2Classification.Higgsless.Affine.Cover

/-!
# Path-type mixed `SO(7)`, `M = 2` (`D̃₆`): the listed members (`dpa_`)

At `M = 2` the mixed fork's `USp(6)` neighbour is the middle vertex and the far fork is an `SO(7)`
with two `SU(2)` leaves (an `SO(8)` far fork leaves an unfillable residual `4`, `dpa_far2`).
The configuration is then fixed up to six irreps in `{8_s, 7}` (`dpa_xk`, `dpa_xr`); its canonical
skeleton (`aff_tsk dpaSp2`, `aff_skmap`) is isomorphic to a `dtB3Sk0` member by a certificate
(`dpaM2Tab`, `scripts/higgsless_dpath/dpa_m2certs.py`, 39 configurations).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

section DpaFar
open TreeCtx
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

/-- An `SO`-type vertex of label `5` is an `SO(7)`. -/
theorem dpa_B3of {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hT : roleSO (dtRho C a) = true) (hZ : dpaZ C a = 5) : C.K a = .fac (.B 3) := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  have hbud := ((dpa_bud C D hfs hff hb hM hl.1).1 hT).1
  rw [hZ] at hbud
  obtain ⟨ρ, r, s1, t, -⟩ := dpa_rso C D hfs hff hb hM he h
  rw [hT] at t
  generalize C.K a = k at hbud r ⊢
  generalize C.Rp e a = rr at r
  rcases ade_roleOf_inv r with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [budget] at hbud
  all_goals first
    | rfl
    | (exfalso; omega)
    | (simp [roleSO, ade_SD, cov_roleSD] at t; done)
    | (have : n = 4 := by omega
       subst this; simp [ade_SD, cov_roleSD] at s1)
    | (have : n = 3 := by omega
       subst this; rfl)

/-- **The far fork at `M = 2`** (an `SO`-type fork next to the `USp(6)`): an `SO(7)` with two
`SU(2)` leaves. -/
theorem dpa_far2 (hf : ffB s = true) {v l3 l4 q j3 j4 ev : Nat}
    (hj3 : j3 < (dtilde M).edges.length) (hj4 : j4 < (dtilde M).edges.length)
    (hev : ev < (dtilde M).edges.length)
    (E3 : C.Ends j3 v l3) (E4 : C.Ends j4 v l4) (Ev : C.Ends ev v q)
    (Lv : load s (C.vx v) = C.Cn j3 v + C.Cn j4 v + C.Cn ev v)
    (L3 : load s (C.vx l3) = C.Cn j3 l3) (L4 : load s (C.vx l4) = C.Cn j4 l4)
    (Tv : roleSO (dtRho C v) = true) (zq : dpaZ C q = 6) (z5 : 5 ≤ dpaZ C v) (z6 : dpaZ C v ≤ 6) :
    C.K v = .fac (.B 3) ∧ C.K l3 = .fac (.A 1) ∧ C.K l4 = .fac (.A 1) := by
  have lt := fun {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) =>
    (show a < M + 5 ∧ b < M + 5 by have := Ends.lt C he h; rw [dt_m] at this; exact this)
  have T3 := dpa_Tnext C D hfs hff hb hM hj3 E3 Tv
  have T4 := dpa_Tnext C D hfs hff hb hM hj4 E4 Tv
  simp only [Bool.not_true] at T3 T4
  obtain ⟨-, z3, e3, k3, n3, hn3, hk3⟩ := (dpa_bud C D hfs hff hb hM (lt hj3 E3).2).2 T3
  obtain ⟨-, z4, e4, k4, n4, hn4, hk4⟩ := (dpa_bud C D hfs hff hb hM (lt hj4 E4).2).2 T4
  have c3 := (dpa_edge C D hfs hff hb hM hj3 E3).2.1 Tv
  have c4 := (dpa_edge C D hfs hff hb hM hj4 E4).2.1 Tv
  have cq := (dpa_edge C D hfs hff hb hM hev Ev).2.1 Tv
  have bv := ((dpa_bud C D hfs hff hb hM (lt hev Ev).1).1 Tv).1
  have res := fun {a : Nat} (ha : a < M + 5) => ade_budget_eq hb (C.vx_lt (P := dtilde M) (a := a)
    (by rw [dt_m]; exact ha))
  have rok := fun {a : Nat} (ha : a < M + 5) => ade_resok hf (C.vx_lt (P := dtilde M) (a := a)
    (by rw [dt_m]; exact ha))
  have rv := res (lt hev Ev).1
  change load s (C.vx v) + _ = budget (C.K v) at rv
  by_cases h5 : dpaZ C v = 5
  · have kv := dpa_B3of C D hfs hff hb hM hev Ev Tv h5
    rw [kv] at rv bv; simp only [budget] at rv bv
    rw [Lv, c3, c4, cq, zq] at rv
    exact ⟨kv, k3 (by omega), k4 (by omega)⟩
  exfalso
  have h6 : dpaZ C v = 6 := by omega
  obtain ⟨kv, -⟩ := dpa_D4 C D hfs hff hb hM hev Ev Tv h6
  have ro := rok (lt hev Ev).1
  change resOK (C.K v) _ = true at ro
  rw [kv] at rv ro; simp only [budget] at rv
  by_cases h22 : dpaZ C l3 = 2 ∧ dpaZ C l4 = 2
  · have : (s.nodes.getD (C.vx v) dfltNode).residual = 4 := by omega
    rw [this] at ro; exact absurd ro (by decide)
  -- a `USp(4)` leaf with residual `4`
  have hleaf : ∀ {j l n}, j < (dtilde M).edges.length → C.Ends j v l →
      roleSO (dtRho C l) = false → load s (C.vx l) = C.Cn j l → dpaZ C l = 4 →
      roleDim (dtRho C l) = 2 * n → (C.K l = .fac (.C n) ∨ (n = 1 ∧ C.K l = .fac (.A 1))) → False := by
    intro j l n hj E Tl Ll zl hn hk
    have hzl : dpaZ C l = roleDim (dtRho C l) := by unfold dpaZ; rw [Tl]; rfl
    have kl : C.K l = .fac (.C 2) := by
      rcases hk with hk | ⟨h1, -⟩
      · have : n = 2 := by omega
        subst this; exact hk
      · omega
    obtain ⟨kv', rv'⟩ := dpa_D4 C D hfs hff hb hM hj E Tv h6
    obtain ⟨σ, r, ct⟩ := dpa_cost C D hfs hff hb hM hj (dpa_ends_symm C E)
    rw [kv', rv'] at r; simp only [roleOf, Option.some.injEq] at r; subst r
    have rF := dpa_repF C D hfs hff hb hM hj (dpa_ends_symm C E) Tl
    rw [kl, rF] at ct
    have rl := res (lt hj E).2
    have ro' := rok (lt hj E).2
    change load s (C.vx l) + _ = budget (C.K l) at rl
    change resOK (C.K l) _ = true at ro'
    rw [kl] at rl ro'; simp only [budget] at rl
    have c8 : C.Cn j l = 8 := by rw [ct]; rfl
    have : (s.nodes.getD (C.vx l) dfltNode).residual = 4 := by omega
    rw [this] at ro'; exact absurd ro' (by decide)
  by_cases h3 : dpaZ C l3 = 2
  · exact hleaf hj4 E4 T4 L4 (by omega) hn4 hk4
  · exact hleaf hj3 E3 T3 L3 (by omega) hn3 hk3

end DpaFar

/-! ## The configurations and their certificates -/

/-- Search specification of `dpaP2` (only the tree data is used, by `aff_skmap`). -/
def dpaSp2 : AffSpec := ⟨7, [(0, 3), (0, 4), (2, 5), (2, 6), (0, 1), (1, 2)], [0, 3, 4, 1, 2, 5, 6],
  [0, 0, 1, 4, 5, 2, 3], [0, 0, 0, 0, 1, 2, 2], [[0, 1, 4], [4, 5], [2, 3, 5], [0], [1], [2], [3]],
  [6, 6, 6, 6, 6, 6, 6]⟩

theorem dpaSp2_okB : dpaSp2.okB = true := by decide
theorem dpaSp2_ok2 : dpaSp2.ok2 = true := by decide
theorem dpaSp2_ok3 : dpaSp2.ok3 = true := by decide
/-- `D̃₆` with ordered edges (same adjacency as `dtilde 2`). -/
def dpaP2 : Pattern := ⟨7, [(0, 3), (0, 4), (2, 5), (2, 6), (0, 1), (1, 2)], (dtilde 2).δ⟩

theorem dpaSp2_E : dpaSp2.E = dpaP2.edges := rfl
theorem affPatOK_dpaP2 : affPatOK dpaP2 = true := by decide
theorem dpaP2_adj : ∀ a < 7, ∀ b < 7, dpaP2.adj a b = (dtilde 2).adj a b := by decide

/-- Kinds of the `M = 2` configuration. -/
def dpa_xk (a : Nat) : Kind :=
  ([.fac (.B 3), .fac (.C 3), .fac (.B 3), .fac (.A 1), .fac (.A 1), .fac (.A 1), .fac (.A 1)] :
    List Kind).getD a .so4

/-- Irreps of the `M = 2` configuration (edge order of `dpaP2`). -/
def dpa_xr (r0p r2p r03 r04 r25 r26 : Rep) (e : Nat) : Rep × Rep :=
  ([(r03, .F), (r04, .F), (r25, .F), (r26, .F), (r0p, .F), (.F, r2p)] : List (Rep × Rep)).getD e (.F, .F)

/-- The path-type condition. -/
def dpa_cond (r0p r2p r03 r04 r25 r26 : Rep) : Bool :=
  (r0p == .S && (r03 == .V || r04 == .V)) || (r2p == .S && (r25 == .V || r26 == .V))

def dpaM2Tab : List (List Rep × AffCert) := [
  ([.S, .S, .S, .S, .S, .V], (0, [4, 0, 1, 5, 6, 3, 2], [1, 2, 6, 5, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .S, .S, .V, .S], (0, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .S, .S, .V, .V], (1, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .S, .V, .S, .S], (0, [1, 0, 4, 3, 2, 5, 6], [1, 0, 4, 3, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .S, .V, .S, .V], (2, [1, 0, 4, 3, 2, 6, 5], [1, 0, 4, 3, 2, 6, 5], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .S, .V, .V, .S], (2, [1, 0, 4, 3, 2, 5, 6], [1, 0, 4, 3, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .S, .V, .V, .V], (3, [4, 0, 1, 6, 5, 2, 3], [1, 2, 5, 6, 0, 4, 3], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .S, .S, .S], (0, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .S, .S, .V], (2, [1, 0, 4, 2, 3, 6, 5], [1, 0, 3, 4, 2, 6, 5], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .S, .V, .S], (2, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .S, .V, .V], (3, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .V, .S, .S], (1, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .V, .S, .V], (3, [1, 0, 4, 2, 3, 6, 5], [1, 0, 3, 4, 2, 6, 5], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .V, .V, .S], (3, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .S, .V, .V, .V, .V], (4, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .S, .V, .S, .S], (7, [4, 0, 1, 6, 5, 2, 3], [1, 2, 5, 6, 0, 4, 3], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .S, .V, .S, .V], (8, [4, 0, 1, 6, 5, 3, 2], [1, 2, 6, 5, 0, 4, 3], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .S, .V, .V, .S], (8, [4, 0, 1, 6, 5, 2, 3], [1, 2, 5, 6, 0, 4, 3], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .S, .V, .V, .V], (9, [4, 0, 1, 6, 5, 2, 3], [1, 2, 5, 6, 0, 4, 3], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .S, .S, .S], (7, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .S, .S, .V], (8, [4, 0, 1, 5, 6, 3, 2], [1, 2, 6, 5, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .S, .V, .S], (8, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .S, .V, .V], (9, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .V, .S, .S], (10, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .V, .S, .V], (11, [4, 0, 1, 5, 6, 3, 2], [1, 2, 6, 5, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .V, .V, .S], (11, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.S, .V, .V, .V, .V, .V], (12, [4, 0, 1, 5, 6, 2, 3], [1, 2, 5, 6, 0, 3, 4], [⟨0, 1, .S, .F, true⟩])),
  ([.V, .S, .S, .S, .S, .V], (7, [1, 0, 4, 2, 3, 6, 5], [1, 0, 3, 4, 2, 6, 5], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .S, .S, .V, .S], (7, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .S, .S, .V, .V], (10, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .S, .V, .S, .V], (8, [1, 0, 4, 3, 2, 6, 5], [1, 0, 4, 3, 2, 6, 5], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .S, .V, .V, .S], (8, [1, 0, 4, 3, 2, 5, 6], [1, 0, 4, 3, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .S, .V, .V, .V], (11, [1, 0, 4, 3, 2, 5, 6], [1, 0, 4, 3, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .V, .S, .S, .V], (8, [1, 0, 4, 2, 3, 6, 5], [1, 0, 3, 4, 2, 6, 5], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .V, .S, .V, .S], (8, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .V, .S, .V, .V], (11, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .V, .V, .S, .V], (9, [1, 0, 4, 2, 3, 6, 5], [1, 0, 3, 4, 2, 6, 5], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .V, .V, .V, .S], (9, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .V, .F, true⟩])),
  ([.V, .S, .V, .V, .V, .V], (12, [1, 0, 4, 2, 3, 5, 6], [1, 0, 3, 4, 2, 5, 6], [⟨0, 1, .V, .F, true⟩]))
]

def dpa_m2ok (row : List Rep × AffCert) : Bool :=
  match row.1 with
  | [a, b, c, d, e, f] => decide (row.2.1 < dtB3Sk0.length) &&
      aff_skB (aff_tsk dpaSp2 (affProj dpaSp2 7 dpa_xk (dpa_xr a b c d e f)))
        (dtB3Sk0.getD row.2.1 ⟨[], []⟩) row.2.2.1 row.2.2.2.1 row.2.2.2.2
  | _ => false

theorem dpa_m2tab_ok : dpaM2Tab.all dpa_m2ok = true := by decide +kernel

theorem dpa_m2cov : ∀ a ∈ [Rep.S, .V], ∀ b ∈ [Rep.S, .V], ∀ c ∈ [Rep.S, .V], ∀ d ∈ [Rep.S, .V],
    ∀ e ∈ [Rep.S, .V], ∀ f ∈ [Rep.S, .V], dpa_cond a b c d e f = true →
    (dpaM2Tab.find? (fun row => row.1 == [a, b, c, d, e, f])).isSome = true := by decide +kernel

theorem dpa_m2iso {a b c d e f : Rep} (ha : a = .S ∨ a = .V) (hb : b = .S ∨ b = .V)
    (hc : c = .S ∨ c = .V) (hd : d = .S ∨ d = .V) (he : e = .S ∨ e = .V) (hf : f = .S ∨ f = .V)
    (h : dpa_cond a b c d e f = true) :
    ∃ t ∈ dtB3Sk0, ∃ σ τ fl,
      N2.Catalogue.SkMap (aff_tsk dpaSp2 (affProj dpaSp2 7 dpa_xk (dpa_xr a b c d e f))) t σ τ fl := by
  have mem : ∀ {x : Rep}, (x = .S ∨ x = .V) → x ∈ [Rep.S, .V] := by
    intro x hx; rcases hx with rfl | rfl <;> simp
  have hs := dpa_m2cov a (mem ha) b (mem hb) c (mem hc) d (mem hd) e (mem he) f (mem hf) h
  obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp hs
  have hp := List.find?_some hrow
  have hm := List.mem_of_find?_eq_some hrow
  have hok := List.all_eq_true.mp dpa_m2tab_ok row hm
  simp only [beq_iff_eq] at hp
  obtain ⟨rs, ct⟩ := row
  simp only at hp; subst hp
  unfold dpa_m2ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨_, ?_, _, _, _, aff_skB_sound hok.2⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hok.1]; exact List.getElem_mem _

theorem dpa_proj_congr (sp : AffSpec) {xk xk' : Nat → Kind} {xr xr' : Nat → Rep × Rep}
    (hk : ∀ a ∈ sp.ord.take sp.m, xk a = xk' a) (hr : ∀ e ∈ (sp.pe.take sp.m).drop 1, xr e = xr' e) :
    affProj sp sp.m xk xr = affProj sp sp.m xk' xr' := by
  unfold affProj
  congr 1
  · funext a; split
    · rename_i h; rw [hk a h]
    · rfl
  · funext e; split
    · rename_i h; rw [hr e h]
    · rfl

/-! ## `M = 2`: the configuration -/

section DpaM2
open TreeCtx
variable {s : Skeleton} (C : TreeCtx s (dtilde 2))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true)
include D hfs hff hb

/-- The irreps of a configuration with the kinds `dpa_xk`. -/
theorem dpa_m2_reps (hK : ∀ a < 7, C.K a = dpa_xk a) :
    (C.Rp 0 0 = .S ∨ C.Rp 0 0 = .V) ∧ (C.Rp 1 0 = .S ∨ C.Rp 1 0 = .V) ∧
    (C.Rp 2 2 = .S ∨ C.Rp 2 2 = .V) ∧ (C.Rp 3 2 = .S ∨ C.Rp 3 2 = .V) ∧
    (C.Rp 4 0 = .S ∨ C.Rp 4 0 = .V) ∧ (C.Rp 5 2 = .S ∨ C.Rp 5 2 = .V) ∧
    C.Rp 0 3 = .F ∧ C.Rp 1 4 = .F ∧ C.Rp 2 5 = .F ∧ C.Rp 3 6 = .F ∧ C.Rp 4 1 = .F ∧
    C.Rp 5 1 = .F := by
  have hM : 1 ≤ 2 := by omega
  have L := fun {x : Nat} (hx : x < 6) => dt_lt (M := 2) (e := x) hx
  have rB : ∀ {e a b}, e < (dtilde 2).edges.length → C.Ends e a b → C.K a = .fac (.B 3) →
      (C.Rp e a = .S ∨ C.Rp e a = .V) := by
    intro e a b he E hB
    obtain ⟨ρ, r, -⟩ := dpa_rso C D hfs hff hb hM he E
    rw [hB] at r
    rcases ade_B3_roles r with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have T0 := (dpa_B3 C (hK 0 (by omega))).1
  have T2 := (dpa_B3 C (hK 2 (by omega))).1
  obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
  obtain ⟨E2, E3, E5⟩ := dt_EM C hM
  have rF := fun {e a b : Nat} (he : e < (dtilde 2).edges.length) (E : C.Ends e a b)
    (ht : roleSO (dtRho C a) = true) =>
    dpa_repF C D hfs hff hb hM he (dpa_ends_symm C E)
      (by have := dpa_Tnext C D hfs hff hb hM he E ht; simpa using this)
  exact ⟨rB (L (by omega)) E0 (hK 0 (by omega)), rB (L (by omega)) E1 (hK 0 (by omega)),
    rB (L (by omega)) E2 (hK 2 (by omega)), rB (L (by omega)) E3 (hK 2 (by omega)),
    rB (L (by omega)) E4 (hK 0 (by omega)), rB (L (by omega)) E5 (hK 2 (by omega)),
    rF (L (by omega)) E0 T0, rF (L (by omega)) E1 T0, rF (L (by omega)) E2 T2,
    rF (L (by omega)) E3 T2, rF (L (by omega)) E4 T0, rF (L (by omega)) E5 T2⟩

/-- **The kinds at `M = 2`.** -/
theorem dpa_m2_kinds (hf : ffB s = true) {x e q e' w : Nat} (he : e < (dtilde 2).edges.length)
    (h : C.Ends e x q) (hq : q ≤ 2) (hB : C.K x = .fac (.B 3)) (hS : C.Rp e x = .S)
    (he' : e' < (dtilde 2).edges.length) (h' : C.Ends e' x w) (hS' : C.Rp e' x ≠ .S) :
    (∀ a < 7, C.K a = dpa_xk a) ∧
    ((C.Rp 4 0 = .S ∧ (C.Rp 0 0 = .V ∨ C.Rp 1 0 = .V)) ∨
     (C.Rp 5 2 = .S ∧ (C.Rp 2 2 = .V ∨ C.Rp 3 2 = .V))) := by
  have hM : 1 ≤ 2 := by omega
  have L := fun {x : Nat} (hx : x < 6) => dt_lt (M := 2) (e := x) hx
  have hBV : ∀ {j w'}, j < (dtilde 2).edges.length → C.Ends j x w' → C.Rp j x ≠ .S →
      C.Rp j x = .V := by
    intro j w' hj E hne
    obtain ⟨ρ, r, -⟩ := dpa_rso C D hfs hff hb hM hj E
    rw [hB] at r
    rcases ade_B3_roles r with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h hne
    · exact h
  obtain ⟨E0, E1, E4⟩ := dt_E0 C hM
  obtain ⟨E2, E3, E5⟩ := dt_EM C hM
  have kq : ∀ {a}, a < 7 → roleSO (dtRho C a) = false → dpaZ C a = 6 → C.K a = .fac (.C 3) := by
    intro a ha hT hz
    obtain ⟨-, -, -, -, n, hn, hk⟩ := (dpa_bud C D hfs hff hb hM (a := a) ha).2 hT
    have : dpaZ C a = roleDim (dtRho C a) := by unfold dpaZ; rw [hT]; rfl
    rcases hk with hk | ⟨h1, -⟩
    · have : n = 3 := by omega
      subst this; exact hk
    · omega
  have kl : ∀ {a}, a < 7 → roleSO (dtRho C a) = false → dpaZ C a = 2 → C.K a = .fac (.A 1) :=
    fun ha hT hz => ((dpa_bud C D hfs hff hb hM ha).2 hT).2.2.2.1 hz
  have fin : ∀ {k : Nat → Kind}, k 0 = .fac (.B 3) → k 1 = .fac (.C 3) → k 2 = .fac (.B 3) →
      k 3 = .fac (.A 1) → k 4 = .fac (.A 1) → k 5 = .fac (.A 1) → k 6 = .fac (.A 1) →
      ∀ a < 7, k a = dpa_xk a := by
    intro k h0 h1 h2 h3 h4 h5 h6 a ha
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨-, hx | hx⟩ := dpa_fork C D hfs hff hb hM he h hq hB hS he' h' hS'
  · obtain ⟨rfl, rfl, rfl⟩ := hx
    obtain ⟨Tx, Zx⟩ := dpa_B3 C hB
    obtain ⟨z1, zl1, zl2, -⟩ := dpa_end0 C D hfs hff hb hM (by omega) hB hS
    have T1 := dpa_Tnext C D hfs hff hb hM (L (by omega)) E4 Tx
    have T2 := dpa_Tnext C D hfs hff hb hM (L (by omega)) (dt_E_fwd C (M := 2) (i := 1) (by omega)) T1
    have Tl1 := dpa_Tnext C D hfs hff hb hM (L (by omega)) E0 Tx
    have Tl2 := dpa_Tnext C D hfs hff hb hM (L (by omega)) E1 Tx
    simp only [Bool.not_true, Bool.not_false] at T1 T2 Tl1 Tl2
    have st := (dpa_int C D hfs hff hb hM (a := 1) (by omega) (by omega)).2 T1 (Or.inl ⟨hB, hS⟩)
    change dpaZ C 0 + dpaZ C 2 + 1 ≤ 2 * dpaZ C 1 at st
    have fM := (dpa_fM C D hfs hff hb hM).1
    change dpaZ C 1 + 4 ≤ 2 * dpaZ C 2 at fM
    obtain ⟨k2, k5, k6⟩ := dpa_far2 C D hfs hff hb hM hf (L (x := 2) (by omega)) (L (x := 3) (by omega))
      (L (x := 5) (by omega)) E2 E3 E5 (dpa_loadM C D hM) (dpa_loadLeaf C D (M := 2) (j := 2) (by omega))
      (dpa_loadLeaf C D (M := 2) (j := 3) (by omega)) T2 z1 (by omega) (by omega)
    refine ⟨fin hB (kq (by omega) T1 z1) k2 (kl (by omega) Tl1 zl1) (kl (by omega) Tl2 zl2) k5 k6,
      Or.inl ⟨hS, ?_⟩⟩
    rcases dt_inc C he' h' with ⟨-, h1 | h1 | h1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · subst h1; exact Or.inl (hBV he' h' hS')
    · subst h1; exact Or.inr (hBV he' h' hS')
    · subst h1; exact absurd hS hS'
    · omega
    · omega
    · omega
  · obtain ⟨h2, rfl, rfl⟩ := hx
    subst h2
    obtain ⟨Tx, Zx⟩ := dpa_B3 C hB
    obtain ⟨z1, zl1, zl2, -⟩ := dpa_endM C D hfs hff hb hM (by omega) hB hS
    change dpaZ C 1 = 6 at z1
    have T1 := dpa_Tnext C D hfs hff hb hM (L (by omega)) E5 Tx
    change roleSO (dtRho C 1) = !true at T1
    have T0 := dpa_Tnext C D hfs hff hb hM (L (by omega)) (dpa_ends_symm C E4) T1
    have Tl1 := dpa_Tnext C D hfs hff hb hM (L (by omega)) E2 Tx
    have Tl2 := dpa_Tnext C D hfs hff hb hM (L (by omega)) E3 Tx
    simp only [Bool.not_true, Bool.not_false] at T1 T0 Tl1 Tl2
    have st := (dpa_int C D hfs hff hb hM (a := 1) (by omega) (by omega)).2 T1 (Or.inr ⟨hB, hS⟩)
    change dpaZ C 0 + dpaZ C 2 + 1 ≤ 2 * dpaZ C 1 at st
    have f0 := (dpa_f0 C D hfs hff hb hM).1
    obtain ⟨k0, k3, k4⟩ := dpa_far2 C D hfs hff hb hM hf (L (x := 0) (by omega)) (L (x := 1) (by omega))
      (L (x := 4) (by omega)) E0 E1 E4 (dpa_load0 C D hM) (dpa_loadLeaf C D (M := 2) (j := 0) (by omega))
      (dpa_loadLeaf C D (M := 2) (j := 1) (by omega)) T0 z1 (by omega) (by omega)
    refine ⟨fin k0 (kq (by omega) T1 z1) hB k3 k4 (kl (by omega) Tl1 zl1) (kl (by omega) Tl2 zl2),
      Or.inr ⟨hS, ?_⟩⟩
    rcases dt_inc C he' h' with ⟨h0, -⟩ | ⟨-, h1 | h1 | h1⟩ | ⟨-, h0, -⟩ | ⟨h0, -⟩
    · omega
    · subst h1; exact Or.inl (hBV he' h' hS')
    · subst h1; exact Or.inr (hBV he' h' hS')
    · subst h1; exact absurd hS hS'
    · omega
    · omega

end DpaM2

/-! ## `M = 2`: the witness -/

theorem dpa_pE2 {e : Nat} (he : e < 6) :
    pE dpaP2 e = pE (dtilde 2) e ∨ pE dpaP2 e = ((pE (dtilde 2) e).2, (pE (dtilde 2) e).1) := by
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (left; rfl) | (right; rfl)

theorem dpa_ks_eq2 {s : Skeleton} (C : TreeCtx s (dtilde 2)) (C2 : TreeCtx s dpaP2)
    (hvs : C2.vs = C.vs) {e : Nat} (he : e < 6) : C2.ks e = C.ks e := by
  refine Classical.byContradiction fun hne => ?_
  have he1 : e < (dtilde 2).edges.length := dt_lt (M := 2) he
  have he2 : e < dpaP2.edges.length := he
  have j1 := C.ks_j e he1
  have j2 := C2.ks_j e he2
  rw [hvs] at j2
  have j2' : ade_joins s (C2.ks e) (C.vs.getD (pE (dtilde 2) e).1 0) (C.vs.getD (pE (dtilde 2) e).2 0) := by
    rcases dpa_pE2 he with hp | hp <;> rw [hp] at j2
    · exact j2
    · rcases j2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inr ⟨x, y⟩
      · exact Or.inl ⟨x, y⟩
  have h2 := ade_effAdj_two (C2.ks_lt e he2) (C.ks_lt e he1) hne j2' j1
  have hr := C.rng e he1
  rw [C.iso.2.2.2.2 _ _ hr.1 hr.2] at h2
  have := dpa_adj1 (M := 2) (pE (dtilde 2) e).1 (pE (dtilde 2) e).2
  omega

/-- **Path-type mixed `SO(7)` at `M = 2`: a listed member, hence a witness.** -/
theorem dpa_wit_m2 {s : Skeleton} (C : TreeCtx s (dtilde 2)) (C2 : TreeCtx s dpaP2)
    (hvs : C2.vs = C.vs) {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hf : ffB s = true)
    (hU : D4Uniform fs c) (hR : Realizes s fs c) {x e q e' w : Nat}
    (he : e < (dtilde 2).edges.length) (h : C.Ends e x q) (hq : q ≤ 2)
    (hB : C.K x = .fac (.B 3)) (hS : C.Rp e x = .S) (he' : e' < (dtilde 2).edges.length)
    (h' : C.Ends e' x w) (hS' : C.Rp e' x ≠ .S) : HasHiggsWitness fs c := by
  obtain ⟨hK, hcond⟩ := dpa_m2_kinds C D hfs hff hb hf he h hq hB hS he' h' hS'
  obtain ⟨m03, m04, m25, m26, m0p, m2p, f03, f14, f25, f36, f41, f51⟩ :=
    dpa_m2_reps C D hfs hff hb hK
  have hc : dpa_cond (C.Rp 4 0) (C.Rp 5 2) (C.Rp 0 0) (C.Rp 1 0) (C.Rp 2 2) (C.Rp 3 2) = true := by
    unfold dpa_cond
    rcases hcond with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp [h1, h2]
  obtain ⟨σ, τ, fl, hmap⟩ := C2.aff_skmap dpaSp2 D hfs hff hb dpaSp2_E rfl dpaSp2_okB dpaSp2_ok2
    dpaSp2_ok3 affPatOK_dpaP2
  have hvx : ∀ a, C2.vx a = C.vx a := fun a => by unfold TreeCtx.vx; rw [hvs]
  have hRp : ∀ {e'' : Nat}, e'' < 6 → ∀ a, C2.Rp e'' a = C.Rp e'' a := by
    intro e'' he'' a
    unfold TreeCtx.Rp TreeCtx.sE; rw [hvx, dpa_ks_eq2 C C2 hvs he'']
  have hproj : affProj dpaSp2 dpaSp2.m C2.affXK C2.affXR = affProj dpaSp2 dpaSp2.m dpa_xk
      (dpa_xr (C.Rp 4 0) (C.Rp 5 2) (C.Rp 0 0) (C.Rp 1 0) (C.Rp 2 2) (C.Rp 3 2)) := by
    refine dpa_proj_congr _ (fun a ha => ?_) (fun e'' he'' => ?_)
    · have : a < 7 := by
        simp [dpaSp2] at ha; omega
      show C2.K a = _
      unfold TreeCtx.K; rw [hvx]; exact hK a this
    · have h6 : e'' = 0 ∨ e'' = 1 ∨ e'' = 4 ∨ e'' = 5 ∨ e'' = 2 ∨ e'' = 3 := by
        simpa [dpaSp2] using he''
      have hX : C2.affXR e'' = (C.Rp e'' (pE dpaP2 e'').1, C.Rp e'' (pE dpaP2 e'').2) := by
        unfold TreeCtx.affXR
        rw [hRp (by omega), hRp (by omega)]
      rw [hX]
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [pE, dpaP2, dpa_xr, f03, f14, f25, f36, f41, f51]
  rw [hproj] at hmap
  obtain ⟨t, ht, σ', τ', fl', hmap'⟩ := dpa_m2iso m0p m2p m03 m04 m25 m26 hc
  exact dtB3_wit0 t ht hfs hff hU
    (N2.Catalogue.realizes_map hmap' (N2.Catalogue.realizes_map hmap hR))

end N2.HU
