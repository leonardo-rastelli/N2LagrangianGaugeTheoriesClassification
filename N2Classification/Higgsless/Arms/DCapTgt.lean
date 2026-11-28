import N2Classification.Higgsless.Arms.DCapData
import N2Classification.Higgsless.Cover.ADEDualV

/-!
# The families as targets with a cap (`armD_`)

`capTgt_lists`: a skeleton whose node and edge lists are the base `USp(m)[SO(N)²]`, the chain
`faChN / faChE` of length `j + L` and further nodes `gN` / edges `gE` (shifted by `j`), with
`m = 2j + 22`, `N = j + 13`, is a `CapTgt` with the tail `capRelN p L ++ gN`, `capRelE p (L − 1) ++ gE`
(`p` the parity of `j`).  Instances: `fa_skW`, `fa_skV1`, `fa_skV2`, `fa_skV4`, and (through
`CapTgt.congr`, the paper's constructors `soN`, `bfe` agreeing with `faSo`, `faBf` at even `N`)
`skDn`, `skDnDual`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## List lemmas -/

theorem gd_app_l {α : Type} (l l' : List α) (n : Nat) (d : α) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gd_app_r {α : Type} (l l' : List α) (n : Nat) (d : α) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem gd_map {α β : Type} (f : α → β) (l : List α) (n : Nat) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem gd_range {α : Type} (f : Nat → α) {n u : Nat} (d : α) (h : u < n) :
    ((List.range n).map f).getD u d = f u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

/-! ## The constructors at large `N` -/

theorem faBf_big {N : Nat} (h : 7 ≤ N) (a b : Nat) : faBf N a b = ⟨a, b, .V, .F, true⟩ := by
  unfold faBf faSoR
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem faShE_faBf (o N a b : Nat) : faShE o (faBf N a b) = faBf N (a + o) (b + o) := by
  unfold faBf; split <;> rfl

theorem soK_eq_fa {N : Nat} (h2 : N % 2 = 0) : soK N = faSoK N := by
  unfold soK faSoK
  by_cases a : N = 4
  · rw [if_pos a, if_neg (by omega), if_pos a]
  · by_cases b : N = 6
    · rw [if_neg a, if_pos b, if_neg (by omega), if_neg a, if_neg (by omega), if_pos b]
    · rw [if_neg a, if_neg b, if_neg (by omega), if_neg a, if_neg (by omega), if_neg b,
        if_neg (by omega)]

theorem bfe_eq_fa {N : Nat} (h2 : N % 2 = 0) (a b : Nat) : bfe N a b = faBf N a b := by
  by_cases c4 : N = 4
  · subst c4; rfl
  by_cases c6 : N = 6
  · subst c6; rfl
  unfold bfe faBf soR faSoR
  simp only [if_neg c4, if_neg c6, if_neg (show ¬ N = 3 by omega),
    if_neg (show ¬ (N = 5 ∨ N = 6) by omega)]

/-! ## Chains -/

theorem faChN_len (m len : Nat) : (faChN m len).length = len := by simp [faChN]
theorem faChE_len (m len st root : Nat) : (faChE m len st root).length = len := by simp [faChE]

theorem faChN_gd {m len u : Nat} (h : u < len) :
    (faChN m len).getD u dfltNode =
      (if u % 2 = 0 then faSo (m - 2 * u) 0 else faSp (m - 2 * u - 2) 0) := by
  unfold faChN; rw [gd_range _ _ h]

theorem faChE_gd {m len u : Nat} (h : u < len) :
    (faChE m len 3 0).getD u dE =
      (if u % 2 = 0 then faBf (m - 2 * u) (3 + u) (if u = 0 then 0 else 3 + u - 1)
        else faBf (m - 2 * u + 2) (if u = 0 then 0 else 3 + u - 1) (3 + u)) := by
  unfold faChE; rw [gd_range _ _ h]

/-- The chain nodes below the cap, relative to `j` of parity `p`. -/
def capRelN (p L : Nat) : List Node :=
  (List.range L).map fun q => if (p + q) % 2 = 0 then faSo (22 - 2 * q) 0 else faSp (20 - 2 * q) 0

/-- The chain edges below the cap, relative to `j`. -/
def capRelE (p L : Nat) : List Edge :=
  (List.range L).map fun q =>
    if (p + 1 + q) % 2 = 0 then faBf (20 - 2 * q) (q + 4) (q + 3)
    else faBf (20 - 2 * q + 2) (q + 3) (q + 4)

/-- `CapTgt` only depends on the kinds, the residuals and the edges. -/
theorem CapTgt.congr {T T' : Skeleton} {j : Nat} {tlN : List Node} {tlE : List Edge}
    (h : CapTgt T j tlN tlE) (hn : T'.nodes.length = T.nodes.length)
    (hk : ∀ a, kindAt T' a = kindAt T a)
    (hr : ∀ a, (T'.nodes.getD a dfltNode).residual = (T.nodes.getD a dfltNode).residual)
    (he : T'.edges = T.edges) : CapTgt T' j tlN tlE where
  nlen := by rw [hn]; exact h.nlen
  elen := by rw [he]; exact h.elen
  k0 := by rw [hk, hr]; exact h.k0
  kl := fun l hl => by rw [hk, hr]; exact h.kl l hl
  kc := fun i h1 h2 => by rw [hk, hr]; exact h.kc i h1 h2
  el := fun l hl => by rw [he]; exact h.el l hl
  ec := fun i hi => by rw [he]; exact h.ec i hi
  tn := fun q hq => by rw [hk, hr]; exact h.tn q hq
  te := fun q hq => by rw [he]; exact h.te q hq

/-- **Base, chain and tail lists give a target with a cap.** -/
theorem capTgt_lists {T : Skeleton} {j L p : Nat} (hp : j % 2 = p % 2) (hL : 1 ≤ L)
    (gN : List Node) (gE : List Edge)
    (hTn : T.nodes = ([faSp (2 * j + 22) 0, faSo (j + 13) 0, faSo (j + 13) 0] ++
      faChN (2 * j + 22) (j + L)) ++ gN)
    (hTe : T.edges = ([faBf (j + 13) 1 0, faBf (j + 13) 2 0] ++
      faChE (2 * j + 22) (j + L) 3 0) ++ gE.map (faShE j)) :
    CapTgt T j (capRelN p L ++ gN) (capRelE p (L - 1) ++ gE) := by
  have hrN : (capRelN p L).length = L := by simp [capRelN]
  have hrE : (capRelE p (L - 1)).length = L - 1 := by simp [capRelE]
  have hbl : ([faSp (2 * j + 22) 0, faSo (j + 13) 0, faSo (j + 13) 0] ++
      faChN (2 * j + 22) (j + L)).length = 3 + (j + L) := by
    rw [List.length_append, faChN_len]; rfl
  have hel : ([faBf (j + 13) 1 0, faBf (j + 13) 2 0] ++
      faChE (2 * j + 22) (j + L) 3 0).length = 2 + (j + L) := by
    rw [List.length_append, faChE_len]; rfl
  have hn_b : ∀ a, a < 3 → T.nodes.getD a dfltNode =
      [faSp (2 * j + 22) 0, faSo (j + 13) 0, faSo (j + 13) 0].getD a dfltNode := fun a ha => by
    rw [hTn, gd_app_l _ _ _ _ (by rw [hbl]; omega), gd_app_l _ _ _ _ (by simpa using ha)]
  have hn_c : ∀ u, u < j + L → T.nodes.getD (3 + u) dfltNode =
      (if u % 2 = 0 then faSo (2 * j + 22 - 2 * u) 0 else faSp (2 * j + 22 - 2 * u - 2) 0) :=
    fun u hu => by
      rw [hTn, gd_app_l _ _ _ _ (by rw [hbl]; omega), gd_app_r _ _ _ _ (by simp),
        show 3 + u - [faSp (2 * j + 22) 0, faSo (j + 13) 0, faSo (j + 13) 0].length = u from by
          simp, faChN_gd hu]
  have hn_g : ∀ v, T.nodes.getD (3 + (j + L) + v) dfltNode = gN.getD v dfltNode := fun v => by
    rw [hTn, gd_app_r _ _ _ _ (by rw [hbl]; omega), hbl]
    congr 1; omega
  have he_b : ∀ a, a < 2 → T.edges.getD a dE =
      [faBf (j + 13) 1 0, faBf (j + 13) 2 0].getD a dE := fun a ha => by
    rw [hTe, gd_app_l _ _ _ _ (by rw [hel]; omega), gd_app_l _ _ _ _ (by simpa using ha)]
  have he_c : ∀ u, u < j + L → T.edges.getD (2 + u) dE =
      (if u % 2 = 0 then faBf (2 * j + 22 - 2 * u) (3 + u) (if u = 0 then 0 else 3 + u - 1)
        else faBf (2 * j + 22 - 2 * u + 2) (if u = 0 then 0 else 3 + u - 1) (3 + u)) :=
    fun u hu => by
      rw [hTe, gd_app_l _ _ _ _ (by rw [hel]; omega), gd_app_r _ _ _ _ (by simp),
        show 2 + u - [faBf (j + 13) 1 0, faBf (j + 13) 2 0].length = u from by simp, faChE_gd hu]
  have he_g : ∀ v, v < gE.length →
      T.edges.getD (2 + (j + L) + v) dE = faShE j (gE.getD v dE) := fun v hv => by
    rw [hTe, gd_app_r _ _ _ _ (by rw [hel]; omega), hel,
      show 2 + (j + L) + v - (2 + (j + L)) = v by omega]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hv]; rfl
  have hkind : ∀ a, kindAt T a = (T.nodes.getD a dfltNode).k := fun a => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hTn, List.length_append, hbl, List.length_append, hrN]; omega
  · rw [hTe, List.length_append, hel, List.length_map, List.length_append, hrE]; omega
  · rw [hkind, hn_b 0 (by omega)]
    refine ⟨?_, rfl⟩
    show Kind.fac (.C ((2 * j + 22) / 2)) = _
    congr 2; omega
  · intro l hl
    rw [hkind, hn_b l (by omega)]
    rcases hl with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro i h1 h2
    have := hn_c (i - 1) (by omega)
    rw [show 3 + (i - 1) = i + 2 by omega] at this
    rw [hkind, this]
    by_cases hi : i % 2 = 0
    · rw [if_neg (by omega), if_pos hi]
      refine ⟨?_, rfl⟩
      show Kind.fac (.C ((2 * j + 22 - 2 * (i - 1) - 2) / 2)) = _
      congr 2; omega
    · rw [if_pos (by omega), if_neg hi]
      refine ⟨?_, rfl⟩
      show faSoK (2 * j + 22 - 2 * (i - 1)) = _
      congr 1; omega
  · intro l hl
    rcases hl with rfl | rfl
    · rw [he_b 0 (by omega)]; exact faBf_big (N := j + 13) (by omega) _ _
    · rw [he_b 1 (by omega)]; exact faBf_big (N := j + 13) (by omega) _ _
  · intro i hi
    have := he_c i (by omega)
    rw [show 2 + i = i + 2 by omega] at this
    rw [this]
    have hd : (if i = 0 then 0 else 3 + i - 1) = dV i := by unfold dV; split <;> omega
    rw [hd]
    by_cases h2 : i % 2 = 0
    · rw [if_pos h2, if_pos h2, faBf_big (by omega), show 3 + i = i + 3 by omega]
    · rw [if_neg h2, if_neg h2, faBf_big (by omega), show 3 + i = i + 3 by omega]
  · intro q hq
    rw [List.length_append, hrN] at hq
    by_cases hqL : q < L
    · have := hn_c (j + q) (by omega)
      rw [show 3 + (j + q) = j + 3 + q by omega] at this
      rw [hkind, this, gd_app_l _ _ _ _ (by rw [hrN]; exact hqL)]
      unfold capRelN; rw [gd_range _ _ hqL]
      by_cases h2 : (j + q) % 2 = 0
      · rw [if_pos h2, if_pos (by omega), show 2 * j + 22 - 2 * (j + q) = 22 - 2 * q by omega]
        exact ⟨rfl, rfl⟩
      · rw [if_neg h2, if_neg (by omega),
          show 2 * j + 22 - 2 * (j + q) - 2 = 20 - 2 * q by omega]
        exact ⟨rfl, rfl⟩
    · have := hn_g (q - L)
      rw [show 3 + (j + L) + (q - L) = j + 3 + q by omega] at this
      rw [hkind, this, gd_app_r _ _ _ _ (by rw [hrN]; omega), hrN]
      exact ⟨rfl, rfl⟩
  · intro q hq
    rw [List.length_append, hrE] at hq
    by_cases hqL : q < L - 1
    · have := he_c (j + 1 + q) (by omega)
      rw [show 2 + (j + 1 + q) = j + 3 + q by omega] at this
      rw [this, gd_app_l _ _ _ _ (by rw [hrE]; exact hqL)]
      unfold capRelE; rw [gd_range _ _ hqL]
      rw [if_neg (by omega : ¬ (j + 1 + q = 0))]
      by_cases h2 : (j + 1 + q) % 2 = 0
      · rw [if_pos h2, if_pos (by omega), faShE_faBf,
          show 2 * j + 22 - 2 * (j + 1 + q) = 20 - 2 * q by omega,
          show 3 + (j + 1 + q) = q + 4 + j by omega, show q + 4 + j - 1 = q + 3 + j by omega]
      · rw [if_neg h2, if_neg (by omega), faShE_faBf,
          show 2 * j + 22 - 2 * (j + 1 + q) + 2 = 20 - 2 * q + 2 by omega,
          show 3 + (j + 1 + q) = q + 4 + j by omega, show q + 4 + j - 1 = q + 3 + j by omega]
    · have := he_g (q - (L - 1)) (by omega)
      rw [show 2 + (j + L) + (q - (L - 1)) = j + 3 + q by omega] at this
      rw [this, gd_app_r _ _ _ _ (by rw [hrE]; omega), hrE]

/-! ## The families -/

theorem capTgt_W (q : Nat) : CapTgt (fa_skW (q + 5)) (2 * q) capTlW.1 capTlW.2 := by
  have e : CapTgt (fa_skW (q + 5)) (2 * q) (capRelN 0 7 ++ [faSp 6 6])
      (capRelE 0 (7 - 1) ++ [⟨9, 10, .V, .F, true⟩]) := by
    refine capTgt_lists (by omega) (by omega) _ _ ?_ ?_
    · show ([faSp (4 * (q + 5) + 2) 0, faSo (2 * (q + 5) + 3) 0, faSo (2 * (q + 5) + 3) 0] ++
        faChN (4 * (q + 5) + 2) (2 * (q + 5) - 3)) ++ [faSp 6 6] = _
      rw [show 4 * (q + 5) + 2 = 2 * (2 * q) + 22 by omega,
        show 2 * (q + 5) + 3 = 2 * q + 13 by omega, show 2 * (q + 5) - 3 = 2 * q + 7 by omega]
    · show ([faBf (2 * (q + 5) + 3) 1 0, faBf (2 * (q + 5) + 3) 2 0] ++
        faChE (4 * (q + 5) + 2) (2 * (q + 5) - 3) 3 0) ++
        [faBf 10 (faTip (2 * (q + 5) - 3)) (2 * (q + 5))] = _
      rw [show 4 * (q + 5) + 2 = 2 * (2 * q) + 22 by omega,
        show 2 * (q + 5) + 3 = 2 * q + 13 by omega, show 2 * (q + 5) - 3 = 2 * q + 7 by omega]
      congr 1
      show [faBf 10 (faTip (2 * q + 7)) (2 * (q + 5))] = [faShE (2 * q) ⟨9, 10, .V, .F, true⟩]
      unfold faTip
      rw [if_neg (by omega), faBf_big (by omega)]
      simp only [faShE]
      congr 2 <;> omega
  exact e

theorem faDBase_len (m N len : Nat) : (faDBase m N len).nodes.length = 3 + len := by
  unfold faDBase; rw [List.length_append, faChN_len]; rfl

theorem capTgt_V1 (q : Nat) : CapTgt (fa_skV1 (q + 6)) (2 * q + 1) capTlV1.1 capTlV1.2 := by
  have e : CapTgt (fa_skV1 (q + 6)) (2 * q + 1) (capRelN 1 5 ++ [faSo 12 16])
      (capRelE 1 (5 - 1) ++ [⟨8, 7, .V, .F, true⟩]) := by
    refine capTgt_lists (by omega) (by omega) _ _ ?_ ?_
    · show ([faSp (4 * (q + 6)) 0, faSo (2 * (q + 6) + 2) 0, faSo (2 * (q + 6) + 2) 0] ++
        faChN (4 * (q + 6)) (2 * (q + 6) - 6)) ++ [faSo 12 16] = _
      rw [show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega,
        show 2 * (q + 6) - 6 = 2 * q + 1 + 5 by omega]
    · show ([faBf (2 * (q + 6) + 2) 1 0, faBf (2 * (q + 6) + 2) 2 0] ++
        faChE (4 * (q + 6)) (2 * (q + 6) - 6) 3 0) ++
        [faBf 12 (2 * (q + 6) - 3) (faTip (2 * (q + 6) - 6))] = _
      rw [show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega,
        show 2 * (q + 6) - 6 = 2 * q + 1 + 5 by omega]
      congr 1
      show [faBf 12 (2 * (q + 6) - 3) (faTip (2 * q + 1 + 5))] =
        [faShE (2 * q + 1) ⟨8, 7, .V, .F, true⟩]
      unfold faTip
      rw [if_neg (by omega), faBf_big (by omega)]
      simp only [faShE]
      congr 2 <;> omega
  exact e

theorem capTgt_V2 (q : Nat) : CapTgt (fa_skV2 (q + 6)) (2 * q + 1) capTlV2.1 capTlV2.2 := by
  have e : CapTgt (fa_skV2 (q + 6)) (2 * q + 1) (capRelN 1 5 ++ [faSo 12 8, faSp 4 0])
      (capRelE 1 (5 - 1) ++ [⟨8, 7, .V, .F, true⟩, ⟨8, 9, .V, .F, true⟩]) := by
    refine capTgt_lists (by omega) (by omega) _ _ ?_ ?_
    · show ([faSp (4 * (q + 6)) 0, faSo (2 * (q + 6) + 2) 0, faSo (2 * (q + 6) + 2) 0] ++
        faChN (4 * (q + 6)) (2 * (q + 6) - 6)) ++ [faSo 12 8, faSp 4 0] = _
      rw [show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega,
        show 2 * (q + 6) - 6 = 2 * q + 1 + 5 by omega]
    · show ([faBf (2 * (q + 6) + 2) 1 0, faBf (2 * (q + 6) + 2) 2 0] ++
        faChE (4 * (q + 6)) (2 * (q + 6) - 6) 3 0) ++
        [faBf 12 (2 * (q + 6) - 3) (faTip (2 * (q + 6) - 6)),
          faShE (faDBase (4 * (q + 6)) (2 * (q + 6) + 2) (2 * (q + 6) - 6)).nodes.length
            (faBf 12 0 1)] = _
      rw [faDBase_len, show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega,
        show 2 * (q + 6) - 6 = 2 * q + 1 + 5 by omega]
      congr 1
      show [faBf 12 (2 * (q + 6) - 3) (faTip (2 * q + 1 + 5)),
          faShE (3 + (2 * q + 1 + 5)) (faBf 12 0 1)] =
        [faShE (2 * q + 1) ⟨8, 7, .V, .F, true⟩, faShE (2 * q + 1) ⟨8, 9, .V, .F, true⟩]
      unfold faTip
      rw [if_neg (by omega), faBf_big (N := 12) (by omega), faBf_big (N := 12) (by omega)]
      simp only [faShE]
      rw [show 2 * (q + 6) - 3 = 8 + (2 * q + 1) by omega,
        show 2 + (2 * q + 1 + 5) = 7 + (2 * q + 1) by omega,
        show 0 + (3 + (2 * q + 1 + 5)) = 8 + (2 * q + 1) by omega,
        show 1 + (3 + (2 * q + 1 + 5)) = 9 + (2 * q + 1) by omega]
  exact e

theorem capTgt_V4 (q : Nat) (b : Bool) :
    CapTgt (fa_skV4 (q + 6) b) (2 * q + 1) (capTlV4 b).1 (capTlV4 b).2 := by
  have e : CapTgt (fa_skV4 (q + 6) b) (2 * q + 1)
      (capRelN 1 6 ++ [faSp 8 0, faSo7, faSu2 (if b then 0 else 1)])
      (capRelE 1 (6 - 1) ++ [⟨8, 9, .V, .F, true⟩, ⟨10, 9, .S, .F, true⟩,
        ⟨10, 11, if b then .S else .V, .F, true⟩]) := by
    refine capTgt_lists (by omega) (by omega) _ _ ?_ ?_
    · show ([faSp (4 * (q + 6)) 0, faSo (2 * (q + 6) + 2) 0, faSo (2 * (q + 6) + 2) 0] ++
        faChN (4 * (q + 6)) (2 * (q + 6) - 5)) ++ [faSp 8 0, faSo7, faSu2 (if b then 0 else 1)] = _
      rw [show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega,
        show 2 * (q + 6) - 5 = 2 * q + 1 + 6 by omega]
    · show ([faBf (2 * (q + 6) + 2) 1 0, faBf (2 * (q + 6) + 2) 2 0] ++
        faChE (4 * (q + 6)) (2 * (q + 6) - 5) 3 0) ++
        [faBf 12 (faTip (2 * (q + 6) - 5)) (2 * (q + 6) - 2),
          faShE (faDBase (4 * (q + 6)) (2 * (q + 6) + 2) (2 * (q + 6) - 5)).nodes.length
            ⟨1, 0, .S, .F, true⟩,
          faShE (faDBase (4 * (q + 6)) (2 * (q + 6) + 2) (2 * (q + 6) - 5)).nodes.length
            ⟨1, 2, if b then .S else .V, .F, true⟩] = _
      rw [faDBase_len, show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega,
        show 2 * (q + 6) - 5 = 2 * q + 1 + 6 by omega]
      congr 1
      show [faBf 12 (faTip (2 * q + 1 + 6)) (2 * (q + 6) - 2),
          faShE (3 + (2 * q + 1 + 6)) ⟨1, 0, .S, .F, true⟩,
          faShE (3 + (2 * q + 1 + 6)) ⟨1, 2, if b then .S else .V, .F, true⟩] =
        [faShE (2 * q + 1) ⟨8, 9, .V, .F, true⟩, faShE (2 * q + 1) ⟨10, 9, .S, .F, true⟩,
          faShE (2 * q + 1) ⟨10, 11, if b then .S else .V, .F, true⟩]
      unfold faTip
      rw [if_neg (by omega), faBf_big (N := 12) (by omega)]
      simp only [faShE]
      rw [show 2 + (2 * q + 1 + 6) = 8 + (2 * q + 1) by omega,
        show 2 * (q + 6) - 2 = 9 + (2 * q + 1) by omega,
        show 1 + (3 + (2 * q + 1 + 6)) = 10 + (2 * q + 1) by omega,
        show 0 + (3 + (2 * q + 1 + 6)) = 9 + (2 * q + 1) by omega,
        show 2 + (3 + (2 * q + 1 + 6)) = 11 + (2 * q + 1) by omega]
  exact e

/-! ## The regular member and the dual frame -/

theorem kind_of_map {T T' : Skeleton}
    (h : T'.nodes.map (fun x : Node => (x.k, x.residual)) = T.nodes.map (fun x : Node => (x.k, x.residual))) :
    T'.nodes.length = T.nodes.length ∧ (∀ a, kindAt T' a = kindAt T a) ∧
    (∀ a, (T'.nodes.getD a dfltNode).residual = (T.nodes.getD a dfltNode).residual) := by
  have hl := congrArg List.length h
  rw [List.length_map, List.length_map] at hl
  have hp : ∀ a, ((T'.nodes.getD a dfltNode).k, (T'.nodes.getD a dfltNode).residual) =
      ((T.nodes.getD a dfltNode).k, (T.nodes.getD a dfltNode).residual) := fun a => by
    have := congrArg (fun l => l.getD a ((fun x : Node => (x.k, x.residual)) dfltNode)) h
    simp only [gd_map] at this
    exact this
  exact ⟨hl, fun a => (Prod.mk.inj (hp a)).1, fun a => (Prod.mk.inj (hp a)).2⟩

theorem range_map_dropLast {α : Type} (f : Nat → α) (n : Nat) :
    ((List.range (n + 1)).map f).dropLast = (List.range n).map f := by
  rw [List.range_succ, List.map_append]
  exact List.dropLast_concat

theorem dnCh_map (k len : Nat) :
    ((List.range len).map fun u =>
      if u % 2 = 0 then soN (4 * k - 2 * u) else spN (4 * k - 2 * u - 2)).map
        (fun x : Node => (x.k, x.residual)) =
    (faChN (4 * k) len).map (fun x : Node => (x.k, x.residual)) := by
  unfold faChN
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  by_cases h : u % 2 = 0
  · rw [if_pos h, if_pos h]
    show (soK (4 * k - 2 * u), 0) = (faSoK (4 * k - 2 * u), 0)
    rw [soK_eq_fa (by omega)]
  · rw [if_neg h, if_neg h]; rfl

theorem dnChE_eq (k len : Nat) :
    ((List.range len).map fun u =>
      if u % 2 = 0 then bfe (4 * k - 2 * u) (3 + u) (if u = 0 then 0 else 2 + u)
      else bfe (4 * k - 2 * u + 2) (2 + u) (3 + u)) = faChE (4 * k) len 3 0 := by
  unfold faChE
  apply List.map_congr_left
  intro u _
  by_cases h : u % 2 = 0
  · rw [if_pos h, if_pos h, bfe_eq_fa (by omega)]
    congr 1; split <;> omega
  · rw [if_neg h, if_neg h, bfe_eq_fa (by omega), if_neg (by omega)]
    congr 1; omega

/-- The fa-form skeleton with base, chain of length `j + L` and tail lists. -/
def capT0 (j L : Nat) (gN : List Node) (gE : List Edge) : Skeleton :=
  ⟨([faSp (2 * j + 22) 0, faSo (j + 13) 0, faSo (j + 13) 0] ++ faChN (2 * j + 22) (j + L)) ++ gN,
   ([faBf (j + 13) 1 0, faBf (j + 13) 2 0] ++ faChE (2 * j + 22) (j + L) 3 0) ++
     gE.map (faShE j)⟩

theorem capTgt_Dn (q : Nat) : CapTgt (skDn (q + 6)) (2 * q + 1) capTlDn.1 capTlDn.2 := by
  have e : CapTgt (capT0 (2 * q + 1) 10 [] []) (2 * q + 1)
      (capRelN 1 10 ++ []) (capRelE 1 (10 - 1) ++ []) :=
    capTgt_lists (by omega) (by omega) _ _ rfl rfl
  have e' : CapTgt (skDn (q + 6)) (2 * q + 1) (capRelN 1 10 ++ []) (capRelE 1 (10 - 1) ++ []) := by
    have hm : (skDn (q + 6)).nodes.map (fun x : Node => (x.k, x.residual)) =
        (capT0 (2 * q + 1) 10 [] []).nodes.map (fun x : Node => (x.k, x.residual)) := by
      show ([spN (4 * (q + 6)), soN (2 * (q + 6) + 2), soN (2 * (q + 6) + 2)] ++
        dnChainNodes (q + 6)).map (fun x : Node => (x.k, x.residual)) =
        (([faSp (2 * (2 * q + 1) + 22) 0, faSo (2 * q + 1 + 13) 0, faSo (2 * q + 1 + 13) 0] ++
          faChN (2 * (2 * q + 1) + 22) (2 * q + 1 + 10)) ++ []).map (fun x : Node => (x.k, x.residual))
      rw [List.append_nil, List.map_append, List.map_append]
      unfold dnChainNodes
      rw [dnCh_map, show 2 * (q + 6) - 1 = 2 * q + 1 + 10 by omega,
        show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega]
      congr 1
      show [(Kind.fac (.C ((2 * (2 * q + 1) + 22) / 2)), 0), (soK (2 * q + 1 + 13), 0),
        (soK (2 * q + 1 + 13), 0)] = [(Kind.fac (.C ((2 * (2 * q + 1) + 22) / 2)), 0),
          (faSoK (2 * q + 1 + 13), 0), (faSoK (2 * q + 1 + 13), 0)]
      rw [soK_eq_fa (by omega)]
    obtain ⟨h1, h2, h3⟩ := kind_of_map hm
    refine e.congr h1 h2 h3 ?_
    show [bfe (2 * (q + 6) + 2) 1 0, bfe (2 * (q + 6) + 2) 2 0] ++ dnChainEdges (q + 6) =
      ([faBf (2 * q + 1 + 13) 1 0, faBf (2 * q + 1 + 13) 2 0] ++
        faChE (2 * (2 * q + 1) + 22) (2 * q + 1 + 10) 3 0) ++ ([] : List Edge).map (faShE (2 * q + 1))
    unfold dnChainEdges
    rw [dnChE_eq, bfe_eq_fa (by omega), bfe_eq_fa (by omega), List.map_nil, List.append_nil,
      show 2 * (q + 6) - 1 = 2 * q + 1 + 10 by omega,
      show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
      show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega]
  exact e'

theorem capTgt_Dual (q : Nat) :
    CapTgt (N2.Higgsless.skDnDual (q + 6)) (2 * q + 1) capTlDual.1 capTlDual.2 := by
  have e : CapTgt (capT0 (2 * q + 1) 9 [faSu2 0, faSu2 0]
        [⟨11, 12, .L2, .F, true⟩, ⟨12, 13, .F, .adj, true⟩]) (2 * q + 1)
      (capRelN 1 9 ++ [faSu2 0, faSu2 0])
      (capRelE 1 (9 - 1) ++ [⟨11, 12, .L2, .F, true⟩, ⟨12, 13, .F, .adj, true⟩]) :=
    capTgt_lists (by omega) (by omega) _ _ rfl rfl
  have e' : CapTgt (N2.Higgsless.skDnDual (q + 6)) (2 * q + 1) (capRelN 1 9 ++ [faSu2 0, faSu2 0])
      (capRelE 1 (9 - 1) ++ [⟨11, 12, .L2, .F, true⟩, ⟨12, 13, .F, .adj, true⟩]) := by
    have hm : (N2.Higgsless.skDnDual (q + 6)).nodes.map (fun x : Node => (x.k, x.residual)) =
        (capT0 (2 * q + 1) 9 [faSu2 0, faSu2 0]
          [⟨11, 12, .L2, .F, true⟩, ⟨12, 13, .F, .adj, true⟩]).nodes.map
            (fun x : Node => (x.k, x.residual)) := by
      show (([spN (4 * (q + 6)), soN (2 * (q + 6) + 2), soN (2 * (q + 6) + 2)] ++
        (dnChainNodes (q + 6)).dropLast) ++ [N2.Higgsless.su2N, N2.Higgsless.su2N]).map
          (fun x : Node => (x.k, x.residual)) =
        (([faSp (2 * (2 * q + 1) + 22) 0, faSo (2 * q + 1 + 13) 0, faSo (2 * q + 1 + 13) 0] ++
          faChN (2 * (2 * q + 1) + 22) (2 * q + 1 + 9)) ++ [faSu2 0, faSu2 0]).map
            (fun x : Node => (x.k, x.residual))
      unfold dnChainNodes
      rw [show 2 * (q + 6) - 1 = 2 * q + 1 + 9 + 1 by omega, range_map_dropLast,
        List.map_append, List.map_append, List.map_append, List.map_append, dnCh_map,
        show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega,
        show 2 * (q + 6) + 2 = 2 * q + 1 + 13 by omega]
      congr 2
      show [(Kind.fac (.C ((2 * (2 * q + 1) + 22) / 2)), 0), (soK (2 * q + 1 + 13), 0),
        (soK (2 * q + 1 + 13), 0)] = [(Kind.fac (.C ((2 * (2 * q + 1) + 22) / 2)), 0),
          (faSoK (2 * q + 1 + 13), 0), (faSoK (2 * q + 1 + 13), 0)]
      rw [soK_eq_fa (by omega)]
    obtain ⟨h1, h2, h3⟩ := kind_of_map hm
    refine e.congr h1 h2 h3 ?_
    show ([bfe (2 * (q + 6) + 2) 1 0, bfe (2 * (q + 6) + 2) 2 0] ++
        (dnChainEdges (q + 6)).dropLast) ++
        [⟨2 * (q + 6), 2 * (q + 6) + 1, .L2, .F, true⟩,
          ⟨2 * (q + 6) + 1, 2 * (q + 6) + 2, .F, .adj, true⟩] =
      ([faBf (2 * q + 1 + 13) 1 0, faBf (2 * q + 1 + 13) 2 0] ++
        faChE (2 * (2 * q + 1) + 22) (2 * q + 1 + 9) 3 0) ++
        ([⟨11, 12, .L2, .F, true⟩, ⟨12, 13, .F, .adj, true⟩] : List Edge).map (faShE (2 * q + 1))
    unfold dnChainEdges
    rw [show 2 * (q + 6) - 1 = 2 * q + 1 + 9 + 1 by omega, range_map_dropLast, dnChE_eq,
      bfe_eq_fa (by omega), bfe_eq_fa (by omega),
      show 4 * (q + 6) = 2 * (2 * q + 1) + 22 by omega]
    simp only [List.map_cons, List.map_nil, faShE]
    rw [show 2 * (q + 6) + 2 = 13 + (2 * q + 1) by omega,
      show 2 * (q + 6) + 1 = 12 + (2 * q + 1) by omega,
      show 2 * (q + 6) = 11 + (2 * q + 1) by omega,
      show 2 * q + 1 + 13 = 13 + (2 * q + 1) by omega]
  exact e'

end N2.HU
