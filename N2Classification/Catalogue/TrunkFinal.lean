import N2Classification.Catalogue.TrunkEnd

/-!
# Census C7: plateaus of the effective graph are `SO(8) – USp(6)` trunks with an exotic end

Work on the effective graph `effW` (2-gons plus virtual `SO(4)` nodes, `Semisimple/CatEff.lean`)
with the clean labels `Yc`, restricted to the effective component of a plateau.

* `content_cq_eff`: `(effW, Yc)` is a clean quiver (census C4').
* `edgeW_of_eff`: effective edges between equal labels are 2-gons (virtual edges join the label
  `2` of an `SU(2)` leg to the label `3`/`4` of a `USp(4)`).
* `trunk_tedge`: an effective trunk vertex `u` is a trunk vertex of the 2-gon graph, so each of
  its two 2-gons is of a type `TEdge c` (`trunk_edge_types`).
* **`end_exotic`**: an end vertex `v` (trunk neighbour `u`) with the clean shape (E2), (E1) or
  the double defect has `c = 6`, `v = SO(8)`, `u = USp(6)` joined by `½(8, 6)`, and `v` is one
  of the five exotic ends (`ExoticEnd`): kernel checks `e2_read`, `e1_read`, `dd_none` of
  `Catalogue/TrunkEndCheck.lean` applied to the typed effective edges (`eff_edgeT`) with the
  true per-edge costs (`vsum`).
* `trunk_types`: then every label-`6` vertex of the component is a `USp(6)` or an `SO(8)`, and
  every 2-gon at a trunk vertex is the half-bifundamental `½(8, 6)`.
* **`plateau_trunk_family`** (main theorem).
-/

namespace N2
namespace Semisimple
namespace Trunk

open Quiver (fsum Reach)
open Quiver.CleanTrunk Quiver.SOUSpTrunk

theorem lsum_nil' : lsum [] = 0 := rfl

/-- **The exotic ends** (the first five of `Catalogue.so8Ends`), as typed local data of the
effective graph at the end vertex `v` with trunk neighbour `u`. -/
def ExoticEnd (fs : List Factor) (c : List SHyper) (v u : Nat) : Prop :=
  Yc fs c v = 6 ∧ fs.getD v .G2 = .D 4 ∧ fs.getD u .G2 = .C 3 ∧
  (∃ h ∈ c, Gon2 (gaugeOf fs) h v u ∧ h.half = true) ∧
  ((∃ x₁ x₂ x₃, [u, x₁, x₂, x₃].Nodup ∧ NbIn fs.length (effW fs c) v [u, x₁, x₂, x₃] ∧
      ∀ x ∈ [x₁, x₂, x₃], Leaf fs.length (effW fs c) x v ∧
        ∃ h ∈ c, EdgeT fs c v x h (.r (.soV 8)) (.r (.uspF 1)) true) ∨
   (∃ x₁ x₂ g, x₁ ≠ x₂ ∧ x₁ ≠ u ∧ x₂ ≠ u ∧ g ≠ v ∧
      NbIn fs.length (effW fs c) v [u, x₁, x₂] ∧ Leaf fs.length (effW fs c) x₁ v ∧
      (∃ h ∈ c, EdgeT fs c v x₁ h (.r (.soV 8)) (.r (.uspF 1)) true) ∧
      (∃ h ∈ c, EdgeT fs c v x₂ h (.r (.soV 8)) (.r (.uspF 2)) true) ∧
      NbIn fs.length (effW fs c) x₂ [v, g] ∧
      ∃ h ∈ c, ∃ a b hf, EdgeT fs c x₂ g h a b hf ∧ tailE a b hf = true ∧
        (Leaf fs.length (effW fs c) g x₂ ∨
          (a = .r (.soV 5) ∧ b = .r (.uspF 1) ∧ hf = true ∧ ∃ k, k ≠ x₂ ∧
            NbIn fs.length (effW fs c) g [x₂, k] ∧ Leaf fs.length (effW fs c) k g ∧
            ∃ h' ∈ c, ∃ a' b' hf', EdgeT fs c g k h' a' b' hf' ∧ so3E a' b' hf' = true))))

/-! ## The trunk factors -/

theorem roles_C3 {w : List Nat} {r : Role} (h : r ∈ roles (.C 3) w) : r = .uspF 3 := by
  have ho := role_of_other h
  cases r with
  | suF N => obtain ⟨n, hf, -⟩ := role_of_suF h; cases hf
  | uspF m =>
    rcases role_of_uspF h with ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · cases hf; rfl
    · cases hf
    · cases hf
  | soV N =>
    rcases role_of_soV h with ⟨n, hf, -⟩ | ⟨n, hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ <;> cases hf
  | so7S => cases ho.1 rfl
  | so9S => cases ho.2.1 rfl
  | g2F => cases ho.2.2.1 rfl
  | su3Adj => cases ho.2.2.2 rfl

theorem roles_D4 {w : List Nat} {r : Role} (h : r ∈ roles (.D 4) w) : r = .soV 8 := by
  have ho := role_of_other h
  cases r with
  | suF N => obtain ⟨n, hf, -⟩ := role_of_suF h; cases hf
  | uspF m =>
    rcases role_of_uspF h with ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ <;> cases hf
  | soV N =>
    rcases role_of_soV h with ⟨n, hf, -⟩ | ⟨n, hf, hN, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
    · cases hf
    · cases hf; rw [hN]
    · cases hf
    · cases hf
    · cases hf
  | so7S => cases ho.1 rfl
  | so9S => cases ho.2.1 rfl
  | g2F => cases ho.2.2.1 rfl
  | su3Adj => cases ho.2.2.2 rfl

theorem fac_soV8 {f : Factor} {w : List Nat} (h : Role.soV 8 ∈ roles f w) : f = .D 4 := by
  rcases role_of_soV h with ⟨n, -, hn, -⟩ | ⟨n, hf, hn, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
  · omega
  · rw [hf, show n = 4 by omega]
  all_goals omega

theorem fac_uspF3 {f : Factor} {w : List Nat} (h : Role.uspF 3 ∈ roles f w) : f = .C 3 := by
  rcases role_of_uspF h with ⟨hf, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
  · exact hf
  · omega
  · omega

/-- The trunk factors: `USp(6)` or `SO(8)`. -/
def Good (f : Factor) : Prop := f = .C 3 ∨ f = .D 4

/-- A `TEdge 6` from a `USp(6)` or an `SO(8)` is the half-bifundamental `½(8, 6)`. -/
theorem tedge_good {f f' : Factor} {w w' : List Nat} {ra rb : Role} {hf : Bool}
    (hg : Good f) (hra : ra ∈ roles f w) (hrb : rb ∈ roles f' w') (ht : TEdge 6 ra rb hf) :
    hf = true ∧ ((f = .C 3 ∧ f' = .D 4) ∨ (f = .D 4 ∧ f' = .C 3)) := by
  rcases hg with rfl | rfl
  · have := roles_C3 hra; subst this
    cases rb <;> simp only [TEdge] at ht <;> try omega
    rename_i N
    obtain ⟨hN, -, hh⟩ | ⟨h3, -⟩ := ht
    · subst hN; exact ⟨hh, Or.inl ⟨rfl, fac_soV8 hrb⟩⟩
    · omega
  · have := roles_D4 hra; subst this
    cases rb <;> simp only [TEdge] at ht <;> try omega
    rename_i m
    obtain ⟨-, hm, hh⟩ := ht
    rw [show m = 3 by omega] at hrb
    exact ⟨hh, Or.inr ⟨rfl, fac_uspF3 hrb⟩⟩

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- Census C4': the effective graph with the clean labels is a clean quiver. -/
theorem content_cq_eff : CQ fs.length (effW fs c) (Yc fs c) where
  symm := effW_symm fs c
  supp := effW_supp fs c
  lo := fun i _ => Yc_pos fs c i
  lo1 := fun _ hi e => eff_deg_le_one hfs hv hc hi e
  bal := fun _ hi => eff_bal hfs hv hc hi

/-- Virtual edges join different labels. -/
theorem triW_lab {i j : Nat} (hp : 0 < triW fs c i j) : Yc fs c i ≠ Yc fs c j := by
  obtain ⟨h, hh, e | e⟩ := triW_pos hp
  · have := (t3_Yc hfs hv hc hh e.choose_spec).1
    obtain ⟨e1, -⟩ := Yc_U4 fs c j e.U4
    rw [e1] at *; split <;> omega
  · have := (t3_Yc hfs hv hc hh e.choose_spec).1
    obtain ⟨e1, -⟩ := Yc_U4 fs c i e.U4
    rw [e1] at *; split <;> omega

theorem edgeW_of_eff {i j : Nat} (hp : 0 < effW fs c i j) (he : Yc fs c i = Yc fs c j) :
    0 < edgeW fs c i j := by
  unfold effW at hp
  by_cases h : 0 < triW fs c i j
  · exact absurd he (triW_lab hfs hv hc h)
  · omega

/-- An effective trunk vertex is a 2-gon trunk vertex; its 2-gons are of type `TEdge c`. -/
theorem trunk_tedge {y u v : Nat} (hT : TrunkV fs.length (effW fs c) (Yc fs c) y u)
    (hA : 0 < effW fs c u v) (hy : Yc fs c v = y) :
    ∃ h ∈ c, Gon2 (gaugeOf fs) h u v ∧ ∃ ra ∈ roles (fs.getD u .G2) (wAt h u),
      ∃ rb ∈ roles (fs.getD v .G2) (wAt h v), TEdge y ra rb h.half := by
  obtain ⟨hyu, u₁, u₂, hu₁, hu₂, hne, h1, h2, e1, e2, hN, -⟩ := hT
  have hu : u < fs.length := (effW_supp fs c u v hA).1
  have h1' := edgeW_of_eff hfs hv hc h1 (by omega)
  have h2' := edgeW_of_eff hfs hv hc h2 (by omega)
  have hAe := edgeW_of_eff hfs hv hc hA (by omega)
  obtain ⟨h, hh, g⟩ := edgeW_pos hAe
  refine ⟨h, hh, g, ?_⟩
  have := trunk_edge_types hfs hv hc hu hu₁ hu₂ hne h1' h2' (by omega) (by omega) hh g
  rw [hyu] at this; exact this

/-- A typed neighbour of `v` gives the data `NbD` of the kernel check. -/
theorem nbd_of {v x ymax : Nat} {h : SHyper} {a b : EEnd} {hf : Bool} (hh : h ∈ c)
    (hx : x < fs.length) (E : EdgeT fs c v x h a b hf) (hY : Yc fs c v ≤ 12)
    (hlt : Yc fs c x < ymax) (hm : ymax ≤ 13) :
    NbD (Yc fs c v) (cmc fs c v) (fkey (fs.getD v .G2)) ymax a b hf (Yc fs c x) (cmc fs c x) := by
  have hs := vsum hfs hv hc hx (l := [(h, ecost b a hf)]) (by simp)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨hh, E.costb⟩)
  simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at hs
  exact ⟨ok_mem E.oka E.reala hY, E.oka, E.keya, ok_mem E.okb E.realb (by omega), E.ok, hlt,
    Yc_pos fs c x, cm_mem (cmc_cases (fs := fs) (c := c) x), E.okb, by rw [E.budb]; exact hs⟩

/-- The true cost of a 2-gon in terms of its roles. -/
theorem gon_cost {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) {ra rb : Role}
    (hra : ra ∈ roles (fs.getD a .G2) (wAt h a)) (hrb : rb ∈ roles (fs.getD b .G2) (wAt h b)) :
    budF (fs.getD a .G2) * contribAt (gaugeOf fs) a h =
      (fs.getD a .G2).data.target * ecost (.r ra) (.r rb) h.half := by
  have hl := len_gaugeOf fs
  have ca := contrib_role hfs hv hc hh g hra hrb
  have ba := role_bud (fac_adm hfs hv hc (hl ▸ g.2.1)) hra
  have hm : mulH h = if h.half then 1 else 2 := rfl
  simp only [ecost]; rw [← ba, ← hm]
  calc ra.κ * ra.ell * contribAt (gaugeOf fs) a h
      = ra.ell * (ra.κ * contribAt (gaugeOf fs) a h) := by ac_rfl
    _ = _ := by rw [ca]; ac_rfl

/-- The true balance over effective edges to distinct neighbours. -/
theorem vsumR {a : Nat} (ha : a < fs.length) (l : List (SHyper × Nat × Nat))
    (hnd : (l.map fun p => p.2.1).Nodup)
    (hl : ∀ p ∈ l, p.1 ∈ c ∧ Rel fs p.1 a p.2.1 ∧
      budF (fs.getD a .G2) * contribAt (gaugeOf fs) a p.1 = (fs.getD a .G2).data.target * p.2.2) :
    lsum (l.map fun p => p.2.2) ≤ budF (fs.getD a .G2) := by
  have hnd' : ((l.map fun p => (p.1, p.2.2)).map Prod.fst).Nodup := by
    rw [List.map_map]
    clear ha
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
      refine ⟨fun ⟨q, hq, he⟩ => hnd.1 ⟨q, hq, ?_⟩, ih hnd.2 (fun q hq => hl q (List.mem_cons_of_mem _ hq))⟩
      have hp := hl p List.mem_cons_self
      have hq' := hl q (List.mem_cons_of_mem _ hq)
      simp only [Function.comp] at he
      exact rel_inj hfs hv hc hp.1 (he ▸ hq'.2.1) hp.2.1
  have := vsum hfs hv hc ha hnd' (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hl q hq).1, (hl q hq).2.2⟩)
  rw [List.map_map] at this
  exact this

omit hfs hv hc in
theorem ne_of_lab {i j : Nat} (h : Yc fs c i ≠ Yc fs c j) : i ≠ j := fun e => h (e ▸ rfl)

/-- **The non-`Forky` end of a non-Dynkin plateau is exotic.** Let `v` be an end vertex of
label `y` (`4 ≤ y ≤ 10`) of the effective graph, `u` its label-`y` neighbour, a trunk vertex, and
let `v` have the clean shape (E2), (E1) or the double defect. Then `y = 6` and `v` is one of the
five exotic `SO(8)` ends, joined to the `USp(6)` `u` by `½(8, 6)`. -/
theorem end_exotic {y v u : Nat} (hvl : v < fs.length) (hul : u < fs.length)
    (hE : EndV fs.length (effW fs c) (Yc fs c) y v) (hAu : 0 < effW fs c v u)
    (huc : Yc fs c u = y) (hT : TrunkV fs.length (effW fs c) (Yc fs c) y u) (h4 : 4 ≤ y)
    (h10 : y ≤ 10)
    (hS : EndE2 fs.length (effW fs c) (Yc fs c) v u ∨ EndE1 fs.length (effW fs c) (Yc fs c) v u ∨
      EndDD fs.length (effW fs c) (Yc fs c) v u) :
    y = 6 ∧ ExoticEnd fs c v u := by
  have hl := len_gaugeOf fs
  obtain ⟨hvy, u', hu', hAu', hu'y, hbelow⟩ := hE
  have huu : u = u' := Classical.byContradiction fun hne => by
    have := hbelow u hul hAu hne; omega
  subst huu
  have hlow : ∀ x, x < fs.length → 0 < effW fs c v x → x ≠ u → Yc fs c x < y := hbelow
  -- the trunk edge
  obtain ⟨k0, hk0, g0, ru, hru, rv, hrv, ht⟩ :=
    trunk_tedge hfs hv hc hT (by rw [effW_symm]; exact hAu) hvy
  have hfv := fac_adm hfs hv hc hvl
  have hfu := fac_adm hfs hv hc hul
  have ownv := (own_ok hfs hv hc hk0 g0.symm hrv hru).1
  have ownu := (own_ok hfs hv hc hk0 g0 hru hrv).1
  have rv_mem : rv ∈ allR := ownB_mem (ownB_of ownv) (role_real hfv hrv) (by omega)
  have ru_mem : ru ∈ allR := ownB_mem (ownB_of ownu) (role_real hfu hru) (by omega)
  have ht' := tedgeB_of ht
  have hcm := cm_mem (cmc_cases (fs := fs) (c := c) v)
  have hov : ownB rv y (cmc fs c v) = true := hvy ▸ ownB_of ownv
  have cost0 := gon_cost hfs hv hc hk0 g0.symm hrv hru
  have hbud := role_bud hfv hrv
  have hkey := role_key hfv hrv
  have r0 : Rel fs k0 v u := Or.inl g0.symm
  -- typed neighbours of `v`
  have nb : ∀ x, x < fs.length → 0 < effW fs c v x → x ≠ u →
      ∃ h ∈ c, ∃ a b hf, EdgeT fs c v x h a b hf ∧
        NbD y (cmc fs c v) (rkey rv) y a b hf (Yc fs c x) (cmc fs c x) := by
    intro x hx hA hxu
    obtain ⟨h, hh, a, b, hf, E⟩ := eff_edgeT hfs hv hc hA
    refine ⟨h, hh, a, b, hf, E, ?_⟩
    have := nbd_of hfs hv hc hh hx E (by omega) (hlow x hx hA hxu) (by omega)
    rw [hvy, ← hkey] at this; exact this
  -- conclusions on the factors
  have conc : concV y (rv.κ * rv.ell) rv ru k0.half = true →
      y = 6 ∧ fs.getD v .G2 = .D 4 ∧ fs.getD u .G2 = .C 3 ∧ k0.half = true := by
    intro hcv
    simp only [concV, Bool.and_eq_true, beq_iff_eq] at hcv
    obtain ⟨⟨⟨⟨hy, -⟩, rfl⟩, rfl⟩, hh⟩ := hcv
    refine ⟨hy, ?_, ?_, hh⟩
    · rcases role_of_soV hrv with ⟨n, -, hn, -⟩ | ⟨n, hf, hn, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩ |
        ⟨-, hn, -⟩ <;> try omega
      rw [hf, show n = 4 by omega]
    · rcases role_of_uspF hru with ⟨hf, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
      · exact hf
      · omega
      · omega
  have sum_v : ∀ (l : List (SHyper × Nat × Nat)), (l.map fun p => p.2.1).Nodup →
      (∀ p ∈ l, p.1 ∈ c ∧ Rel fs p.1 v p.2.1 ∧ budF (fs.getD v .G2) *
        contribAt (gaugeOf fs) v p.1 = (fs.getD v .G2).data.target * p.2.2) →
      lsum (l.map fun p => p.2.2) ≤ rv.κ * rv.ell := by
    intro l hnd hl'; rw [hbud]; exact vsumR hfs hv hc hvl l hnd hl'
  rcases hS with hS | hS | hS
  · -- (E2)
    obtain ⟨-, x₁, x₂, x₃, h1, h2, h3, hnd, a1, a2, a3, hN, L1, L2, L3, y1, y2, y3⟩ := hS
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    obtain ⟨k1, hk1, e1, f1, b1, E1, d1⟩ := nb x₁ h1 a1 (Ne.symm hnd'.1.1)
    obtain ⟨k2, hk2, e2, f2, b2, E2, d2⟩ := nb x₂ h2 a2 (Ne.symm hnd'.1.2.1)
    obtain ⟨k3, hk3, e3, f3, b3, E3, d3⟩ := nb x₃ h3 a3 (Ne.symm hnd'.1.2.2)
    have s := sum_v [(k0, u, _), (k1, x₁, _), (k2, x₂, _), (k3, x₃, _)] (by simpa using hnd)
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨hk0, r0, cost0⟩
        · exact ⟨hk1, E1.rel, E1.costa⟩
        · exact ⟨hk2, E2.rel, E2.costa⟩
        · exact ⟨hk3, E3.rel, E3.costa⟩)
    simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at s
    obtain ⟨hcv, l1, l2, l3⟩ := e2_read h4 h10 hcm rv_mem hov ru_mem ht' d1 y1 d2 y2 d3 y3
      (by simp only [ecost] at s ⊢; omega)
    obtain ⟨hy6, hD, hC, hhalf⟩ := conc hcv
    have lf : ∀ {a b : EEnd} {hf : Bool}, leafE a b hf = true →
        a = .r (.soV 8) ∧ b = .r (.uspF 1) ∧ hf = true := by
      intro a b hf h; simp only [leafE, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    obtain ⟨rfl, rfl, rfl⟩ := lf l1
    obtain ⟨rfl, rfl, rfl⟩ := lf l2
    obtain ⟨rfl, rfl, rfl⟩ := lf l3
    refine ⟨hy6, hvy.trans hy6, hD, hC, ⟨k0, hk0, g0.symm, hhalf⟩, Or.inl ⟨x₁, x₂, x₃, hnd, hN,
      fun x hx => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨L1, k1, hk1, E1⟩
    · exact ⟨L2, k2, hk2, E2⟩
    · exact ⟨L3, k3, hk3, E3⟩
  · -- (E1)
    obtain ⟨-, -, x₁, x₂, g, h1, h2, hg, h12, h1u, h2u, hgv, a1, a2, ag, hN, L1, hN2, s1, s2, s3,
      hT'⟩ := hS
    obtain ⟨k1, hk1, e1, f1, b1, E1, d1⟩ := nb x₁ h1 a1 h1u
    obtain ⟨k2, hk2, e2, f2, b2, E2, d2⟩ := nb x₂ h2 a2 h2u
    have y2 := hlow x₂ h2 a2 h2u
    have s := sum_v [(k0, u, _), (k1, x₁, _), (k2, x₂, _)]
      (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or]; simp [Ne.symm h1u, Ne.symm h2u, h12])
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨hk0, r0, cost0⟩
        · exact ⟨hk1, E1.rel, E1.costa⟩
        · exact ⟨hk2, E2.rel, E2.costa⟩)
    simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at s
    -- the tail at `x₂`
    obtain ⟨k3, hk3, e3, f3, b3, E3⟩ := eff_edgeT hfs hv hc ag
    have d3 := nbd_of hfs hv hc hk3 hg E3 (by omega) (show Yc fs c g < Yc fs c x₂ + 1 by omega)
      (by omega)
    rw [← E2.keyb] at d3
    have s2' := vsumR hfs hv hc h2 [(k2, v, _), (k3, g, _)]
      (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false]; exact ⟨Ne.symm hgv, by simp, by simp⟩)
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hk2, E2.rel.symm, E2.costb⟩
        · exact ⟨hk3, E3.rel, E3.costa⟩)
    simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at s2'
    rw [← E2.budb] at s2'
    obtain ⟨hcv, l1, rfl, rfl, rfl, htail, hk⟩ :=
      e1_read h4 h10 hcm rv_mem hov ru_mem ht' d1 d2 (by simp only [ecost] at s ⊢; omega) d3 s2'
    obtain ⟨hy6, hD, hC, hhalf⟩ := conc hcv
    simp only [leafE, Bool.and_eq_true, beq_iff_eq] at l1
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := l1
    refine ⟨hy6, hvy.trans hy6, hD, hC, ⟨k0, hk0, g0.symm, hhalf⟩, Or.inr ⟨x₁, x₂, g, h12, h1u,
      h2u, hgv, hN, L1, ⟨k1, hk1, E1⟩, ⟨k2, hk2, E2⟩, hN2, k3, hk3, e3, f3, b3, E3, htail, ?_⟩⟩
    rcases hT' with Lg | ⟨-, -, -, -, k, hk', hkx, agk, hNg, Lk, yk⟩
    · exact Or.inl Lg
    · right
      obtain ⟨k4, hk4, e4, f4, b4, E4⟩ := eff_edgeT hfs hv hc agk
      have d4 := nbd_of hfs hv hc hk4 hk' E4 (by omega) (show Yc fs c k < 2 by omega) (by omega)
      rw [← E3.keyb] at d4
      have s3' := vsumR hfs hv hc hg [(k3, x₂, _), (k4, k, _)]
        (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false]; exact ⟨Ne.symm hkx, by simp, by simp⟩)
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨hk3, E3.rel.symm, E3.costb⟩
          · exact ⟨hk4, E4.rel, E4.costa⟩)
      simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at s3'
      rw [← E3.budb] at s3'
      obtain ⟨rfl, rfl, rfl, hso3⟩ := hk d4 s3'
      exact ⟨rfl, rfl, rfl, k, hkx, hNg, Lk, k4, hk4, e4, f4, b4, E4, hso3⟩
  · -- the double defect
    exfalso
    obtain ⟨hy4, x₁, x₂, g₁, g₂, h1, h2, k1', k2', h12, h1u, h2u, g1v, g2v, a1, a2, b1', b2', hN,
      hN1, hN2, L1, L2, y1, y2, z1, z2⟩ := hS
    have hy4' : y = 4 := hvy ▸ hy4
    subst hy4'
    obtain ⟨k1, hk1, e1, f1, b1, E1, d1⟩ := nb x₁ h1 a1 h1u
    obtain ⟨k2, hk2, e2, f2, b2, E2, d2⟩ := nb x₂ h2 a2 h2u
    have s := sum_v [(k0, u, _), (k1, x₁, _), (k2, x₂, _)]
      (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or]; simp [Ne.symm h1u, Ne.symm h2u, h12])
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨hk0, r0, cost0⟩
        · exact ⟨hk1, E1.rel, E1.costa⟩
        · exact ⟨hk2, E2.rel, E2.costa⟩)
    simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at s
    have tail : ∀ {x g : Nat} {k : SHyper} {e f : EEnd} {hf : Bool}, x < fs.length →
        g < fs.length → g ≠ v → k ∈ c → EdgeT fs c v x k e f hf → 0 < effW fs c x g →
        Yc fs c x = 2 → Yc fs c g = 1 →
        ∃ a b hb Y' cm', NbD (Yc fs c x) (cmc fs c x) f.key 2 a b hb Y' cm' ∧
          ecost f e hf + ecost a b hb ≤ f.bud := by
      intro x g k e f hf hx hg hgv hk E hA yx yg
      obtain ⟨k', hk', a, b, hb, E'⟩ := eff_edgeT hfs hv hc hA
      have d := nbd_of hfs hv hc hk' hg E' (by omega) (show Yc fs c g < 2 by omega) (by omega)
      rw [← E.keyb] at d
      have s' := vsumR hfs hv hc hx [(k, v, _), (k', g, _)]
        (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false]; exact ⟨Ne.symm hgv, by simp, by simp⟩)
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨hk, E.rel.symm, E.costb⟩
          · exact ⟨hk', E'.rel, E'.costa⟩)
      simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, lsum_nil', Nat.add_zero] at s'
      rw [← E.budb] at s'
      exact ⟨a, b, hb, _, _, d, s'⟩
    obtain ⟨a3, b3, h3, _, _, d3, s3⟩ := tail h1 k1' g1v hk1 E1 b1' y1 z1
    obtain ⟨a4, b4, h4', _, _, d4, s4⟩ := tail h2 k2' g2v hk2 E2 b2' y2 z2
    exact dd_none hcm rv_mem hov ru_mem ht' d1 y1 d3 s3 d2 y2 d4 s4 (by simp only [ecost] at s ⊢; omega)

/-! ## The trunk -/

section Plateau
variable {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < fs.length) (hx₁ : x₁ < fs.length) (hx₂ : x₂ < fs.length)
  (h02 : x₀ ≠ x₂) (hA0 : 0 < effW fs c x₁ x₀) (hA2 : 0 < effW fs c x₁ x₂)
  (e0 : Yc fs c x₀ = Yc fs c x₁) (e2 : Yc fs c x₂ = Yc fs c x₁)
include hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2

/-- At a label-`c` vertex of the component, a label-`c` neighbour `w`: the edge is a 2-gon of type
`TEdge c` seen from a trunk vertex (`z` itself, or `w` if `z` is an end vertex). -/
theorem lab_edge {z w : Nat} (hr : Reach (effW fs c) x₁ z) (hw : w < fs.length)
    (hA : 0 < effW fs c z w) (hz : Yc fs c z = Yc fs c x₁) (hwy : Yc fs c w = Yc fs c x₁) :
    (TrunkV fs.length (effW fs c) (Yc fs c) (Yc fs c x₁) z ∧ ∃ h ∈ c, Gon2 (gaugeOf fs) h z w ∧
      ∃ ra ∈ roles (fs.getD z .G2) (wAt h z), ∃ rb ∈ roles (fs.getD w .G2) (wAt h w),
        TEdge (Yc fs c x₁) ra rb h.half) ∨
    (EndV fs.length (effW fs c) (Yc fs c) (Yc fs c x₁) z ∧
      (∀ w', w' < fs.length → 0 < effW fs c z w' → Yc fs c w' = Yc fs c x₁ → w' = w) ∧
      TrunkV fs.length (effW fs c) (Yc fs c) (Yc fs c x₁) w ∧ ∃ h ∈ c, Gon2 (gaugeOf fs) h w z ∧
      ∃ ra ∈ roles (fs.getD w .G2) (wAt h w), ∃ rb ∈ roles (fs.getD z .G2) (wAt h z),
        TEdge (Yc fs c x₁) ra rb h.half) := by
  have hq := content_cq_eff hfs hv hc
  obtain ⟨hall, hvt⟩ := hq.plateau_classification hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have hzl : z < fs.length := (effW_supp fs c z w hA).1
  rcases hvt z hr with hT | hD | hE
  · exact Or.inl ⟨hT, trunk_tedge hfs hv hc hT hA hwy⟩
  · exfalso
    obtain ⟨p, hp, hAp, hlt, -⟩ := hD
    have := hall p (Reach.step hr hAp); omega
  · right
    have uniq : ∀ w', w' < fs.length → 0 < effW fs c z w' → Yc fs c w' = Yc fs c x₁ → w' = w := by
      intro w' hw' hA' hy'
      obtain ⟨-, u, -, -, -, hb⟩ := hE
      have e1 : w' = u := Classical.byContradiction fun hne => by
        have := hb w' hw' hA' hne; omega
      have e2 : w = u := Classical.byContradiction fun hne => by
        have := hb w hw hA hne; omega
      rw [e1, e2]
    have hT := hq.end_nbr_trunk hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 hr hE hw hA hwy
    refine ⟨hE, uniq, hT, trunk_tedge hfs hv hc hT (by rw [effW_symm]; exact hA) hz⟩

/-- **The trunk is `SO(8) – USp(6)`.** If the label is `6` and some label-`6` trunk vertex `u`
of the component is a `USp(6)` or an `SO(8)`, every label-`6` vertex of the component is. -/
theorem trunk_good (hy : Yc fs c x₁ = 6) {u : Nat} (hru : Reach (effW fs c) x₁ u)
    (huy : Yc fs c u = 6) (hTu : TrunkV fs.length (effW fs c) (Yc fs c) (Yc fs c x₁) u)
    (hgu : Good (fs.getD u .G2)) :
    ∀ z, Reach (effW fs c) x₁ z → Yc fs c z = 6 → Good (fs.getD z .G2) := by
  have hq := content_cq_eff hfs hv hc
  let A' := Quiver.CleanTrunk.resL (effW fs c) (Yc fs c) (Yc fs c x₁)
  have hsym : ∀ i j, A' i j = A' j i := by
    intro i j; simp only [A', Quiver.CleanTrunk.resL]
    by_cases h1 : Yc fs c i = Yc fs c x₁ <;> by_cases h2 : Yc fs c j = Yc fs c x₁ <;>
      simp [h1, h2, effW_symm]
  have toA : ∀ {i j}, 0 < A' i j → 0 < effW fs c i j ∧ Yc fs c i = 6 ∧ Yc fs c j = 6 := by
    intro i j h; simp only [A', Quiver.CleanTrunk.resL] at h
    split at h
    · rename_i hh; exact ⟨h, by omega, by omega⟩
    · omega
  have labR : ∀ z, Reach (effW fs c) x₁ z → Yc fs c z = 6 → Reach A' x₁ z := by
    intro z hr hz
    obtain ⟨j, hj⟩ := Quiver.SOUSpBound.lay_reach (S := Quiver.CleanTrunk.PlS x₀ x₁ x₂) hq.supp hr
      (Or.inr (Or.inl rfl))
    exact hq.labc_reach hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 j z (reach_lt hq.supp hx₁ hr) hj (by omega)
  have tg : ∀ {z w : Nat} {h : SHyper} {ra rb : Role}, Good (fs.getD z .G2) →
      ra ∈ roles (fs.getD z .G2) (wAt h z) → rb ∈ roles (fs.getD w .G2) (wAt h w) →
      TEdge (Yc fs c x₁) ra rb h.half → Good (fs.getD w .G2) := by
    intro z w h ra rb hg hra hrb ht
    rw [hy] at ht
    rcases (tedge_good hg hra hrb ht).2 with ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inr e
    · exact Or.inl e
  have Q : ∀ z, Reach A' u z → Reach (effW fs c) x₁ z ∧ Good (fs.getD z .G2) ∧
      ∀ w, w < fs.length → 0 < effW fs c z w → Yc fs c w = 6 → Good (fs.getD w .G2) := by
    intro z hz
    induction hz with
    | refl =>
      refine ⟨hru, hgu, fun w hw hA hwy => ?_⟩
      obtain ⟨h, -, -, ra, hra, rb, hrb, ht⟩ := trunk_tedge hfs hv hc hTu hA (by omega)
      exact tg hgu hra hrb ht
    | @step z z' _ hA ih =>
      obtain ⟨hrz, hgz, hnb⟩ := ih
      obtain ⟨hA', hz6, hz'6⟩ := toA hA
      have hz'l : z' < fs.length := (effW_supp fs c z z' hA').2
      have hgz' := hnb z' hz'l hA' hz'6
      have hrz' : Reach (effW fs c) x₁ z' := Reach.step hrz hA'
      refine ⟨hrz', hgz', fun w hw hAw hwy => ?_⟩
      rcases lab_edge hfs hv hc hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 hrz' hw hAw (by omega) (by omega)
        with ⟨-, h, -, -, ra, hra, rb, hrb, ht⟩ | ⟨-, uniq, -⟩
      · exact tg hgz' hra hrb ht
      · have hzl : z < fs.length := (effW_supp fs c z z' hA').1
        have e1 := uniq w hw hAw (by omega)
        have e2 := uniq z hzl (by rw [effW_symm]; exact hA') (by omega)
        rw [e1, ← e2]; exact hgz
  intro z hr hz
  have h1 := labR z hr hz
  have h2 := labR u hru huy
  exact (Q z (Quiver.Large.reach_trans (Quiver.Large.reach_symm hsym h2) h1)).2.1

/-- **Census C7: plateaus of the effective graph (`plateau_trunk_family`).** Let `x₀ – x₁ – x₂`
be a plateau of the effective graph `effW` of a conformal content (two distinct effective
neighbours of `x₁` with its clean label), and let the effective component of `x₁` not be a
finite or affine ADE diagram. Then on that component:
* the plateau label is `6`, every label is `≤ 6`, every effective edge is simple;
* every factor is a trunk vertex (label `6`, exactly two effective neighbours, both of label
  `6`), a descending vertex (which is `Forky`) or an end vertex (`VTypeC`);
* every label-`6` factor is a `USp(6)` or an `SO(8)`, and every effective edge between
  label-`6` factors is a half-hyper 2-gon (the half-bifundamental `½(8, 6)`);
* some end vertex `v`, joined to the trunk `USp(6)` `u`, is one of the five exotic `SO(8)` ends
  (`ExoticEnd`; `Catalogue.so8Ends.take 5`). -/
theorem plateau_trunk_family (hnd : ¬ Quiver.CleanTrunk.CompADE (effW fs c) x₁) :
    Yc fs c x₁ = 6 ∧ (∀ x, Reach (effW fs c) x₁ x → Yc fs c x ≤ 6) ∧
    (∀ i j, Reach (effW fs c) x₁ i → effW fs c i j ≤ 1) ∧
    (∀ x, Reach (effW fs c) x₁ x → VTypeC fs.length (effW fs c) (Yc fs c) 6 x) ∧
    (∀ x, x < fs.length → DescV fs.length (effW fs c) (Yc fs c) x →
      Forky fs.length (effW fs c) x) ∧
    (∀ x, Reach (effW fs c) x₁ x → Yc fs c x = 6 → Good (fs.getD x .G2)) ∧
    (∀ z w, Reach (effW fs c) x₁ z → w < fs.length → 0 < effW fs c z w → Yc fs c z = 6 →
      Yc fs c w = 6 → ∃ h ∈ c, (Gon2 (gaugeOf fs) h z w ∨ Gon2 (gaugeOf fs) h w z) ∧
        h.half = true) ∧
    ∃ v u, Reach (effW fs c) x₁ v ∧ EndV fs.length (effW fs c) (Yc fs c) 6 v ∧
      TrunkV fs.length (effW fs c) (Yc fs c) 6 u ∧ 0 < effW fs c v u ∧ ExoticEnd fs c v u := by
  have hq := content_cq_eff hfs hv hc
  obtain ⟨hall, hvt, hs1, hdf, h4, h10, v, u, hrv, hvl, hul, hE, hAu, huc, hT, hS⟩ :=
    clean_plateau_ends_comp hq (effW_loop fs c) hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 hnd
  obtain ⟨hy6, hex⟩ := end_exotic hfs hv hc hvl hul hE hAu huc hT h4 h10 hS
  have hru : Reach (effW fs c) x₁ u := Reach.step hrv hAu
  have hgood := trunk_good hfs hv hc hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 hy6 hru (by omega) hT
    (Or.inl hex.2.2.1)
  rw [hy6] at hvt hE hT
  refine ⟨hy6, fun x hx => hy6 ▸ hall x hx, hs1, hvt, hdf, hgood, fun z w hz hw hA hzy hwy => ?_,
    v, u, hrv, hE, hT, hAu, hex⟩
  rcases lab_edge hfs hv hc hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2 hz hw hA (by omega) (by omega) with
    ⟨-, h, hh, g, ra, hra, rb, hrb, ht⟩ | ⟨-, -, -, h, hh, g, ra, hra, rb, hrb, ht⟩
  · rw [hy6] at ht
    exact ⟨h, hh, Or.inl g, (tedge_good (hgood z hz hzy) hra hrb ht).1⟩
  · rw [hy6] at ht
    exact ⟨h, hh, Or.inr g, (tedge_good (hgood w (Reach.step hz hA) hwy) hra hrb ht).1⟩

end Plateau

end Model

end Trunk
end Semisimple
end N2
