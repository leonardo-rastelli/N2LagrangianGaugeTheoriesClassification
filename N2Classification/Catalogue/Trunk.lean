import N2Classification.Semisimple.FinalClean
import N2Classification.Quiver.CleanTrunk

/-!
# Census piece P5: plateaus of conformal contents (assumption C7)

For a conformal content `(fs, c)` we use the full 2-gon graph `edgeW fs c` with the clean
labels `Yc fs c` (`Semisimple/FinalClean.lean`). A *plateau* is a factor `x₁` with two distinct
2-gon neighbours `x₀, x₂` with `Yc x₀ = Yc x₁ = Yc x₂ = c`.

* `content_cq`: `(edgeW, Yc)` is a clean quiver (`Quiver.CleanTrunk.CQ`).
* `trunk_tight`: at a trunk vertex `x` (two 2-gon neighbours `u₁, u₂` of its own label) the
  clean node budget is used up exactly, every hyper is tight in the per-hyper clean budget,
  and **every hyper charged under `x` is a 2-gon to `u₁` or to `u₂`** (no local matter, no
  3-gon, no other 2-gon), of edge weight `1`; `edgeW x u₁ = edgeW x u₂ = 1`.
* `trunk_edge_eq`: such a 2-gon satisfies the per-edge table *with equality*:
  `scN(rₐ) · ew · (c + β) = scD(rₐ, cm) · mulH · dim(r_b)`.
* **`plateau_trunk`** (main theorem): on the 2-gon component of a plateau of label `c`, every
  label is `≤ c`; every factor is a trunk vertex (label `c`, exactly two 2-gon neighbours,
  both of label `c`, carrying exactly the two 2-gons and nothing else), a descending vertex
  or an end vertex (`Quiver.CleanTrunk.VTypeC`).
* `trunk_edge_types`: the 2-gons at a trunk vertex of label `c` are `SO(c+2) – USp(c)`
  half-bifundamentals, `SU(c) – SU(c)` / `SU(c) – USp(c)` full bifundamentals (seen from the
  `SU(c)`), or one of three low-rank cases (`TEdge`).
* `plateau_trunk_nondynkin`: if moreover the 2-gon graph is connected on all factors and some
  `D̃`/`Ẽ` embeds non-isomorphically, all edges are simple and some factor is not `Forky`
  (at most three neighbours, two leaves among any three): a descending or end vertex with two
  further neighbours `a, b` and `Yc a + Yc b + Yc p ≤ 2 Yc x` (`p` its larger neighbour).

* **`plateau_trunk_ends`**: in that situation descending factors are `Forky`, `4 ≤ c ≤ 10`,
  and some end factor has one of the clean shapes (E2) (`c = 6`), (E1) or the double defect
  (`c = 4`) (`Quiver.CleanTrunk.clean_plateau_ends`).

**Not proved here** (still assumption C7 of `docs/CENSUS.md`, see §6 there): that only
`c = 6` occurs and that the ends are exactly the 68 census ends (`Catalogue/Data.lean`). The
clean labels allow (E1)-shapes up to `c = 10` and the double defect at `c = 4`; excluding them
and listing the ends needs the typed per-edge costs (true costs of the roles at the end
vertex and its tail, depth `≤ 3`, labels `≤ 10`) and a verified enumerator of the ends.
-/

namespace N2
namespace Semisimple
namespace Trunk

open Quiver (fsum)
open Quiver.CleanTrunk Quiver.SOUSpTrunk

theorem lsum_eq_of_le {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) = lsum (l.map g) →
      ∀ x ∈ l, f x = g x
  | [], _, _ => by simp
  | y :: l, h, e => by
    simp only [List.map_cons, Quiver.lsum_cons] at e
    have h1 := h y List.mem_cons_self
    have h2 := lsum_map_le l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hy : f y = g y := by omega
    have hl : lsum (l.map f) = lsum (l.map g) := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact lsum_eq_of_le l (fun x hx => h x (List.mem_cons_of_mem _ hx)) hl x hx

/-- **The trunk edge types.** The roles `(rₐ, r_b)` and the half/full flag of a 2-gon at a
trunk vertex of label `c` (both ends of label `c`, tight per-edge table):
* `SO(c+2) – USp(c)` half-bifundamental (either orientation), `c` even;
* `SU(c) – SU(c)` or `SU(c) – USp(c)` full bifundamental, seen from the `SU(c)`;
* the low-rank cases `c = 2` (`SU(2) = USp(2)`, full), `c = 3` (`USp(4)` through its `4` to a
  `USp(4)` through its `5`, half) and `c = 4` (`G₂ – USp(4)`, half). -/
def TEdge (c : Nat) : Role → Role → Bool → Prop
  | .soV N, .uspF m, h => N = c + 2 ∧ 2 * m = c ∧ h = true
  | .uspF m, .soV N, h => (N = c + 2 ∧ 2 * m = c ∧ h = true) ∨ (c = 3 ∧ m = 2 ∧ N = 5 ∧ h = true)
  | .suF N, .suF M, h => N = c ∧ M = c ∧ h = false
  | .suF N, .uspF m, h => N = c ∧ 2 * m = c ∧ h = false
  | .uspF m, .suF N, h => c = 2 ∧ m = 1 ∧ N = 2 ∧ h = false
  | .uspF m, .uspF m', h => c = 2 ∧ m = 1 ∧ m' = 1 ∧ h = false
  | .g2F, .uspF m, h => c = 4 ∧ m = 2 ∧ h = true
  | _, _, _ => False

set_option maxHeartbeats 4000000 in
/-- The arithmetic behind `trunk_edge_types`: a case analysis over the role table. -/
theorem tedge_of (ra rb : Role) (half : Bool) {c cmx cmj β mul : Nat}
    (hcond : (btHalf ra rb || btHalf rb ra || (!half && (btFull ra rb || btFull rb ra))) = true)
    (hox : OwnOK ra c cmx) (hoj : OwnOK rb c cmj)
    (hmul : mul = if half then 1 else 2)
    (hβ0 : cmx = 0 → β = 0) (hβ4 : cmx = 4 → β = 2) (hβ6 : cmx = 6 → β = 2 ∨ β = 4)
    (heq : scN ra * 1 * (c + β) = scD ra cmx * mul * rb.dimR) : TEdge c ra rb half := by
  cases ra <;> cases rb <;> cases half <;>
    simp only [TEdge, btHalf, btFull, OwnOK, scN, scD, Role.dimR,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, if_true, if_false,
      false_or, or_false, false_and, and_false, true_and, and_true] at * <;>
    subst hmul <;>
    (repeat' split at heq) <;>
    omega

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- The 2-gon graph of a conformal content with the clean labels is a clean quiver. -/
theorem content_cq : CQ fs.length (edgeW fs c) (Yc fs c) where
  symm := edgeW_symm' fs c
  supp := edgeW_supp fs c
  lo := fun i _ => Yc_pos fs c i
  lo1 := fun _ hi e => deg_le_one hfs hv hc hi e
  bal := fun _ hi => clean_bal hfs hv hc hi

omit hfs hv hc in
open Classical in
theorem edgeW_of_gon2 {h : SHyper} (hh : h ∈ c) {i j : Nat} (g : Gon2 (gaugeOf fs) h i j) :
    ew (gaugeOf fs) h ≤ edgeW fs c i j := by
  rw [edgeW_eq]
  have := lsum_ge_mem hh (fun h => if Gon2 (gaugeOf fs) h i j then ew (gaugeOf fs) h else 0)
  simp only [if_pos g] at this; exact this

/-- At a trunk vertex the clean node budget is used up: `∑ Eh = 2 Y + cm`. -/
theorem trunk_sum {x u₁ u₂ : Nat} (hx : x < fs.length) (hu₁ : u₁ < fs.length)
    (hu₂ : u₂ < fs.length) (hne : u₁ ≠ u₂) (h1 : 0 < edgeW fs c x u₁)
    (h2 : 0 < edgeW fs c x u₂) (e1 : Yc fs c u₁ = Yc fs c x) (e2 : Yc fs c u₂ = Yc fs c x) :
    lsum (c.map (Eh fs c x)) = 2 * Yc fs c x + cmc fs c x := by
  have hq := content_cq hfs hv hc
  obtain ⟨hN, -, -, hdeg, hY2, -, -, hex⟩ := hq.trunk_vertex hx hu₁ hu₂ hne h1 h2 e1 e2
  have hS := node_sum hfs hv hc hx
  rw [AY_eq] at hex
  rw [deg_eq] at hdeg
  have hsplit : lsum (c.map (Eh fs c x)) = lsum (c.map (ay fs c x)) +
      lsum (c.map fun h => dw fs x h * βc fs c x h) := by
    rw [← Quiver.lsum_map_add]; congr 1; apply List.map_congr_left; intro h _; exact Eh_split ..
  -- a 2-gon at `x` goes to `u₁` or `u₂`
  have hnb : ∀ h ∈ c, ∀ j, Gon2 (gaugeOf fs) h x j → j = u₁ ∨ j = u₂ := by
    intro h hh j g
    have hj : j < fs.length := len_gaugeOf fs ▸ g.2.2.1
    have := hN j hj (by have := edgeW_of_gon2 hh g; have := ew_pos (fs := fs) h; omega)
    simpa using this
  suffices hge : cmc fs c x ≤ lsum (c.map fun h => dw fs x h * βc fs c x h) by omega
  rcases cmc_cases (fs := fs) (c := c) x with h0 | h4 | h6
  · omega
  · have hβ : ∀ h ∈ c, βc fs c x h = 2 := by
      intro h hh
      rcases (beta_cases x h).2.1 h4 with e | e
      · exfalso
        obtain ⟨hA, j, g, hY⟩ := beta_one e
        have := Yc_A1_le (c := c) hA
        rcases hnb h hh j g with rfl | rfl <;> omega
      · exact e
    have : lsum (c.map fun h => dw fs x h * βc fs c x h) = 2 * lsum (c.map (dw fs x)) := by
      rw [lsum_map_mul_left']; congr 1; apply List.map_congr_left
      intro h hh; rw [hβ h hh, Nat.mul_comm]
    omega
  · have hU : isU4 (fs.getD x .G2) ∧ HF fs c x ∧ HB fs c x := by
      unfold cmc at h6
      split at h6
      · split at h6 <;> omega
      · split at h6
        · rename_i hU
          split at h6
          · split at h6
            · rename_i hF hB; exact ⟨hU, hF, hB⟩
            · omega
          · omega
        · unfold Factor.cmF at h6; split at h6 <;> omega
    obtain ⟨hU, ⟨-, h₂, hm₂, j₂, g₂, hw₂⟩, ⟨-, h₁, hm₁, j₁, g₁, hw₁, m, hm, hr⟩⟩ := hU
    have hb1 : βc fs c x h₁ = 4 := by
      unfold βc; rw [if_neg (by omega), if_pos ⟨h6, hw₁, j₁, m, g₁, hm, hr⟩]
    have hb2 : 2 ≤ βc fs c x h₂ := by
      rcases (beta_cases x h₂).2.2 h6 with e | e <;> omega
    have hne : h₁ ≠ h₂ := fun e => vec_ne_fund (fs.getD x .G2) (hw₁.symm.trans (e ▸ hw₂))
    have h2' := lsum_two hm₁ hm₂ hne (fun h => dw fs x h * βc fs c x h)
    rcases dw_ay fs c x h₁ hx with ⟨-, -, hn⟩ | ⟨_, -, -, d1, -⟩
    · exact absurd g₁ (hn j₁)
    rcases dw_ay fs c x h₂ hx with ⟨-, -, hn⟩ | ⟨_, -, -, d2, -⟩
    · exact absurd g₂ (hn j₂)
    have := ew_pos (fs := fs) h₁; have := ew_pos (fs := fs) h₂
    simp only [hb1] at h2'
    rw [d1, d2] at h2'
    have : 2 * ew (gaugeOf fs) h₂ ≤ ew (gaugeOf fs) h₂ * βc fs c x h₂ := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hb2
    omega

/-- **Trunk vertices of a conformal content.** Every hyper is tight in the per-hyper clean
budget at `x`, and every hyper charged under `x` is a 2-gon to `u₁` or `u₂`, of edge weight
`1`; the two 2-gon edges are simple. -/
theorem trunk_tight {x u₁ u₂ : Nat} (hx : x < fs.length) (hu₁ : u₁ < fs.length)
    (hu₂ : u₂ < fs.length) (hne : u₁ ≠ u₂) (h1 : 0 < edgeW fs c x u₁)
    (h2 : 0 < edgeW fs c x u₂) (e1 : Yc fs c u₁ = Yc fs c x) (e2 : Yc fs c u₂ = Yc fs c x) :
    edgeW fs c x u₁ = 1 ∧ edgeW fs c x u₂ = 1 ∧
    (∀ h ∈ c, (fs.getD x .G2).data.target * Eh fs c x h =
      (2 * Yc fs c x + cmc fs c x) * contribAt (gaugeOf fs) x h) ∧
    ∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h x →
      (Gon2 (gaugeOf fs) h x u₁ ∨ Gon2 (gaugeOf fs) h x u₂) ∧ ew (gaugeOf fs) h = 1 := by
  have hq := content_cq hfs hv hc
  obtain ⟨hN, a1, a2, -, hY2, -, -, -⟩ := hq.trunk_vertex hx hu₁ hu₂ hne h1 h2 e1 e2
  have hsum := trunk_sum hfs hv hc hx hu₁ hu₂ hne h1 h2 e1 e2
  have hl := len_gaugeOf fs
  have hconf := hc x (hl ▸ hx)
  rw [targetAt, fac_gaugeOf fs hx] at hconf
  have htight : ∀ h ∈ c, (fs.getD x .G2).data.target * Eh fs c x h =
      (2 * Yc fs c x + cmc fs c x) * contribAt (gaugeOf fs) x h := by
    apply lsum_eq_of_le c (fun h hh => eh_le hfs hv hc h hh hx)
    rw [← lsum_map_mul_left', ← lsum_map_mul_left', hsum, hconf, Nat.mul_comm]
  refine ⟨a1, a2, htight, fun h hh hnt => ?_⟩
  have hpos := contrib_pos hfs hv hc hh hx hnt
  have hex : ∃ j, j < fs.length ∧ Gon2 (gaugeOf fs) h x j := by
    apply Classical.byContradiction; intro hno
    have hE : Eh fs c x h = 0 := by
      unfold Eh
      exact Quiver.SOUSp.fsum_zero_of_lt _ (fun j hj => by
        rw [if_neg (fun g => hno ⟨j, hj, g⟩)]; simp)
    have := htight h hh
    rw [hE, Nat.mul_zero] at this
    have : 0 < (2 * Yc fs c x + cmc fs c x) * contribAt (gaugeOf fs) x h :=
      Nat.mul_pos (by omega) hpos
    omega
  obtain ⟨j, hj, g⟩ := hex
  have hw := edgeW_of_gon2 hh g
  have hew := ew_pos (fs := fs) h
  have hj' := hN j hj (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
  rcases hj' with rfl | rfl
  · exact ⟨Or.inl g, by omega⟩
  · exact ⟨Or.inr g, by omega⟩

/-- **The trunk 2-gons are tight in the per-edge table.** -/
theorem trunk_edge_eq {x u₁ u₂ : Nat} (hx : x < fs.length) (hu₁ : u₁ < fs.length)
    (hu₂ : u₂ < fs.length) (hne : u₁ ≠ u₂) (h1 : 0 < edgeW fs c x u₁)
    (h2 : 0 < edgeW fs c x u₂) (e1 : Yc fs c u₁ = Yc fs c x) (e2 : Yc fs c u₂ = Yc fs c x)
    {h : SHyper} (hh : h ∈ c) {j : Nat} (g : Gon2 (gaugeOf fs) h x j)
    {ra rb : Role} (hra : ra ∈ roles (fs.getD x .G2) (wAt h x))
    (hrb : rb ∈ roles (fs.getD j .G2) (wAt h j)) :
    scN ra * ew (gaugeOf fs) h * (Yc fs c j + βc fs c x h) =
      scD ra (cmc fs c x) * mulH h * rb.dimR := by
  have hl := len_gaugeOf fs
  have hj : j < fs.length := hl ▸ g.2.2.1
  obtain ⟨-, -, htight, -⟩ := trunk_tight hfs hv hc hx hu₁ hu₂ hne h1 h2 e1 e2
  have ht := htight h hh
  have hs : Eh fs c x h = ew (gaugeOf fs) h * (Yc fs c j + βc fs c x h) := by
    unfold Eh
    rw [fsum_eq_ssum, ssum_single hj]
    · rw [if_pos g]
    · intro b _ hbj
      rw [if_neg (fun e' => hbj (Gon2.unique g e'))]; simp
  rw [hs] at ht
  obtain ⟨hown, -, -⟩ := own_ok hfs hv hc hh g hra hrb
  have hks := kappa_sc hown
  have hcr := contrib_role hfs hv hc hh g hra hrb
  have hT := target_pos (hfs _ (getD_mem hx))
  have hY := Yc_pos fs c x
  -- multiply the tight equation by `κ · scD`
  have key : ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
      (scN ra * ew (gaugeOf fs) h * (Yc fs c j + βc fs c x h)) =
      ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
      (scD ra (cmc fs c x) * mulH h * rb.dimR) := by
    calc ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
          (scN ra * ew (gaugeOf fs) h * (Yc fs c j + βc fs c x h))
        = ((2 * Yc fs c x + cmc fs c x) * scN ra) *
          ((fs.getD x .G2).data.target * (ew (gaugeOf fs) h * (Yc fs c j + βc fs c x h))) := by
          ac_rfl
      _ = (ra.κ * scD ra (cmc fs c x)) *
          ((2 * Yc fs c x + cmc fs c x) * contribAt (gaugeOf fs) x h) := by rw [← hks, ht]
      _ = scD ra (cmc fs c x) * (2 * Yc fs c x + cmc fs c x) *
          (ra.κ * contribAt (gaugeOf fs) x h) := by ac_rfl
      _ = scD ra (cmc fs c x) * (2 * Yc fs c x + cmc fs c x) *
          (mulH h * (fs.getD x .G2).data.target * rb.dimR) := by rw [hcr]
      _ = ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
          (scD ra (cmc fs c x) * mulH h * rb.dimR) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hT (by omega)) key

/-- The bonus `β` at a trunk vertex. -/
theorem trunk_beta {x u₁ u₂ : Nat} (hx : x < fs.length) (hu₁ : u₁ < fs.length)
    (hu₂ : u₂ < fs.length) (hne : u₁ ≠ u₂) (h1 : 0 < edgeW fs c x u₁)
    (h2 : 0 < edgeW fs c x u₂) (e1 : Yc fs c u₁ = Yc fs c x) (e2 : Yc fs c u₂ = Yc fs c x)
    {h : SHyper} (hh : h ∈ c) :
    (cmc fs c x = 0 → βc fs c x h = 0) ∧ (cmc fs c x = 4 → βc fs c x h = 2) ∧
      (cmc fs c x = 6 → βc fs c x h = 2 ∨ βc fs c x h = 4) := by
  have hq := content_cq hfs hv hc
  obtain ⟨hN, -⟩ := hq.trunk_vertex hx hu₁ hu₂ hne h1 h2 e1 e2
  refine ⟨(beta_cases x h).1, fun h4 => ?_, (beta_cases x h).2.2⟩
  rcases (beta_cases x h).2.1 h4 with e | e
  · exfalso
    obtain ⟨hA, j, g, hY⟩ := beta_one e
    have := Yc_A1_le (c := c) hA
    have hj : j < fs.length := len_gaugeOf fs ▸ g.2.2.1
    have hjm := hN j hj (by have := edgeW_of_gon2 hh g; have := ew_pos (fs := fs) h; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
    rcases hjm with rfl | rfl <;> omega
  · exact e

/-- **Trunk edge types**: every 2-gon at a trunk vertex of label `c` is of one of the types
`TEdge c` (`SO(c+2) – USp(c)` half, `SU(c) – SU(c)` / `SU(c) – USp(c)` full, or a low-rank
case at `c ≤ 4`). -/
theorem trunk_edge_types {x u₁ u₂ : Nat} (hx : x < fs.length) (hu₁ : u₁ < fs.length)
    (hu₂ : u₂ < fs.length) (hne : u₁ ≠ u₂) (h1 : 0 < edgeW fs c x u₁)
    (h2 : 0 < edgeW fs c x u₂) (e1 : Yc fs c u₁ = Yc fs c x) (e2 : Yc fs c u₂ = Yc fs c x)
    {h : SHyper} (hh : h ∈ c) {j : Nat} (g : Gon2 (gaugeOf fs) h x j) :
    ∃ ra ∈ roles (fs.getD x .G2) (wAt h x), ∃ rb ∈ roles (fs.getD j .G2) (wAt h j),
      TEdge (Yc fs c x) ra rb h.half := by
  have hq := content_cq hfs hv hc
  obtain ⟨hN, -⟩ := hq.trunk_vertex hx hu₁ hu₂ hne h1 h2 e1 e2
  have hj : j < fs.length := len_gaugeOf fs ▸ g.2.2.1
  have hjm := hN j hj (by have := edgeW_of_gon2 hh g; have := ew_pos (fs := fs) h; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
  have hYj : Yc fs c j = Yc fs c x := by rcases hjm with rfl | rfl <;> assumption
  obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh g
  obtain ⟨hox, -, -⟩ := own_ok hfs hv hc hh g hra hrb
  obtain ⟨hoj, -, -⟩ := own_ok hfs hv hc hh g.symm hrb hra
  rw [hYj] at hoj
  have heq := trunk_edge_eq hfs hv hc hx hu₁ hu₂ hne h1 h2 e1 e2 hh g hra hrb
  obtain ⟨-, -, -, hall⟩ := trunk_tight hfs hv hc hx hu₁ hu₂ hne h1 h2 e1 e2
  have hew := (hall h hh g.2.2.2.1).2
  rw [hew, hYj] at heq
  obtain ⟨b0, b4, b6⟩ := trunk_beta hfs hv hc hx hu₁ hu₂ hne h1 h2 e1 e2 hh
  exact ⟨ra, hra, rb, hrb, tedge_of ra rb h.half hcond hox hoj rfl b0 b4 b6 heq⟩

/-- A trunk vertex of a content, with the content-level data. -/
def TrunkC (fs : List Factor) (c : List SHyper) (y x : Nat) : Prop :=
  TrunkV fs.length (edgeW fs c) (Yc fs c) y x ∧
    ∃ u₁ u₂, u₁ < fs.length ∧ u₂ < fs.length ∧ u₁ ≠ u₂ ∧ Yc fs c u₁ = y ∧ Yc fs c u₂ = y ∧
      edgeW fs c x u₁ = 1 ∧ edgeW fs c x u₂ = 1 ∧
      (∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h x →
        (Gon2 (gaugeOf fs) h x u₁ ∨ Gon2 (gaugeOf fs) h x u₂) ∧ ew (gaugeOf fs) h = 1) ∧
      ∀ h ∈ c, ∀ j, Gon2 (gaugeOf fs) h x j →
        ∃ ra ∈ roles (fs.getD x .G2) (wAt h x), ∃ rb ∈ roles (fs.getD j .G2) (wAt h j),
          TEdge y ra rb h.half

/-- **Plateaus of conformal contents** (census piece P5, the part implied by the clean
labels). Let `x₁` have two distinct 2-gon neighbours `x₀, x₂` with `Yc x₀ = Yc x₁ = Yc x₂`.
On the 2-gon component of `x₁`:
* every clean label is `≤ c := Yc x₁`;
* every factor is a **trunk vertex** (`TrunkC`: label `c`, exactly two 2-gon neighbours, both of
  label `c`, joined by simple edges, every hyper charged under it one of these two 2-gons —
  no local matter — each of a type `TEdge c`), a **descending vertex** (one strictly
  larger 2-gon neighbour, all others strictly smaller) or an **end vertex** (label `c`, exactly
  one 2-gon neighbour of label `c`, all others `< c`). -/
theorem plateau_trunk {x₀ x₁ x₂ : Nat} (hx₀ : x₀ < fs.length) (hx₁ : x₁ < fs.length)
    (hx₂ : x₂ < fs.length) (h02 : x₀ ≠ x₂) (hA0 : 0 < edgeW fs c x₁ x₀)
    (hA2 : 0 < edgeW fs c x₁ x₂) (e0 : Yc fs c x₀ = Yc fs c x₁) (e2 : Yc fs c x₂ = Yc fs c x₁) :
    (∀ x, Quiver.Reach (edgeW fs c) x₁ x → Yc fs c x ≤ Yc fs c x₁) ∧
    ∀ x, Quiver.Reach (edgeW fs c) x₁ x →
      TrunkC fs c (Yc fs c x₁) x ∨ DescV fs.length (edgeW fs c) (Yc fs c) x ∨
        EndV fs.length (edgeW fs c) (Yc fs c) (Yc fs c x₁) x := by
  have hq := content_cq hfs hv hc
  obtain ⟨hall, hvt⟩ := hq.plateau_classification hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  refine ⟨hall, fun x hr => ?_⟩
  rcases hvt x hr with hT | hD | hE
  · left
    refine ⟨hT, ?_⟩
    obtain ⟨hxc, u₁, u₂, hu₁, hu₂, hne, h1, h2, e1, e2', -, a1, a2, -, -⟩ := hT
    have hx := reach_lt hq.supp hx₁ hr
    obtain ⟨-, -, -, hall'⟩ := trunk_tight hfs hv hc hx hu₁ hu₂ hne h1 h2 (by omega) (by omega)
    refine ⟨u₁, u₂, hu₁, hu₂, hne, e1, e2', a1, a2, hall', fun h hh j g => ?_⟩
    have := trunk_edge_types hfs hv hc hx hu₁ hu₂ hne h1 h2 (by omega) (by omega) hh g
    rw [hxc] at this; exact this
  · exact Or.inr (Or.inl hD)
  · exact Or.inr (Or.inr hE)

/-- **Non-Dynkin plateaus of conformal contents** (2-gon graph connected on all factors). If
some `D̃`/`Ẽ` embeds non-isomorphically in the 2-gon graph and `x₁` is a plateau of label `c`,
then every label is `≤ c`, all 2-gon edges are simple, every factor is a trunk, descending or
end vertex, and some factor `x` is not `Forky`: a descending or end vertex with a neighbour
`p` of label `≥ Yc x` and two further neighbours `a, b` of smaller labels with
`Yc a + Yc b + Yc p ≤ 2 Yc x`. -/
theorem plateau_trunk_nondynkin (hconn : Quiver.Connected fs.length (edgeW fs c))
    {P : Quiver.Pattern} {vs : List Nat}
    (hP : (∃ L, P = Quiver.dtilde L) ∨ P = Quiver.e6t ∨ P = Quiver.e7t ∨ P = Quiver.e8t)
    (hemb : Quiver.Embeds fs.length (edgeW fs c) P vs)
    (hni : ¬ Quiver.IsoTo fs.length (edgeW fs c) P vs) {x₀ x₁ x₂ : Nat}
    (hx₀ : x₀ < fs.length) (hx₁ : x₁ < fs.length) (hx₂ : x₂ < fs.length) (h02 : x₀ ≠ x₂)
    (hA0 : 0 < edgeW fs c x₁ x₀) (hA2 : 0 < edgeW fs c x₁ x₂)
    (e0 : Yc fs c x₀ = Yc fs c x₁) (e2 : Yc fs c x₂ = Yc fs c x₁) :
    (∀ x < fs.length, Yc fs c x ≤ Yc fs c x₁) ∧ (∀ i j, edgeW fs c i j ≤ 1) ∧
    (∀ x < fs.length, TrunkC fs c (Yc fs c x₁) x ∨ DescV fs.length (edgeW fs c) (Yc fs c) x ∨
        EndV fs.length (edgeW fs c) (Yc fs c) (Yc fs c x₁) x) ∧
    ∃ x, x < fs.length ∧ ¬ Forky fs.length (edgeW fs c) x ∧
      (DescV fs.length (edgeW fs c) (Yc fs c) x ∨
        EndV fs.length (edgeW fs c) (Yc fs c) (Yc fs c x₁) x) ∧
      ∃ p a b, p < fs.length ∧ a < fs.length ∧ b < fs.length ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b ∧
        0 < edgeW fs c x p ∧ 0 < edgeW fs c x a ∧ 0 < edgeW fs c x b ∧
        Yc fs c a < Yc fs c x ∧ Yc fs c b < Yc fs c x ∧ Yc fs c x ≤ Yc fs c p ∧
        Yc fs c a + Yc fs c b + Yc fs c p ≤ 2 * Yc fs c x := by
  have hq := content_cq hfs hv hc
  obtain ⟨hall, -, hs1, hX⟩ := clean_plateau_nondynkin hq hconn
    (fun i _ => edgeW_loop fs c i) hP hemb hni hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have ht := (plateau_trunk hfs hv hc hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2).2
  exact ⟨hall, hs1, fun x hx => ht x (hconn x₁ x hx₁ hx), hX⟩

/-- **Non-Dynkin plateaus of conformal contents: `4 ≤ c ≤ 10` and the end shapes** (2-gon
graph connected on all factors). Under the hypotheses of `plateau_trunk_nondynkin`: every
descending factor is `Forky`, `4 ≤ c ≤ 10`, and some end factor `v` (with its label-`c`
neighbour `u`) has the clean shape (E2) (`c = 6`: three leaves of label `2`), (E1) (a leaf and
a short tail) or the double defect (`c = 4`). -/
theorem plateau_trunk_ends (hconn : Quiver.Connected fs.length (edgeW fs c))
    {P : Quiver.Pattern} {vs : List Nat}
    (hP : (∃ L, P = Quiver.dtilde L) ∨ P = Quiver.e6t ∨ P = Quiver.e7t ∨ P = Quiver.e8t)
    (hemb : Quiver.Embeds fs.length (edgeW fs c) P vs)
    (hni : ¬ Quiver.IsoTo fs.length (edgeW fs c) P vs) {x₀ x₁ x₂ : Nat}
    (hx₀ : x₀ < fs.length) (hx₁ : x₁ < fs.length) (hx₂ : x₂ < fs.length) (h02 : x₀ ≠ x₂)
    (hA0 : 0 < edgeW fs c x₁ x₀) (hA2 : 0 < edgeW fs c x₁ x₂)
    (e0 : Yc fs c x₀ = Yc fs c x₁) (e2 : Yc fs c x₂ = Yc fs c x₁) :
    (∀ x < fs.length, Yc fs c x ≤ Yc fs c x₁) ∧ (∀ i j, edgeW fs c i j ≤ 1) ∧
    (∀ x < fs.length, TrunkC fs c (Yc fs c x₁) x ∨
      (DescV fs.length (edgeW fs c) (Yc fs c) x ∧ Forky fs.length (edgeW fs c) x) ∨
        EndV fs.length (edgeW fs c) (Yc fs c) (Yc fs c x₁) x) ∧
    4 ≤ Yc fs c x₁ ∧ Yc fs c x₁ ≤ 10 ∧
    ∃ v u, v < fs.length ∧ u < fs.length ∧
      EndV fs.length (edgeW fs c) (Yc fs c) (Yc fs c x₁) v ∧ 0 < edgeW fs c v u ∧
      Yc fs c u = Yc fs c x₁ ∧
      (EndE2 fs.length (edgeW fs c) (Yc fs c) v u ∨ EndE1 fs.length (edgeW fs c) (Yc fs c) v u ∨
        EndDD fs.length (edgeW fs c) (Yc fs c) v u) := by
  have hq := content_cq hfs hv hc
  obtain ⟨hall, -, hs1, hdf, h4, h10, hX⟩ := clean_plateau_ends hq hconn
    (fun i _ => edgeW_loop fs c i) hP hemb hni hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2
  have ht := (plateau_trunk hfs hv hc hx₀ hx₁ hx₂ h02 hA0 hA2 e0 e2).2
  refine ⟨hall, hs1, fun x hx => ?_, h4, h10, hX⟩
  rcases ht x (hconn x₁ x hx₁ hx) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, hdf x hx h⟩)
  · exact Or.inr (Or.inr h)

end Model

end Trunk
end Semisimple
end N2
