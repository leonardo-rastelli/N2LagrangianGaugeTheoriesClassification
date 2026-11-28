import N2Classification.Catalogue.Search.Br2Bridge

/-!
# The double-edge cycle bridge (`br2_cycle2 : Br2Cycle2`)

Let the effective component of a generic content be a double edge `p = q` (`Ã₁`).

* **Labels** (`CQ.cyc2`): in a clean quiver two vertices whose only neighbours are each other,
  joined by an edge of weight `2`, have the same label, no allowance and exact balance.
* So the virtual `SO(4)` edges are absent (`triW_lab`), no factor is a `q` leg of a 3-gon, and
  by `c7b_conn` the content has exactly the two factors `p, q`; `(p, q)` is a double 2-gon edge
  (`Dbl`).
* **Tightness** (`cyc2_sum`, `cyc2_tight`, `cyc2_edge_eq`, `cyc2_beta`): as at a trunk vertex,
  every hyper is a 2-gon `p – q`, tight in the per-edge table.
* **Edge types** (`cyc2_types`): a hyper of edge weight `1` is of type `TEdge` from both ends
  (`cyc_cls`); a hyper of edge weight `2` (full, pseudoreal) is a full `SO(c+2) – USp(c)`
  bifundamental (`cyc2_tedge2`, using the tight table at both ends).
* **Realisation**: two `SU(c)` bifundamentals give `suLoop (c-1) 2`; a full or two half
  `SO(c+2) – USp(c)` bifundamentals give `soUspLoop (c/2) 1` (at `c = 4` the `SO(6)` is
  `SU(4)` through `Λ²`); mixtures are impossible (`cyc2_noSU`, `cyc2_noMix`).
-/

namespace N2
namespace Semisimple
namespace Trunk

set_option maxHeartbeats 4000000 in
/-- The arithmetic of a full pseudoreal 2-gon of edge weight `2` between two vertices of the
same label `c`, tight at both ends. -/
theorem cyc2_tedge2 (ra rb : Role) {c cma cmb βa βb : Nat}
    (hcond : (btHalf ra rb || btHalf rb ra || (btFull ra rb || btFull rb ra)) = true)
    (hpr : (ra.sdR && rb.sdR && (ra.prR != rb.prR)) = true)
    (hra : realR ra) (hrb : realR rb)
    (hoa : OwnOK ra c cma) (hob : OwnOK rb c cmb)
    (hβa0 : cma = 0 → βa = 0) (hβa4 : cma = 4 → βa = 2) (hβa6 : cma = 6 → βa = 2 ∨ βa = 4)
    (hβb0 : cmb = 0 → βb = 0) (hβb4 : cmb = 4 → βb = 2) (hβb6 : cmb = 6 → βb = 2 ∨ βb = 4)
    (hea : scN ra * (c + βa) = scD ra cma * rb.dimR)
    (heb : scN rb * (c + βb) = scD rb cmb * ra.dimR) :
    (ra = .soV (c + 2) ∧ rb = .uspF (c / 2) ∧ c % 2 = 0) ∨
    (ra = .uspF (c / 2) ∧ rb = .soV (c + 2) ∧ c % 2 = 0) := by
  cases ra <;> cases rb <;>
    simp only [btHalf, btFull, OwnOK, scN, scD, Role.dimR, Role.sdR, Role.prR, realR,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
      Bool.false_eq_true, reduceCtorEq,
      Role.soV.injEq, Role.uspF.injEq,
      false_or, or_false, false_and, and_false, true_and, and_true] at * <;>
    (repeat' split at hea) <;> (repeat' split at heb) <;> (try split at hpr) <;>
    omega

end Trunk
end Semisimple

namespace Quiver
namespace CleanTrunk

open Clean SOUSp SOUSpTrunk

theorem cyc2_fsum1 {n u : Nat} {g : Nat → Nat} (hu : u < n) (h : ∀ j < n, j ≠ u → g j = 0) :
    fsum n g = g u := by
  rw [Semisimple.fsum_eq_ssum]; exact Semisimple.ssum_single hu h

/-- **A double edge in a clean quiver**: two vertices whose only neighbours are each other,
joined by an edge of weight `2`, have the same label, and the balance is exact. -/
theorem CQ.cyc2 {n : Nat} {A : Nat → Nat → Nat} {Y : Nat → Nat} (hq : CQ n A Y) {x u : Nat}
    (hx : x < n) (hu : u < n) (hNx : ∀ j < n, 0 < A x j → j = u)
    (hNu : ∀ j < n, 0 < A u j → j = x) (hA : A x u = 2) :
    Y u = Y x ∧ NbIn n A x [u] ∧ deg n A x = 2 ∧ 2 ≤ Y x ∧ cl n A Y x = 0 ∧
      df n A Y x = 0 ∧ fsum n (fun j => A x j * Y j) = 2 * Y x := by
  have hAu : A u x = 2 := by rw [hq.symm]; exact hA
  have z : ∀ {p q : Nat}, (∀ j < n, 0 < A p j → j = q) → ∀ j < n, j ≠ q → A p j = 0 :=
    by
      intro p q hN j hj hne
      by_cases h : 0 < A p j
      · exact absurd (hN j hj h) hne
      · omega
  have dx : deg n A x = 2 := by
    unfold deg; rw [cyc2_fsum1 hu (z hNx)]; exact hA
  have du : deg n A u = 2 := by
    unfold deg; rw [cyc2_fsum1 hx (z hNu)]; exact hAu
  have sx : fsum n (fun j => A x j * Y j) = 2 * Y u := by
    rw [cyc2_fsum1 hu (fun j hj hne => by rw [z hNx j hj hne, Nat.zero_mul])]; rw [hA]
  have su : fsum n (fun j => A u j * Y j) = 2 * Y x := by
    rw [cyc2_fsum1 hx (fun j hj hne => by rw [z hNu j hj hne, Nat.zero_mul])]; rw [hAu]
  have dfz : ∀ {p q : Nat}, q < n → (∀ j < n, 0 < A p j → j = q) → deg n A q = 2 →
      df n A Y p = 0 := by
    intro p q hq' hN hdq
    have := df_le n A Y p
    by_cases e : df n A Y p = 1
    · exfalso
      unfold df at e
      split at e
      · rename_i h
        obtain ⟨-, -, j, hj, hA', hYj⟩ := h
        have := hN j hj hA'
        subst this
        have := hq.lo1 j hj hYj; omega
      · omega
    · omega
  have dfx := dfz hu hNx du
  have dfu := dfz hx hNu dx
  have clx : cl n A Y x = 0 := cl_two (by omega)
  have clu : cl n A Y u = 0 := cl_two (by omega)
  have bx := hq.bal x hx
  have bu := hq.bal u hu
  rw [sx, clx, dfx] at bx
  rw [su, clu, dfu] at bu
  have hY : Y u = Y x := by omega
  refine ⟨hY, fun j hj hp => by simp [hNx j hj hp], dx, ?_, clx, dfx, by rw [sx, hY]⟩
  have := hq.lo x hx
  by_cases e : Y x = 1
  · have := hq.lo1 x hx e; omega
  · omega

end CleanTrunk
end Quiver

namespace Semisimple
namespace Trunk

open Quiver (fsum)
open Quiver.CleanTrunk Quiver.SOUSpTrunk

/-- A double 2-gon edge `x = u`: the only 2-gon neighbour of each is the other, weight `2`. -/
structure Dbl (fs : List Factor) (c : List SHyper) (x u : Nat) : Prop where
  ltx : x < fs.length
  ltu : u < fs.length
  nx : ∀ j < fs.length, 0 < edgeW fs c x j → j = u
  nu : ∀ j < fs.length, 0 < edgeW fs c u j → j = x
  two : edgeW fs c x u = 2

theorem Dbl.symm {fs : List Factor} {c : List SHyper} {x u : Nat} (D : Dbl fs c x u) :
    Dbl fs c u x := ⟨D.ltu, D.ltx, D.nu, D.nx, by rw [edgeW_symm']; exact D.two⟩

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

theorem cyc2_vtx {x u : Nat} (D : Dbl fs c x u) :
    Yc fs c u = Yc fs c x ∧ NbIn fs.length (edgeW fs c) x [u] ∧
      Quiver.SOUSp.deg fs.length (edgeW fs c) x = 2 ∧ 2 ≤ Yc fs c x ∧
      Quiver.Clean.cl fs.length (edgeW fs c) (Yc fs c) x = 0 ∧
      Quiver.Clean.df fs.length (edgeW fs c) (Yc fs c) x = 0 ∧
      fsum fs.length (fun j => edgeW fs c x j * Yc fs c j) = 2 * Yc fs c x :=
  (content_cq hfs hv hc).cyc2 D.ltx D.ltu D.nx D.nu D.two

/-- The clean node budget is used up at a double-edge vertex. -/
theorem cyc2_sum {x u : Nat} (D : Dbl fs c x u) :
    lsum (c.map (Eh fs c x)) = 2 * Yc fs c x + cmc fs c x := by
  have hx := D.ltx
  obtain ⟨e1, hN, hdeg, hY2, -, -, hex⟩ := cyc2_vtx hfs hv hc D
  have hS := node_sum hfs hv hc hx
  rw [AY_eq] at hex
  rw [deg_eq] at hdeg
  have hsplit : lsum (c.map (Eh fs c x)) = lsum (c.map (ay fs c x)) +
      lsum (c.map fun h => dw fs x h * βc fs c x h) := by
    rw [← Quiver.lsum_map_add]; congr 1; apply List.map_congr_left; intro h _; exact Eh_split ..
  have hnb : ∀ h ∈ c, ∀ j, Gon2 (gaugeOf fs) h x j → j = u := by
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
        rcases hnb h hh j g with rfl
        omega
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

/-- Every hyper is tight at a double-edge vertex, and every hyper charged there is a 2-gon to
the other vertex. -/
theorem cyc2_tight {x u : Nat} (D : Dbl fs c x u) :
    (∀ h ∈ c, (fs.getD x .G2).data.target * Eh fs c x h =
      (2 * Yc fs c x + cmc fs c x) * contribAt (gaugeOf fs) x h) ∧
    ∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h x → Gon2 (gaugeOf fs) h x u := by
  have hx := D.ltx
  obtain ⟨-, hN, -, hY2, -⟩ := cyc2_vtx hfs hv hc D
  have hsum := cyc2_sum hfs hv hc D
  have hl := len_gaugeOf fs
  have hconf := hc x (hl ▸ hx)
  rw [targetAt, fac_gaugeOf fs hx] at hconf
  have htight : ∀ h ∈ c, (fs.getD x .G2).data.target * Eh fs c x h =
      (2 * Yc fs c x + cmc fs c x) * contribAt (gaugeOf fs) x h := by
    apply lsum_eq_of_le c (fun h hh => eh_le hfs hv hc h hh hx)
    rw [← lsum_map_mul_left', ← lsum_map_mul_left', hsum, hconf, Nat.mul_comm]
  refine ⟨htight, fun h hh hnt => ?_⟩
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
  subst hj'; exact g

/-- The double-edge 2-gons are tight in the per-edge table. -/
theorem cyc2_edge_eq {x u : Nat} (D : Dbl fs c x u)
    {h : SHyper} (hh : h ∈ c) (g : Gon2 (gaugeOf fs) h x u)
    {ra rb : Role} (hra : ra ∈ roles (fs.getD x .G2) (wAt h x))
    (hrb : rb ∈ roles (fs.getD u .G2) (wAt h u)) :
    scN ra * ew (gaugeOf fs) h * (Yc fs c u + βc fs c x h) =
      scD ra (cmc fs c x) * mulH h * rb.dimR := by
  have hx := D.ltx
  have hj := D.ltu
  obtain ⟨htight, -⟩ := cyc2_tight hfs hv hc D
  have ht := htight h hh
  have hs : Eh fs c x h = ew (gaugeOf fs) h * (Yc fs c u + βc fs c x h) := by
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
  have key : ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
      (scN ra * ew (gaugeOf fs) h * (Yc fs c u + βc fs c x h)) =
      ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
      (scD ra (cmc fs c x) * mulH h * rb.dimR) := by
    calc ((fs.getD x .G2).data.target * (2 * Yc fs c x + cmc fs c x)) *
          (scN ra * ew (gaugeOf fs) h * (Yc fs c u + βc fs c x h))
        = ((2 * Yc fs c x + cmc fs c x) * scN ra) *
          ((fs.getD x .G2).data.target * (ew (gaugeOf fs) h * (Yc fs c u + βc fs c x h))) := by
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

/-- The bonus `β` at a double-edge vertex. -/
theorem cyc2_beta {x u : Nat} (D : Dbl fs c x u) {h : SHyper} (hh : h ∈ c) :
    (cmc fs c x = 0 → βc fs c x h = 0) ∧ (cmc fs c x = 4 → βc fs c x h = 2) ∧
      (cmc fs c x = 6 → βc fs c x h = 2 ∨ βc fs c x h = 4) := by
  obtain ⟨hY, hN, -⟩ := cyc2_vtx hfs hv hc D
  refine ⟨(beta_cases x h).1, fun h4 => ?_, (beta_cases x h).2.2⟩
  rcases (beta_cases x h).2.1 h4 with e | e
  · exfalso
    obtain ⟨hA, j, g, hYj⟩ := beta_one e
    have := Yc_A1_le (c := c) hA
    have hj : j < fs.length := len_gaugeOf fs ▸ g.2.2.1
    have hjm := hN j hj (by have := edgeW_of_gon2 hh g; have := ew_pos (fs := fs) h; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjm
    subst hjm; omega
  · exact e

/-- **The edge types of a double edge.** A 2-gon of edge weight `1` is of type `TEdge`; one of
edge weight `2` (a full pseudoreal hyper) is an `SO(c+2) – USp(c)` full bifundamental. -/
theorem cyc2_types {x u : Nat} (D : Dbl fs c x u) {h : SHyper} (hh : h ∈ c)
    (g : Gon2 (gaugeOf fs) h x u) :
    ∃ ra ∈ roles (fs.getD x .G2) (wAt h x), ∃ rb ∈ roles (fs.getD u .G2) (wAt h u),
      (ew (gaugeOf fs) h = 1 → TEdge (Yc fs c x) ra rb h.half) ∧
      (ew (gaugeOf fs) h = 2 → h.half = false ∧
        ((ra = .soV (Yc fs c x + 2) ∧ rb = .uspF (Yc fs c x / 2) ∧ Yc fs c x % 2 = 0) ∨
         (ra = .uspF (Yc fs c x / 2) ∧ rb = .soV (Yc fs c x + 2) ∧ Yc fs c x % 2 = 0))) := by
  have hx := D.ltx
  have hu := D.ltu
  obtain ⟨hYu, -⟩ := cyc2_vtx hfs hv hc D
  obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh g
  obtain ⟨hox, -, -⟩ := own_ok hfs hv hc hh g hra hrb
  obtain ⟨hoj, -, -⟩ := own_ok hfs hv hc hh g.symm hrb hra
  rw [hYu] at hoj
  have heq := cyc2_edge_eq hfs hv hc D hh g hra hrb
  have heq' := cyc2_edge_eq hfs hv hc D.symm hh g.symm hrb hra
  rw [hYu] at heq
  obtain ⟨b0, b4, b6⟩ := cyc2_beta hfs hv hc D hh
  obtain ⟨b0', b4', b6'⟩ := cyc2_beta hfs hv hc D.symm hh
  refine ⟨ra, hra, rb, hrb, fun hew => ?_, fun hew => ?_⟩
  · rw [hew] at heq
    exact tedge_of ra rb h.half hcond hox hoj rfl b0 b4 b6 heq
  · have hhalf : h.half = false := by
      unfold ew at hew; split at hew
      · omega
      · rename_i e; simpa using e
    have hps : Pseudoreal (gaugeOf fs) h := by
      unfold ew at hew; rw [if_neg (by simp [hhalf])] at hew
      split at hew
      · assumption
      · omega
    have hm : mulH h = 2 := by simp [mulH, hhalf]
    rw [hew, hm] at heq heq'
    have fa := gon2_role_facts hfs hv hc hh g hra
    have fb := gon2_role_facts hfs hv hc hh g.symm hrb
    have hpr := (Catalogue.c7b_pseudoreal_gon2 g).mp hps
    rw [fac_gaugeOf fs hx, fac_gaugeOf fs hu, fa.2.2.1, fb.2.2.1, fa.2.2.2, fb.2.2.2] at hpr
    have hpr' := (Catalogue.c7b_bool_pr _ _ _ _).mpr hpr
    rw [hhalf] at hcond
    simp only [Bool.not_false, Bool.true_and] at hcond
    refine ⟨hhalf, cyc2_tedge2 ra rb hcond hpr' (role_real (fac_adm hfs hv hc hx) hra)
      (role_real (fac_adm hfs hv hc hu) hrb) hox hoj b0 b4 b6 b0' b4' b6' ?_ ?_⟩
    · have : scN ra * (Yc fs c x + βc fs c x h) * 2 = scD ra (cmc fs c x) * rb.dimR * 2 := by
        calc _ = scN ra * 2 * (Yc fs c x + βc fs c x h) := by ac_rfl
          _ = _ := by rw [heq]; ac_rfl
      omega
    · have : scN rb * (Yc fs c x + βc fs c u h) * 2 = scD rb (cmc fs c u) * ra.dimR * 2 := by
        calc _ = scN rb * 2 * (Yc fs c x + βc fs c u h) := by ac_rfl
          _ = _ := by rw [heq']; ac_rfl
      omega

end Model

end Trunk
end Semisimple
end N2

namespace N2
namespace Catalogue
namespace Search

open Semisimple Semisimple.Trunk

/-! ## Realising the two-node cycles -/

/-- Node `0` to `p`, node `1` to `q`. -/
def cyc2_φ (p q : Nat) : Nat → Nat
  | 0 => p
  | _ => q

theorem cyc2_list {α : Type} (f : α → Nat) : ∀ (l : List α), (∀ x ∈ l, 1 ≤ f x) →
    lsum (l.map f) = 2 →
    (∃ h, l = [h] ∧ f h = 2) ∨ (∃ h₁ h₂, l = [h₁, h₂] ∧ f h₁ = 1 ∧ f h₂ = 1)
  | [], _, e => by simp [lsum] at e
  | [x], _, e => by simp [lsum] at e; exact .inl ⟨x, rfl, e⟩
  | [x, y], hp, e => by
    simp [lsum] at e
    have := hp x (by simp); have := hp y (by simp)
    exact .inr ⟨x, y, rfl, by omega, by omega⟩
  | x :: y :: z :: t, hp, e => by
    simp only [List.map_cons, Quiver.lsum_cons] at e
    have := hp x (by simp); have := hp y (by simp); have := hp z (by simp)
    omega

/-- A two-node skeleton is realised by a content on two factors `p, q` whose hypers are the
edge hypers. -/
theorem cyc2_realizes {fs : List Factor} {c : List SHyper} (s : Skeleton) {p q : Nat}
    (hpq : p ≠ q) (hp : p < fs.length) (hq : q < fs.length)
    (hcov : ∀ y < fs.length, y = p ∨ y = q) (hlen : s.nodes.length = 2)
    (hk0 : kindAt s 0 ≠ .so4) (hk1 : kindAt s 1 ≠ .so4)
    (hK0 : KindOK (kindAt s 0) (fs.getD p .G2)) (hK1 : KindOK (kindAt s 1) (fs.getD q .G2))
    (hres : ∀ i < 2, (s.nodes.getD i dfltNode).residual = 0)
    (hE : ∀ e ∈ s.edges, e.a < 2 ∧ e.b < 2) (R : List (Edge × List SHyper))
    (hR : R.map Prod.fst = s.edges)
    (hRe : ∀ x ∈ R, EdgeReal fs (cyc2_φ p q) (cyc2_φ p q) s x.1 x.2)
    (hcR : c.Perm (R.flatMap Prod.snd)) : Realizes s fs c := by
  have nf : ∀ i < 2, nodeFacs s (cyc2_φ p q) (cyc2_φ p q) i = [cyc2_φ p q i] := by
    intro i hi
    unfold nodeFacs
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [if_neg hk0]
    · rw [if_neg hk1]
  refine ⟨cyc2_φ p q, cyc2_φ p q, ?_, ?_, ?_, R, [], hR, hRe, by rw [List.append_nil]; exact hcR,
    by simp, ?_⟩
  · have e : facList s (cyc2_φ p q) (cyc2_φ p q) = [p, q] := by
      unfold facList; rw [hlen]
      show nodeFacs s (cyc2_φ p q) (cyc2_φ p q) 0 ++ (nodeFacs s (cyc2_φ p q) (cyc2_φ p q) 1 ++ []) = _
      rw [nf 0 (by omega), nf 1 (by omega)]; rfl
    rw [e]
    refine c7b_perm_of_nodup_mem (by simp [hpq]) List.nodup_range fun a => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range]
    constructor
    · rintro (rfl | rfl) <;> assumption
    · intro ha; exact hcov a ha
  · intro i hi a ha
    rw [hlen] at hi
    rw [nf i hi, List.mem_singleton] at ha
    subst ha
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hK0
    · exact hK1
  · intro e he; rw [hlen]; exact hE e he
  · intro i hi a _
    rw [hlen] at hi
    rw [hres i hi]
    simp [lsum]

theorem cyc2_KA (n : Nat) : KindOK (.fac (.A n)) (.A n) := ⟨by simp [budget], .inl rfl⟩

/-- **`SU(N)` with two bifundamentals.** -/
theorem cyc2_suLoop {fs : List Factor} {c : List SHyper} {p q Y : Nat}
    (hpq : p ≠ q) (hp : p < fs.length) (hq : q < fs.length)
    (hcov : ∀ y < fs.length, y = p ∨ y = q) (hY : 2 ≤ Y)
    (hfp : fs.getD p .G2 = .A (Y - 1)) (hfq : fs.getD q .G2 = .A (Y - 1))
    {h₁ h₂ : SHyper} (hc : c.Perm [h₁, h₂])
    (P : ∀ h ∈ [h₁, h₂], Valid (gaugeOf fs) h ∧ h.half = false ∧ Gon2 (gaugeOf fs) h p q ∧
      Role.suF Y ∈ roles (fs.getD p .G2) (wAt h p) ∧
      Role.suF Y ∈ roles (fs.getD q .G2) (wAt h q)) : InCycle fs c := by
  refine ⟨suLoop (Y - 1) 2, .inl ⟨Y - 1, 2, by omega, Nat.le_refl _, rfl⟩, ?_⟩
  have hK : ∀ i < 2, kindAt (suLoop (Y - 1) 2) i = .fac (.A (Y - 1)) := by
    intro i hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  have hR : roleOf (.fac (.A (Y - 1))) .F = some (.suF Y) := by
    rw [cyc_roleOf_AF, show Y - 1 + 1 = Y by omega]
  have EH : ∀ h ∈ [h₁, h₂], ∀ e : Edge, e.a < 2 → e.b < 2 → e.ra = .F → e.rb = .F →
      cyc2_φ p q e.a ≠ cyc2_φ p q e.b →
      EdgeHyp fs (cyc2_φ p q) (cyc2_φ p q) (suLoop (Y - 1) 2) e h := by
    intro h hh e ha hb hra hrb hne
    obtain ⟨hvh, -, g, rp, rq⟩ := P h hh
    refine ⟨hvh, ?_⟩
    rw [hK _ hb, if_neg (by simp)]
    have gen : ∀ x < 2, ∀ y < 2, cyc2_φ p q x ≠ cyc2_φ p q y →
        Gon2 (gaugeOf fs) h (cyc2_φ p q x) (cyc2_φ p q y) ∧
        Role.suF Y ∈ roles (fs.getD (cyc2_φ p q x) .G2) (wAt h (cyc2_φ p q x)) ∧
        Role.suF Y ∈ roles (fs.getD (cyc2_φ p q y) .G2) (wAt h (cyc2_φ p q y)) := by
      intro x hx y hy hxy
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
        rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨g, rp, rq⟩
      · exact ⟨g.symm, rq, rp⟩
      · exact absurd rfl hxy
    obtain ⟨g', r1, r2⟩ := gen _ ha _ hb hne
    refine ⟨g', ⟨_, ?_, r1⟩, ⟨_, ?_, r2⟩⟩
    · rw [hK _ ha, hra]; exact hR
    · rw [hrb]; exact hR
  refine cyc2_realizes (suLoop (Y - 1) 2) hpq hp hq hcov (by simp [suLoop])
    (by rw [hK 0 (by omega)]; simp) (by rw [hK 1 (by omega)]; simp)
    (by rw [hK 0 (by omega), hfp]; exact cyc2_KA _) (by rw [hK 1 (by omega), hfq]; exact cyc2_KA _)
    (fun i hi => by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl)
    (fun e he => by
      simp only [suLoop, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      exact ⟨hi, Nat.mod_lt _ (by omega)⟩)
    [(⟨0, 1, .F, .F, false⟩, [h₁]), (⟨1, 0, .F, .F, false⟩, [h₂])] rfl ?_ (by simpa using hc)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl ⟨h₁, rfl, (P h₁ (by simp)).2.1, EH h₁ (by simp) _ (by show 0 < 2; omega) (by show 1 < 2; omega) rfl rfl
      (by simpa [cyc2_φ] using hpq)⟩
  · exact .inl ⟨h₂, rfl, (P h₂ (by simp)).2.1, EH h₂ (by simp) _ (by show 1 < 2; omega) (by show 0 < 2; omega) rfl rfl
      (by simpa [cyc2_φ] using hpq.symm)⟩

/-- **`SO(2n+2) × USp(2n)` with a full bifundamental or two half-bifundamentals.** -/
theorem cyc2_soUsp {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) {p q n : Nat}
    (hpq : p ≠ q) (hp : p < fs.length) (hq : q < fs.length)
    (hcov : ∀ y < fs.length, y = p ∨ y = q) {hs : List SHyper} (hc : c.Perm hs)
    (P : ∀ h ∈ hs, Valid (gaugeOf fs) h ∧ Gon2 (gaugeOf fs) h p q ∧
      Role.soV (2 * n + 2) ∈ roles (fs.getD p .G2) (wAt h p) ∧
      Role.uspF n ∈ roles (fs.getD q .G2) (wAt h q))
    (hshape : (∃ h, hs = [h] ∧ h.half = false) ∨
      (∃ h₁ h₂, hs = [h₁, h₂] ∧ h₁.half = true ∧ h₂.half = true)) : InCycle fs c := by
  obtain ⟨h₀, hh₀⟩ : ∃ h, h ∈ hs := by
    rcases hshape with ⟨h, rfl, -⟩ | ⟨h, -, rfl, -⟩ <;> exact ⟨h, by simp⟩
  obtain ⟨-, -, r0, r1⟩ := P h₀ hh₀
  have hA := cyc_soV_fac (cc := 2 * n) (hfs _ (getD_mem hp)) r0 (by omega)
  rw [show 2 * n / 2 = n by omega] at hA
  have r1' : Role.uspF (2 * n / 2) ∈ roles (fs.getD q .G2) (wAt h₀ q) := by
    rw [show 2 * n / 2 = n by omega]; exact r1
  have hn2 : 2 ≤ n := by rcases hA with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hB := cyc_uspF_fac (hfs _ (getD_mem hq)) r1' (by omega)
  rw [show 2 * n / 2 = n by omega] at hB
  refine ⟨soUspLoop n 1, .inr (.inl ⟨n, 1, hn2, Nat.le_refl _, rfl⟩), ?_⟩
  have hk1 : kindAt (soUspLoop n 1) 1 = .fac (.C n) := rfl
  have hk0 : kindAt (soUspLoop n 1) 0 ≠ .so4 ∧ KindOK (kindAt (soUspLoop n 1) 0) (fs.getD p .G2) ∧
      roleOf (kindAt (soUspLoop n 1) 0) (soRep n) = some (.soV (2 * n + 2)) := by
    show (soNode n).k ≠ .so4 ∧ KindOK (soNode n).k (fs.getD p .G2) ∧
      roleOf (soNode n).k (soRep n) = some (.soV (2 * n + 2))
    rcases hA with ⟨e, h6⟩ | ⟨e, h4⟩
    · have hn : n ≠ 2 := by omega
      simp only [soNode, soRep, if_neg hn]
      refine ⟨by simp, ⟨by simp only [budget]; omega, .inl e⟩, ?_⟩
      rw [cyc_roleOf_DV, show 2 * (n + 1) = 2 * n + 2 by omega]
    · obtain rfl : n = 2 := by omega
      exact ⟨by simp [soNode], ⟨by simp [budget], .inl e⟩, rfl⟩
  have hK1 : KindOK (kindAt (soUspLoop n 1) 1) (fs.getD q .G2) := by
    rw [hk1]
    refine ⟨by simp only [budget]; omega, ?_⟩
    rcases hB with e | ⟨e, h2⟩
    · exact .inl e
    · exact .inr ⟨by rw [h2], e⟩
  have EH : ∀ h ∈ hs, EdgeHyp fs (cyc2_φ p q) (cyc2_φ p q) (soUspLoop n 1)
      ⟨0, 1, soRep n, .F, false⟩ h := by
    intro h hh
    obtain ⟨hvh, g, rp, rq⟩ := P h hh
    refine ⟨hvh, ?_⟩
    show if kindAt (soUspLoop n 1) 1 = .so4 then _ else _
    rw [hk1, if_neg (by simp)]
    exact ⟨g, ⟨_, hk0.2.2, rp⟩, ⟨_, cyc_roleOf_CF n, rq⟩⟩
  refine cyc2_realizes (soUspLoop n 1) hpq hp hq hcov (by simp [soUspLoop]) hk0.1
    (by rw [hk1]; simp) hk0.2.1 hK1
    (fun i hi => by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · show (soNode n).residual = 0
        unfold soNode; split <;> rfl
      · rfl)
    (fun e he => by
      have : (soUspLoop n 1).edges = [⟨0, 1, soRep n, .F, false⟩] := rfl
      rw [this, List.mem_singleton] at he
      subst he; exact ⟨show 0 < 2 by omega, show 1 < 2 by omega⟩)
    [(⟨0, 1, soRep n, .F, false⟩, hs)] rfl ?_ (by simpa using hc)
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  rcases hshape with ⟨h, rfl, hh⟩ | ⟨h₁, h₂, rfl, e1, e2⟩
  · exact .inl ⟨h, rfl, hh, EH h (by simp)⟩
  · exact .inr ⟨h₁, h₂, rfl, rfl, e1, e2, EH h₁ (by simp), EH h₂ (by simp)⟩

theorem cyc2_noSU {Y : Nat} {fa fb : Factor} {wa wb : List Nat} (hfa : fa.Adm) (hfb : fb.Adm)
    (ea : fa = .A (Y - 1)) (eb : fb = .A (Y - 1)) (ev : Y % 2 = 0)
    (so : Role.soV (Y + 2) ∈ roles fa wa) (us : Role.uspF (Y / 2) ∈ roles fb wb) : False := by
  rcases cyc_soV_fac hfa so ev with ⟨e, -⟩ | ⟨-, e4⟩
  · rw [ea] at e; cases e
  · rcases cyc_uspF_fac hfb us (by omega) with e | ⟨e, -⟩ <;> rw [eb] at e <;> cases e

theorem cyc2_noMix {Y : Nat} {f : Factor} {w w' : List Nat} (hf : f.Adm) (ev : Y % 2 = 0)
    (so : Role.soV (Y + 2) ∈ roles f w) (us : Role.uspF (Y / 2) ∈ roles f w') : False := by
  have h4 : 4 ≤ Y := by rcases cyc_soV_fac hf so ev with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  rcases cyc_soV_fac hf so ev with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases cyc_uspF_fac hf us h4 with e' | ⟨e', -⟩ <;> rw [e] at e' <;> cases e'

/-- **The double-edge cycle bridge.** -/
theorem br2_cycle2 : Br2Cycle2 := by
  intro fs c G x₁ hx₁ hnb vs hlen hnd hmem hadj
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  obtain ⟨p, q, rfl⟩ : ∃ p q, vs = [p, q] := by
    match vs, hlen with
    | [p, q], _ => exact ⟨p, q, rfl⟩
  have hpq : p ≠ q := by simpa using hnd
  have e1 : effW fs c p q = 2 := (hadj 0 1 (by omega) (by omega)).trans (by decide)
  have rp : Quiver.Reach (effW fs c) x₁ p := (hmem p).mp (by simp)
  have rq : Quiver.Reach (effW fs c) x₁ q := (hmem q).mp (by simp)
  have nb : ∀ y, Quiver.Reach (effW fs c) x₁ y → ∀ j, 0 < effW fs c y j → j = p ∨ j = q := by
    intro y hy j hj
    have := (hmem j).mpr (.step hy hj); simpa using this
  have hpl : p < fs.length := (effW_supp fs c _ _ (by omega : 0 < effW fs c p q)).1
  have hql : q < fs.length := (effW_supp fs c _ _ (by omega : 0 < effW fs c p q)).2
  have nx : ∀ j < fs.length, 0 < effW fs c p j → j = q := by
    intro j _ hj
    rcases nb p rp j hj with rfl | rfl
    · rw [effW_loop] at hj; omega
    · rfl
  have nu : ∀ j < fs.length, 0 < effW fs c q j → j = p := by
    intro j _ hj
    rcases nb q rq j hj with rfl | rfl
    · rfl
    · rw [effW_loop] at hj; omega
  obtain ⟨hY, -⟩ := (content_cq_eff hfs hv hc).cyc2 hpl hql nx nu e1
  have htri : triW fs c p q = 0 := by
    refine Classical.byContradiction fun h => ?_
    exact triW_lab hfs hv hc (by omega) hY.symm
  have ew2 : edgeW fs c p q = 2 := by unfold effW at e1; omega
  have le : ∀ i j, edgeW fs c i j ≤ effW fs c i j := by intro i j; unfold effW; omega
  have D : Dbl fs c p q := ⟨hpl, hql, fun j hj h => nx j hj (by have := le p j; omega),
    fun j hj h => nu j hj (by have := le q j; omega), ew2⟩
  -- no `q` legs of 3-gons: every factor is `p` or `q`
  have hq₁ := c7b_reach_notQ hfs hv hc hnb (.refl x₁)
  have notQ : ∀ y < fs.length, ¬ c7b_IsQ fs c y := by
    rintro y - ⟨h, hh, p', u, t⟩
    have hp' := c7b_P_notQ hfs hv hc hh t
    have rp' := c7b_conn hfs hv hc G.noTri G.conn hx₁ hq₁.2 t.lt.1 hp'
    have ru : Quiver.Reach (effW fs c) x₁ u := .step rp' (c7b_effW_t3 hh t).1
    have ht : 0 < triW fs c p' u := by
      unfold triW
      refine Nat.lt_of_lt_of_le ?_ (c7b_le_lsum _ hh)
      rw [if_pos (.inl ⟨y, t⟩)]; omega
    have m1 : p' = p ∨ p' = q := by simpa using (hmem p').mpr rp'
    have m2 : u = p ∨ u = q := by simpa using (hmem u).mpr ru
    apply triW_lab hfs hv hc ht
    rcases m1 with e | e <;> rcases m2 with e' | e' <;> rw [e, e'] <;> omega
  have cov : ∀ y < fs.length, y = p ∨ y = q := fun y hy => by
    simpa using (hmem y).mpr (c7b_conn hfs hv hc G.noTri G.conn hx₁ hq₁.2 hy (notQ y hy))
  -- every hyper is a 2-gon `p – q`
  have allG : ∀ h ∈ c, Gon2 (gaugeOf fs) h p q := by
    intro h hh
    obtain ⟨a, ha, hnt⟩ := (hv h hh).2.2.1
    rw [len_gaugeOf] at ha
    rcases cov a ha with rfl | rfl
    · exact (cyc2_tight hfs hv hc D).2 h hh hnt
    · exact ((cyc2_tight hfs hv hc D.symm).2 h hh hnt).symm
  have hsum : lsum (c.map (ew (gaugeOf fs))) = 2 := by
    rw [← ew2, edgeW_eq]; congr 1; apply List.map_congr_left; intro h hh
    rw [if_pos (allG h hh)]
  have hfp := hfs _ (getD_mem hpl)
  have hfq := hfs _ (getD_mem hql)
  have covs : ∀ y < fs.length, y = q ∨ y = p := fun y hy => (cov y hy).symm
  rcases cyc2_list (ew (gaugeOf fs)) c (fun h _ => ew_pos (fs := fs) h) hsum with
    ⟨h, hcl, hw⟩ | ⟨h₁, h₂, hcl, w1, w2⟩
  · -- one full pseudoreal hyper: `SO(c+2) × USp(c)` full bifundamental
    have hh : h ∈ c := by rw [hcl]; simp
    obtain ⟨ra, hra, rb, hrb, -, H2⟩ := cyc2_types hfs hv hc D hh (allG h hh)
    obtain ⟨hhalf, ⟨rfl, rfl, he⟩ | ⟨rfl, rfl, he⟩⟩ := H2 hw
    · refine cyc2_soUsp hfs (n := Yc fs c p / 2) hpq hpl hql cov (List.Perm.of_eq hcl) ?_
        (.inl ⟨h, rfl, hhalf⟩)
      intro h' hh'
      rw [List.mem_singleton] at hh'; subst hh'
      refine ⟨hv _ hh, allG _ hh, ?_, hrb⟩
      rw [show 2 * (Yc fs c p / 2) + 2 = Yc fs c p + 2 by omega]; exact hra
    · refine cyc2_soUsp hfs (n := Yc fs c p / 2) (Ne.symm hpq) hql hpl covs (List.Perm.of_eq hcl) ?_
        (.inl ⟨h, rfl, hhalf⟩)
      intro h' hh'
      rw [List.mem_singleton] at hh'; subst hh'
      refine ⟨hv _ hh, (allG _ hh).symm, ?_, hra⟩
      rw [show 2 * (Yc fs c p / 2) + 2 = Yc fs c p + 2 by omega]; exact hrb
  · -- two hypers of edge weight `1`
    have cls : ∀ h ∈ c, ew (gaugeOf fs) h = 1 →
        CycCls (Yc fs c p) (fs.getD p .G2) (fs.getD q .G2) (wAt h p) (wAt h q) h.half := by
      intro h hh hw
      obtain ⟨ra, hra, rb, hrb, T1, -⟩ := cyc2_types hfs hv hc D hh (allG h hh)
      obtain ⟨rb', hrb', ra', hra', T1', -⟩ := cyc2_types hfs hv hc D.symm hh (allG h hh).symm
      have t := T1 hw
      have t' := T1' hw
      rw [hY] at t'
      exact cyc_cls hfp hfq hra hrb hra' hrb' t t'
    have m1 : h₁ ∈ c := by rw [hcl]; simp
    have m2 : h₂ ∈ c := by rw [hcl]; simp
    have mem : ∀ h ∈ [h₁, h₂], h = h₁ ∨ h = h₂ := by intro h hh; simpa using hh
    have e2 : ∀ Y : Nat, Y % 2 = 0 → 2 * (Y / 2) + 2 = Y + 2 := fun Y h => by omega
    rcases cls h₁ m1 w1 with ⟨f1, hY2, ea, eb, s1, s2⟩ | ⟨t1, ev, so1, us1⟩ | ⟨t1, ev, us1, so1⟩ <;>
      rcases cls h₂ m2 w2 with ⟨f2, -, ea', eb', s1', s2'⟩ | ⟨t2, ev', so2, us2⟩ | ⟨t2, ev', us2, so2⟩
    · refine cyc2_suLoop hpq hpl hql cov hY2 ea eb (List.Perm.of_eq hcl) fun h hh => ?_
      rcases mem h hh with rfl | rfl
      · exact ⟨hv _ m1, f1, allG _ m1, s1, s2⟩
      · exact ⟨hv _ m2, f2, allG _ m2, s1', s2'⟩
    · exact (cyc2_noSU hfp hfq ea eb ev' so2 us2).elim
    · exact (cyc2_noSU hfq hfp eb ea ev' so2 us2).elim
    · exact (cyc2_noSU hfp hfq ea' eb' ev so1 us1).elim
    · refine cyc2_soUsp hfs (n := Yc fs c p / 2) hpq hpl hql cov (List.Perm.of_eq hcl) ?_
        (.inr ⟨h₁, h₂, rfl, t1, t2⟩)
      intro h hh
      rw [e2 _ ev]
      rcases mem h hh with rfl | rfl
      · exact ⟨hv _ m1, allG _ m1, so1, us1⟩
      · exact ⟨hv _ m2, allG _ m2, so2, us2⟩
    · exact (cyc2_noMix hfp ev so1 us2).elim
    · exact (cyc2_noSU hfq hfp eb' ea' ev so1 us1).elim
    · exact (cyc2_noMix hfp ev so2 us1).elim
    · refine cyc2_soUsp hfs (n := Yc fs c p / 2) (Ne.symm hpq) hql hpl covs
        (List.Perm.of_eq hcl) ?_ (.inr ⟨h₁, h₂, rfl, t1, t2⟩)
      intro h hh
      rw [e2 _ ev]
      rcases mem h hh with rfl | rfl
      · exact ⟨hv _ m1, (allG _ m1).symm, so1, us1⟩
      · exact ⟨hv _ m2, (allG _ m2).symm, so2, us2⟩

end Search
end Catalogue
end N2
