import Targets.HiggslessDtilde
import N2Classification.Higgsless.DTilde.PathM2

/-!
# Branch `ub-dpath` (`dpa_`): path-type mixed `SO(7)` in `D̃` — **proved**

`dpa_pathW` (no hypothesis): every flavor-free, `D4Uniform`, realised `D̃_{L+5}` skeleton with an
`SO(7)` acting through `8_s` towards a **non-leaf** vertex and through another irrep on another
edge (`¬ dtl_LeafMix`) has a Higgs witness, for every length.

Proof (`Higgsless/DTilde/Path*.lean`):
* clean labels `Z` (`budget/4` at `SO`-type, `2n` at `USp`-type vertices) are exactly concave
  along the path, with fork conditions `Z₁ + 4 ≤ 2Z₀`, `Z_{M-1} + 4 ≤ 2Z_M` (`PathZ`);
* the `USp` vertex seeing the `8_s` has `Z ≥ 6`, so the mixed `SO(7)` is a fork and the chain
  starts `SO(7)[SU(2), SU(2)] – USp(6) – SO(8) – USp(6)` (`dpa_fork`, `dpa_end0/M`, `dpa_local`);
* `M ≥ 3`: `tkX tkU6` or `tkX tkU7` embeds, and its `TkEnd` witness transports (`dpa_wit_long`);
* `M = 2`: the far fork is an `SO(7)` (an `SO(8)` leaves an unfillable residual), and the member
  is one of `dtB3Sk0` (`dpa_wit_m2`, 39 certified configurations); `M = 1` is impossible.

`dpa_adeH_dtB3`: **`adeH_dtB3` from `adeH_dtLeafMix` alone** (`adeH_dtPathIso` is no longer
needed; its trunk form is not used: the end witness is applied through an embedding).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue Quiver HU

theorem dpa_filter_one {l : List Edge} {p : Edge → Bool} :
    ∀ {k0 : Nat}, k0 < l.length → (∀ k < l.length, p (l.getD k dE) = true ↔ k = k0) →
      (l.filter p).length = 1 := by
  induction l with
  | nil => intro k0 h; simp at h
  | cons x xs ih =>
    intro k0 hk0 h
    rw [List.filter_cons]
    cases k0 with
    | zero =>
      have hx : p x = true := (h 0 (by simp)).mpr rfl
      rw [if_pos hx, List.length_cons]
      have : xs.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have := (h (i + 1) (by simp; omega)).mp (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
          exact hpy)
        omega
      rw [this]; rfl
    | succ k0 =>
      have hx : p x = false := by
        cases hpx : p x
        · rfl
        · have := (h 0 (by simp)).mp (by simpa using hpx); omega
      rw [if_neg (by rw [hx]; decide)]
      refine ih (by simpa using hk0) fun k hk => ?_
      have := h (k + 1) (by simp; omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at this
      rw [List.getD_eq_getElem?_getD]
      constructor
      · intro hp; have := this.mp hp; omega
      · intro hk'; exact this.mpr (by omega)

section
open TreeCtx

/-- A leaf of `D̃` has one skeleton edge. -/
theorem dpa_leaf_deg {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M)) {fs : List Factor}
    {c : List SHyper} (D : RealData s fs c) (hM : 1 ≤ M) {q : Nat} (hq1 : M < q) (hq2 : q < M + 5) :
    dtl_deg s (C.vx q) = 1 := by
  have hj : q - M - 1 < 4 := by omega
  have E := dt_E_leaf C (M := M) hj
  rw [show M + 1 + (q - M - 1) = q by omega] at E
  have he : q - M - 1 < (dtilde M).edges.length := dt_lt (by omega)
  unfold dtl_deg
  refine dpa_filter_one (k0 := C.ks (q - M - 1)) (C.ks_lt _ he) fun k hk => ?_
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro hi
    obtain ⟨e, he', rfl, b, hE⟩ := dpa_inc C D (a := q) hq2 hk hi
    rcases dt_inc C he' hE with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h1, -⟩
    · omega
    · omega
    · omega
    · rw [h1]
  · rintro rfl
    exact Ends.inc C he E

end

/-- **Path-type mixed `SO(7)`: a Higgs witness** (every length). -/
theorem dpa_pathW (fs : List Factor) (c : List SHyper) (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hU : D4Uniform fs c) (s : Skeleton) (L : Nat) (hb : budgetOK s = true)
    (hf : ffB s = true) (hS : EffShape s (dtilde (L + 1))) (hR : Realizes s fs c)
    (hlm : ¬ dtl_LeafMix s) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨vs, hiso⟩ := hS
  have hrng : ∀ M, ∀ e ∈ (dtilde M).edges, e.1 < (dtilde M).m ∧ e.2 < (dtilde M).m := by
    intro M e he
    rw [dt_m]
    simp only [dtilde, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl) | h
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · unfold chainEdges at h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      simp at hi; exact ⟨by omega, by omega⟩
  obtain ⟨C, hCvs⟩ := treeCtx_of hiso hf (tree_simple (Or.inr (Or.inl ⟨L + 1, rfl⟩))).1
    (tree_simple (Or.inr (Or.inl ⟨L + 1, rfl⟩))).2 (hrng (L + 1))
  have hM : 1 ≤ L + 1 := by omega
  refine Classical.byContradiction fun hW => hlm ?_
  intro X k k' hk hk' hx hx' hB hSk hV
  refine Classical.byContradiction fun hdeg => hW ?_
  have hX : X < s.nodes.length := by
    have hmem : s.edges.getD k dE ∈ s.edges := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
    have := D.ends _ hmem
    rcases hx with h | h <;> rw [← h]
    · exact this.1
    · exact this.2
  obtain ⟨x, hxm, rfl⟩ := C.aff_vx_surj hX
  rw [dt_m] at hxm
  obtain ⟨e, he, rfl, q, hE⟩ := dpa_inc C D hxm hk hx
  obtain ⟨e', he', rfl, w, hE'⟩ := dpa_inc C D hxm hk' hx'
  have hq : q ≤ L + 1 := by
    refine Classical.byContradiction fun hq => hdeg ?_
    have hl := TreeCtx.Ends.lt C he hE
    rw [dt_m] at hl
    have : ade_oend (C.vx x) (s.edges.getD (C.ks e) dE) = C.vx q := TreeCtx.Ends.oend C he hE
    rw [this]
    exact dpa_leaf_deg C D hM (by omega) hl.2
  have hB' : C.K x = .fac (.B 3) := hB
  have hS' : C.Rp e x = .S := hSk
  have hV' : C.Rp e' x ≠ .S := hV
  by_cases h3 : 3 ≤ L + 1
  · exact dpa_wit_long C D hfs hff hb hM h3 he hE hq hB' hS' he' hE' hV' hR
  by_cases h2 : L + 1 = 2
  · have hL : L = 1 := by omega
    subst hL
    have hiso2 : IsoTo s.nodes.length (effAdj s) dpaP2 vs := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hiso
      exact ⟨h1, h2, h3, h4, fun a b ha hb' => by rw [h5 a b ha hb', dpaP2_adj a ha b hb']⟩
    obtain ⟨C2, hC2⟩ := treeCtx_of hiso2 hf (by decide) (by decide) (by decide)
    exact dpa_wit_m2 C C2 (by rw [hC2, hCvs]) D hfs hff hb hf hU hR he hE hq hB' hS' he' hE' hV'
  · exfalso
    have := (dpa_fork C D hfs hff hb hM he hE hq hB' hS' he' hE' hV').1
    omega

/-- **`adeH_dtB3` from the leaf-type hypothesis alone.** -/
theorem dpa_adeH_dtB3 (hL : adeH_dtLeafMix) : adeH_dtB3 := by
  intro fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB⟩
  by_cases hlm : dtl_LeafMix s
  · exact hL fs c hfs hconn hpos hv hc hff hn ⟨hU, s, L, hb, hf, hS, hR, hB, hlm⟩
  · exact Or.inr (dpa_pathW fs c hfs hff hU s L hb hf hS hR hlm)

end Higgsless
end N2
