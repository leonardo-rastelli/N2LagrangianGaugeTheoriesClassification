import N2Classification.Higgsless.Cover.FbShape
import N2Classification.Higgsless.Witness.ParamChains

/-!
# Family (c): the `SO(7)`-spinor `D_n`-type family, every `m = 8 + 4k` (`fb_`)

`USp(m)[SO((m+4)/2)², SO(m)[USp(m−4)[⋯ SO(12)[USp(8)[SO(7)_S[X]]]]]]`, where the `SO(7)–USp(8)`
edge is the spinor and `X` is any tail (`SU(2)` through the spinor `½(8, 2)`, or through the
vector with a `½𝟐` at the `SU(2)`).

**Pattern numbering** (that of `pm_spinCQ k`, `Witness/ParamChains.lean`): `0` `USp(m)`, `1, 2`
`SO(6+2k)`, `3` `SO(7)` (spinor), `4 + j` the chain from `USp(8)` (`j = 0`) to `SO(m)`
(`j = 2k − 1`): `USp(8+2j)` for `j` even, `SO(10+2j)` for `j` odd.

* `fb_spinC_shape`: **every skeleton** whose first `2k + 4` nodes and `2k + 3` edges are the
  pattern (`FbShape s (pm_spinCQ k) …`), whatever its other nodes, edges and residuals, has a
  Higgs witness for every flavor-free realisation (`k ≥ 1`, i.e. `m ≥ 12`; no `D4Uniform`).
* `fb_spinCSk k b`: the canonical skeleta (`b = true`: `SO(7)–SU(2)` spinor edge; `b = false`:
  vector edge and `½𝟐` at the `SU(2)`), `fb_spinC_wit`.
* `m = 8` (`k = 0`): `fb_spinC8_shape`, `fb_spinC8Sk`, `fb_spinC8_wit` (`wSpinC8`, `SU(4)` legs
  through `Λ²`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The pattern -/

/-- Kinds, pattern numbering. -/
def fbc_K (k v : Nat) : Kind :=
  if v = 0 then .fac (.C (4 + 2 * k)) else if v ≤ 2 then .fac (.D (3 + k))
  else if v = 3 then .fac (.B 3) else if (v - 4) % 2 = 0 then .fac (.C v) else .fac (.D (v + 1))

/-- Irreps on the pattern edges. -/
def fbc_R (v : Nat) : Rep :=
  if v = 3 then .S else if v = 0 ∨ (4 ≤ v ∧ (v - 4) % 2 = 0) then .F else .V

/-- Roles. -/
def fbc_ρ (k v : Nat) : Role :=
  if v = 0 then .uspF (4 + 2 * k) else if v ≤ 2 then .soV (6 + 2 * k)
  else if v = 3 then .so7S else if (v - 4) % 2 = 0 then .uspF v else .soV (2 * v + 2)

/-- An incident pattern edge. -/
def fbc_rep (v : Nat) : Nat :=
  if v ≤ 1 then 0 else if v = 2 then 1 else if v = 3 then 2 else v - 1

/-- The ends of the pattern edges. -/
theorem fbc_ends (k : Nat) {e : Nat} (he : e < (pm_spinCQ k).ne) :
    (e = 0 ∧ (pm_spinCQ k).eso e = 1 ∧ (pm_spinCQ k).esp e = 0) ∨
    (e = 1 ∧ (pm_spinCQ k).eso e = 2 ∧ (pm_spinCQ k).esp e = 0) ∨
    (e = 2 ∧ (pm_spinCQ k).eso e = 3 ∧ (pm_spinCQ k).esp e = 4) ∨
    (3 ≤ e ∧ (e - 3) % 2 = 0 ∧ (pm_spinCQ k).eso e = e + 2 ∧ (pm_spinCQ k).esp e = e + 1) ∨
    (3 ≤ e ∧ (e - 3) % 2 = 1 ∧ (pm_spinCQ k).eso e = e + 1 ∧
      (pm_spinCQ k).esp e = if e - 3 + 1 = 2 * k then 0 else e + 2) := by
  have hne : (pm_spinCQ k).ne = 3 + 2 * k := by
    show (pm_spinCPatQ k).ne = _
    rw [pm_spinCPatQ, insQ_ne]; rfl
  have heso : ∀ e, (pm_spinCQ k).eso e = (pm_spinCPatQ k).eso e := fun _ => rfl
  have hesp : ∀ e, (pm_spinCQ k).esp e = (pm_spinCPatQ k).esp e := fun _ => rfl
  rw [hne] at he
  rw [heso, hesp]
  have h3 : wSpinC8Q.ne = 3 := rfl
  by_cases hlt : e < 3
  · have hlt' : e < wSpinC8Q.ne := by rw [h3]; exact hlt
    unfold pm_spinCPatQ
    rw [insQ_eso_old _ _ _ _ hlt']
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
    · left; rw [insQ_esp_old _ _ _ _ hlt' (by decide)]; decide
    · right; left; rw [insQ_esp_old _ _ _ _ hlt' (by decide)]; decide
    · right; right; left; rw [insQ_esp_e0 _ _ _ _ hlt']; decide
  · obtain ⟨j, rfl⟩ : ∃ j, e = 3 + j := ⟨e - 3, by omega⟩
    have hj : j < 2 * k := by omega
    unfold pm_spinCPatQ
    rw [show 3 + j = wSpinC8Q.ne + j by rw [h3], insQ_eso_new _ _ _ _ hj,
      insQ_esp_new _ _ _ _ hj]
    have hu : wSpinC8Q.esp 2 = 0 := rfl
    rw [hu]
    simp only [insEdge, h3]
    by_cases hp : j % 2 = 0
    · right; right; right; left
      simp only [hp, if_true]; refine ⟨by omega, by omega, by omega, by omega⟩
    · right; right; right; right
      simp only [hp, if_false]
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show 3 + j - 3 = j by omega]
      split <;> omega

theorem fbc_ne (k : Nat) : (pm_spinCQ k).ne = 3 + 2 * k := by
  show (pm_spinCPatQ k).ne = _
  rw [pm_spinCPatQ, insQ_ne]; rfl

theorem fbc_so_lt (k : Nat) {v : Nat} (h : v < 4) : (pm_spinCQ k).so v = wSpinC8Q.so v := by
  show (insQ wSpinC8Q 2 4 k).so v = _
  simp only [insQ, h, if_true]

theorem fbc_so_ge (k : Nat) {v : Nat} (h : ¬ v < 4) : (pm_spinCQ k).so v = ((v - 4) % 2 == 1) := by
  show (insQ wSpinC8Q 2 4 k).so v = _
  simp only [insQ, h, if_false]

theorem fbc_cases (v : Nat) : v = 0 ∨ (1 ≤ v ∧ v ≤ 2) ∨ v = 3 ∨ (4 ≤ v ∧ (v - 4) % 2 = 0) ∨
    (4 ≤ v ∧ (v - 4) % 2 = 1) := by omega

theorem fbc_c0 (k : Nat) : fbc_K k 0 = .fac (.C (4 + 2 * k)) ∧ fbc_R 0 = .F ∧
    fbc_ρ k 0 = .uspF (4 + 2 * k) ∧ (pm_spinCQ k).so 0 = false ∧ (pm_spinCQ k).dim 0 = 8 + 4 * k := by
  refine ⟨rfl, rfl, rfl, by rw [fbc_so_lt k (by omega)]; rfl, rfl⟩

theorem fbc_c12 (k : Nat) {v : Nat} (h1 : 1 ≤ v) (h2 : v ≤ 2) : fbc_K k v = .fac (.D (3 + k)) ∧
    fbc_R v = .V ∧ fbc_ρ k v = .soV (6 + 2 * k) ∧ (pm_spinCQ k).so v = true ∧
    (pm_spinCQ k).dim v = 6 + 2 * k := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fbc_K, show v ≠ 0 by omega, h2]
  · simp [fbc_R, show v ≠ 0 by omega, show v ≠ 3 by omega, show ¬ 4 ≤ v by omega]
  · simp [fbc_ρ, show v ≠ 0 by omega, h2]
  · rw [fbc_so_lt k (by omega)]
    rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl <;> rfl
  · show pm_spinCDim k v = _
    simp [pm_spinCDim, show v ≠ 0 by omega]; omega

theorem fbc_c3 (k : Nat) : fbc_K k 3 = .fac (.B 3) ∧ fbc_R 3 = .S ∧ fbc_ρ k 3 = .so7S ∧
    (pm_spinCQ k).so 3 = true ∧ (pm_spinCQ k).dim 3 = 8 := by
  refine ⟨rfl, rfl, rfl, by rw [fbc_so_lt k (by omega)]; rfl, rfl⟩

theorem fbc_cU (k : Nat) {v : Nat} (h1 : 4 ≤ v) (hp : (v - 4) % 2 = 0) : fbc_K k v = .fac (.C v) ∧
    fbc_R v = .F ∧ fbc_ρ k v = .uspF v ∧ (pm_spinCQ k).so v = false ∧
    (pm_spinCQ k).dim v = 2 * v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fbc_K, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · simp [fbc_R, show v ≠ 3 by omega, h1, hp]
  · simp [fbc_ρ, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · rw [fbc_so_ge k (by omega), hp]; rfl
  · show pm_spinCDim k v = _
    rw [pm_spinCDim_ge k v h1, if_pos hp]; omega

theorem fbc_cO (k : Nat) {v : Nat} (h1 : 4 ≤ v) (hp : (v - 4) % 2 = 1) :
    fbc_K k v = .fac (.D (v + 1)) ∧ fbc_R v = .V ∧ fbc_ρ k v = .soV (2 * v + 2) ∧
    (pm_spinCQ k).so v = true ∧ (pm_spinCQ k).dim v = 2 * v + 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fbc_K, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · simp [fbc_R, show v ≠ 3 by omega, show v ≠ 0 by omega, hp]
  · simp [fbc_ρ, show v ≠ 0 by omega, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega, hp]
  · rw [fbc_so_ge k (by omega), hp]; rfl
  · show pm_spinCDim k v = _
    rw [pm_spinCDim_ge k v h1, if_neg (by omega)]; omega

theorem fb_roleOf_CF (n : Nat) : roleOf (.fac (.C n)) .F = some (.uspF n) := by
  rcases n with _ | _ | _ | n <;> rfl

/-- **Pattern facts** of family (c), `k ≥ 1`. -/
theorem fbc_facts (k : Nat) (hk : 1 ≤ k) :
    FbFacts (pm_spinCQ k) (2 * k + 4) (fbc_K k) fbc_R (fbc_ρ k) fbc_rep where
  wf := pm_spinCQ_wf k
  bnd e he := by
    have := fbc_ne k
    rcases fbc_ends k he with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ |
      ⟨_, _, h1, h2⟩ <;> rw [h1, h2] <;> try omega
    split <;> omega
  kind v _ := by
    rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(fbc_c0 k).1]; simp
    · rw [(fbc_c12 k h1 h2).1]; simp
    · rw [(fbc_c3 k).1]; simp
    · rw [(fbc_cU k h1 h2).1]; simp
    · rw [(fbc_cO k h1 h2).1]; simp
  role v _ := by
    refine ⟨fbc_ρ k v, ?_, ?_⟩
    · rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a, b, c, -⟩ := fbc_c0 k; rw [a, b, c]; exact fb_roleOf_CF _
      · obtain ⟨a, b, c, -⟩ := fbc_c12 k h1 h2; rw [a, b, c]
        simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
      · obtain ⟨a, b, c, -⟩ := fbc_c3 k; rw [a, b, c]; rfl
      · obtain ⟨a, b, c, -⟩ := fbc_cU k h1 h2; rw [a, b, c]
        exact fb_roleOf_CF _
      · obtain ⟨a, b, c, -⟩ := fbc_cO k h1 h2; rw [a, b, c]
        simp only [roleOf, Option.some.injEq, Role.soV.injEq]; omega
    · rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [(fbc_c0 k).2.2.1]; rfl
      · rw [(fbc_c12 k h1 h2).2.2.1]; rfl
      · rw [(fbc_c3 k).2.2.1]; rfl
      · rw [(fbc_cU k h1 h2).2.2.1]; rfl
      · rw [(fbc_cO k h1 h2).2.2.1]; rfl
  sd v _ := by
    rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨-, -, c, d, e⟩ := fbc_c0 k; rw [c, d, e]
      simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq, true_and]; omega
    · obtain ⟨-, -, c, d, e⟩ := fbc_c12 k h1 h2; rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := fbc_c3 k; rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := fbc_cU k h1 h2; rw [c, d, e]; rfl
    · obtain ⟨-, -, c, d, e⟩ := fbc_cO k h1 h2; rw [c, d, e]; rfl
  rep v hv := by
    have hne := fbc_ne k
    unfold fbc_rep
    by_cases h1 : v ≤ 1
    · simp only [h1, if_true]
      refine ⟨by omega, ?_⟩
      rcases fbc_ends k (e := 0) (by omega) with ⟨_, a, b⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try omega
    by_cases h2 : v = 2
    · subst h2
      simp only [show ¬ (2 ≤ 1) by omega, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rcases fbc_ends k (e := 1) (by omega) with ⟨h, _⟩ | ⟨_, a, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try omega
    by_cases h3 : v = 3
    · subst h3
      simp only [show ¬ (3 ≤ 1) by omega, show (3 : Nat) ≠ 2 by omega, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rcases fbc_ends k (e := 2) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, a, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        try omega
    · simp only [h1, h2, h3, if_false]
      refine ⟨by omega, ?_⟩
      rcases fbc_ends k (e := v - 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, a, b⟩ |
        ⟨_, _, a, b⟩ <;> try omega
  single4 v _ h4 e he e' he' hve hve' := by
    have hv12 : (v = 1 ∨ v = 2) := by
      rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [(fbc_c0 k).1] at h4; simp at h4
      · omega
      · rw [(fbc_c3 k).1] at h4; simp at h4
      · rw [(fbc_cU k h1 h2).1] at h4; simp at h4
      · rw [(fbc_cO k h1 h2).1] at h4; simp at h4; omega
    have g : ∀ e, e < (pm_spinCQ k).ne → (v = (pm_spinCQ k).eso e ∨ v = (pm_spinCQ k).esp e) →
        e = v - 1 := by
      intro e he hve
      rcases fbc_ends k he with ⟨_, a, b⟩ | ⟨_, a, b⟩ | ⟨_, a, b⟩ | ⟨_, _, a, b⟩ | ⟨_, _, a, b⟩ <;>
        rw [a, b] at hve <;> try omega
      split at hve <;> omega
    rw [g e he hve, g e' he' hve']

/-- **Family (c), `m = 8 + 4k ≥ 12`, on every pattern-shaped skeleton.** -/
theorem fb_spinC_shape {s : Skeleton} (k : Nat) (hk : 1 ≤ k)
    {τ σ : Nat → Nat} (S : FbShape s (pm_spinCQ k) (2 * k + 4) (fbc_K k) fbc_R τ σ)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  refine fb_shape_spin S (fbc_facts k hk) hfs hff hR (pm_spinC k hk) ?_ ?_
  · have hs : (pm_spinC k hk).s = ⟨2, true⟩ := rfl
    have hss : (pm_spinC k hk).ss = [⟨2, false⟩, ⟨2, true⟩, ⟨2, false⟩] := rfl
    rw [hs, hss, fbc_ne]
    refine ⟨by show 2 < 3 + 2 * k; omega, fun t ht => ?_⟩
    simp at ht; rcases ht with rfl | rfl | rfl <;> show 2 < 3 + 2 * k <;> omega
  · intro v _ hv
    unfold insSpin at hv
    by_cases h : v < 4
    · simp only [h, if_true] at hv
      have : v = 3 := by
        rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hv (by decide)
      subst this; rfl
    · simp [h] at hv

/-! ## Canonical skeleta -/

/-- The node of kind `k`, label `l`, residual `r`. -/
def fb_node (k : Kind) (l r : Nat) : Node := ⟨k, l, r⟩

/-- Pattern nodes of family (c) (labels: `dim` of the defining irrep, `SO(N)`: `N − 2`). -/
def fbc_nodes (k : Nat) : List Node :=
  (List.range (2 * k + 4)).map fun v =>
    fb_node (fbc_K k v) (if fbc_R v = .F then pm_spinCDim k v else pm_spinCDim k v - 2) 0

/-- **Canonical skeleta of family (c)**, `m = 8 + 4k`: the pattern, then the `SU(2)` tail (node
`2k + 4`), through the spinor (`b = true`) or the vector with `½𝟐` at the `SU(2)` (`b = false`). -/
def fb_spinCSk (k : Nat) (b : Bool) : Skeleton :=
  ⟨fbc_nodes k ++ [fb_node (.fac (.A 1)) 2 (if b then 0 else 1)],
   (pm_spinCQ k).edges.map (fb_edge id fbc_R) ++
     [⟨3, 2 * k + 4, if b then .S else .V, .F, true⟩]⟩

theorem fb_getD_map_append {α β : Type} (f : α → β) (l : List α) (l' : List β) (a : α) (b : β)
    {i : Nat} (hi : i < l.length) : (l.map f ++ l').getD i b = f (l.getD i a) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi), List.getElem?_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem fb_spinCSk_shape (k : Nat) (b : Bool) :
    FbShape (fb_spinCSk k b) (pm_spinCQ k) (2 * k + 4) (fbc_K k) fbc_R id id where
  nlen v hv := by simp [fb_spinCSk, fbc_nodes]; omega
  elen e he := by simp [fb_spinCSk, OSQ.ne] at he ⊢; omega
  kind v hv := by
    show ((fbc_nodes k ++ _).getD (id v) dfltNode).k = _
    unfold fbc_nodes
    rw [fb_getD_map_append _ _ _ 0 _ (by simpa using hv)]
    simp [List.getD_eq_getElem?_getD, hv, fb_node]
  edge e he := by
    show ((pm_spinCQ k).edges.map (fb_edge id fbc_R) ++ _).getD (id e) dE = _
    exact fb_getD_map_append _ _ _ (0, 0) _ he
  inj _ _ _ _ h := h

/-- **Family (c), canonical skeleta, `m = 8 + 4k ≥ 12`.** -/
theorem fb_spinC_wit (k : Nat) (hk : 1 ≤ k) (b : Bool) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fb_spinCSk k b) fs c) :
    HasHiggsWitness fs c :=
  fb_spinC_shape k hk (fb_spinCSk_shape k b) hfs hff hR

/-! ## `m = 8` -/

/-- Kinds at `m = 8`: `USp(8)`, `SU(4)`, `SU(4)`, `SO(7)`. -/
def fbc8_K (v : Nat) : Kind :=
  if v = 0 then .fac (.C 4) else if v ≤ 2 then .fac (.A 3) else .fac (.B 3)
def fbc8_R (v : Nat) : Rep := if v = 0 then .F else if v ≤ 2 then .L2 else .S
def fbc8_ρ (v : Nat) : Role := if v = 0 then .uspF 4 else if v ≤ 2 then .soV 6 else .so7S

theorem fbc8_facts : FbFacts wSpinC8Q 4 fbc8_K fbc8_R fbc8_ρ (fun v => if v = 0 then 0 else v - 1) where
  wf := wSpinC8_wf
  bnd := by decide
  kind := by decide
  role := by decide
  sd := by decide
  rep := by decide
  single4 v hv h := by exfalso; revert h; revert hv; revert v; decide

/-- **Family (c) at `m = 8`, on every pattern-shaped skeleton.** -/
theorem fb_spinC8_shape {s : Skeleton} {τ σ : Nat → Nat} (S : FbShape s wSpinC8Q 4 fbc8_K fbc8_R τ σ)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c :=
  fb_shape_spin S fbc8_facts hfs hff hR wSpinC8 (by decide) (by decide)

/-- Canonical skeleta at `m = 8`: `USp(8)[SU(4), SU(4), SO(7)_S[SU(2)]]`. -/
def fb_spinC8Sk (b : Bool) : Skeleton :=
  ⟨[fb_node (.fac (.C 4)) 8 0, fb_node (.fac (.A 3)) 4 0, fb_node (.fac (.A 3)) 4 0,
    fb_node (.fac (.B 3)) 5 0, fb_node (.fac (.A 1)) 2 (if b then 0 else 1)],
   wSpinC8Q.edges.map (fb_edge id fbc8_R) ++ [⟨3, 4, if b then .S else .V, .F, true⟩]⟩

theorem fb_spinC8_wit (b : Bool) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fb_spinC8Sk b) fs c) :
    HasHiggsWitness fs c :=
  fb_spinC8_shape (τ := id) (σ := id) (by constructor <;> cases b <;> decide) hfs hff hR

end N2.HU
