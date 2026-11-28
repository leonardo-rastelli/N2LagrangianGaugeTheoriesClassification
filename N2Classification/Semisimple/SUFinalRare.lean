import N2Classification.Semisimple.SUFinal

/-!
# All-`SU` contents: the bounded components with sporadic hypers

Explicit forms, from the balance, of the components of [BT]'s rare and isolated cases
(cf. [BT] §3.5.5, §4.1). With `su_classification` and `adj3_isolated`:

* **`lam3_su8`**: `Λ³` of `SU(8)` is a full hyper, and its component is `SU(8)` alone with one
  fundamental (`15 + 1 = 16`).
* **`lam3_su7`**: `Λ³` of `SU(7)` is a full hyper; its component is `SU(7)` with four
  fundamentals, or `SU(7) — SU(4)` with one fundamental of `SU(4)` ([BT]: "asym³ – 7 – 4").
* **`lamF_big`**: a `Λ² ⊗ □` of `SU(4) × SU(3)` or `SU(4) × SU(4)` (full hypers) lies in a
  component with at most three nodes; one end is saturated, the other is an `SU(4)` with budget
  `4`, which carries at most one more neighbour, an `SU(2)`.
* `Λ³` of `SU(6)` (half-hyper, load `6 = 2·3`, like a bifundamental to an `SU(3)` leaf) and the
  `(6, 2)` of `SU(4) × SU(2)` (an effective bifundamental) occur in components of unbounded
  size (`SU(6)[½Λ³] — SU(9) — SU(12) — ⋯`, affine `D̃`, `Ẽ` with `(6,2)` legs); they are
  covered by cases 3–4 of `su_classification`.
-/

namespace N2
namespace Semisimple

section
variable {k : Nat} {ns : Nat → Nat}

theorem decAdj_cases {ms : List SUDMatter} {σs : List Spor} {x y : Nat}
    (h : 0 < decAdj ms σs x y) :
    0 < quivAD ms x y ∨ ∃ σ ∈ σs, x ∈ σ.nodes ∧ y ∈ σ.nodes := by
  unfold decAdj at h
  by_cases h1 : 0 < quivAD ms x y
  · exact .inl h1
  · exact .inr (sporAdj_pos (by omega))

theorem Spor.load_ge3 {σ : Spor} (hσ : σ.WF k ns) {i : Nat} (hi : i ∈ σ.nodes) :
    3 ≤ σ.load ns i := by
  have hm := mulB_pos
  cases σ with
  | lam3 p hf =>
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    have := hm hf
    simp only [Spor.load, if_true]
    rcases hσ.2.1 with e | e | e <;> rw [e] <;> simp [ell3] <;> omega
  | adjF a b hf =>
    have := hm hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]; split <;> (try split) <;> omega
  | adj3 a b hf =>
    have := hm hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]; split <;> (try split) <;> omega
  | lamF a b hf =>
    have := hm hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]
    split
    · have : 2 * mulB hf * (ns b + 1) ≥ 2 * 1 * (0 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by have := hσ.2.2.2.2; omega)
      omega
    · split <;> omega
  | tri p q r hf =>
    have := hm hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]; rw [if_pos hi]; omega

/-- At a node of rank `N ≥ 5`, the only sporadic hyper is `Λ³`. -/
theorem Spor.big {σ : Spor} (hσ : σ.WF k ns) {i : Nat} (hi : i ∈ σ.nodes) (h4 : 4 ≤ ns i) :
    ∃ hf, σ = .lam3 i hf := by
  cases σ with
  | lam3 p hf =>
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    exact ⟨hf, rfl⟩
  | adjF a b hf =>
    obtain ⟨_, _, _, h1, h2⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  | adj3 a b hf =>
    obtain ⟨_, _, _, h1, h2⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  | lamF a b hf =>
    obtain ⟨_, _, _, h1, h2⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  | tri p q r hf =>
    obtain ⟨_, _, _, _, _, _, h1, h2, h3⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> omega

theorem not_mem_of_small {rest : List Spor} (hσ : ∀ σ ∈ rest, σ.WF k ns) {x : Nat}
    (h : sporL ns rest x ≤ 2) : ∀ σ ∈ rest, x ∉ σ.nodes := by
  intro σ hσm hx
  have h1 := Spor.load_ge3 (hσ σ hσm) hx
  have h2 : σ.load ns x ≤ sporL ns rest x := le_lsum_of_mem (f := fun σ => σ.load ns x) hσm
  omega

theorem sporL_zero_of {rest : List Spor} {x : Nat} (h : ∀ σ ∈ rest, x ∉ σ.nodes) :
    sporL ns rest x = 0 :=
  lsum_zero_of (fun σ hσm => σ.load_of_not_mem ns (h σ hσm))

theorem AD_zero_of_le (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {x : Nat}
    (h : Quiver.fsum k (fun j => quivAD ms x j * quivN ns j) ≤ 1) :
    ∀ j < k, quivAD ms x j = 0 := by
  intro j hj
  have h2 := Quiver.Shifted.single_le_fsum k (fun j' => quivAD ms x j' * quivN ns j') hj
  try simp only at h2
  refine Classical.byContradiction fun hne => ?_
  have : quivAD ms x j * quivN ns j ≥ 1 * 2 :=
    Nat.mul_le_mul (by omega) (by have := hns j hj; unfold quivN; omega)
  omega

theorem rest_wf {σs rest : List Spor} {σ : Spor} (hσ : ∀ σ ∈ σs, σ.WF k ns)
    (hp : σs.Perm (σ :: rest)) : ∀ σ' ∈ rest, σ'.WF k ns :=
  fun σ' h => hσ σ' (hp.mem_iff.mpr (List.mem_cons_of_mem _ h))

/-- If every node of `σs ~ σ :: rest` lies in a set `S` that no element of `rest` meets,
then `rest = []`, i.e. `σs = [σ]`. -/
theorem sigma_single {σs rest : List Spor} {σ : Spor} (hσ : ∀ σ ∈ σs, σ.WF k ns)
    (hp : σs.Perm (σ :: rest)) {S : Nat → Prop} (hall : ∀ x < k, S x)
    (hS : ∀ σ' ∈ rest, ∀ x, S x → x ∉ σ'.nodes) : σs = [σ] := by
  have hr : rest = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun σ' hσ' => ?_
    obtain ⟨x, hx⟩ := σ'.nodes_ne_nil
    exact hS σ' hσ' x (hall x (Spor.nodes_lt (rest_wf hσ hp σ' hσ') hx)) hx
  rw [hr] at hp; exact List.perm_singleton.mp hp

/-- **`Λ³` of `SU(8)`.** Its component is `SU(8)` alone with one fundamental. -/
theorem lam3_su8 (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (hconn : Quiver.Connected k (decAdj ms σs)) {p : Nat} {hf : Bool}
    (hm : Spor.lam3 p hf ∈ σs) (h7 : ns p = 7) :
    k = 1 ∧ σs = [.lam3 p false] ∧ quivFD ms p = 2 ∧ quivAs ms p = 0 ∧ quivSy ms p = 0 := by
  have _ := hwf
  obtain ⟨hp, _, hhalf⟩ := hσ _ hm
  have hff : hf = false := by
    cases hf
    · rfl
    · have := hhalf rfl; omega
  subst hff
  have hpm := List.perm_cons_erase hm
  generalize σs.erase (Spor.lam3 p false) = rest at hpm
  have E := hbal p hp
  rw [sporL_perm hpm] at E
  unfold decL at E
  simp only [Spor.load, if_true, h7] at E
  have h30 : mulB false * ell3 7 = 30 := rfl
  rw [h30, show quivN ns p = 8 by unfold quivN; omega] at E
  have hrw := rest_wf hσ hpm
  have hnm := not_mem_of_small hrw (x := p) (by omega)
  have hr0 := sporL_zero_of (ns := ns) hnm
  have hAD := AD_zero_of_le hns (ms := ms) (x := p) (by omega)
  have hall := closed_all hconn (S := fun x => x = p) hp rfl (by
    intro x y hx hxy hpos
    subst hx
    rcases decAdj_cases hpos with h | ⟨σ', hσ', hx', hy'⟩
    · have := hAD y (decAdj_supp hwf hσ hpos).2; omega
    · rcases List.mem_cons.mp (hpm.mem_iff.mp hσ') with rfl | hσr
      · simpa [Spor.nodes] using hy'
      · exact absurd hx' (hnm σ' hσr))
  refine ⟨?_, sigma_single hσ hpm hall (fun σ' hσ' x hx => by subst hx; exact hnm σ' hσ'), ?_,
    ?_, ?_⟩
  · refine Nat.le_antisymm ?_ (by omega)
    refine Classical.byContradiction fun h2 => ?_
    have := hall 0 (by omega); have := hall 1 (by omega); omega
  · have hfs : Quiver.fsum k (fun j => quivAD ms p j * quivN ns j) = 0 :=
      fsum_zero_of (fun j hj => by rw [hAD j hj]; simp)
    rw [hfs] at E
    have : 2 * (7 + 3) * quivSy ms p ≤ 2 := by omega
    have : 2 * (7 - 1) * quivAs ms p ≤ 2 := by omega
    omega
  · have : 2 * (7 - 1) * quivAs ms p ≤ 2 := by omega
    omega
  · have : 2 * (7 + 3) * quivSy ms p ≤ 2 := by omega
    omega

/-- **`Λ³` of `SU(7)`** ([BT] §4.3.2: "asym³ – 7 – 4"). Its component is `SU(7)` with four
fundamentals, or `SU(7) — SU(4)` with one fundamental of `SU(4)`. -/
theorem lam3_su7 (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (hconn : Quiver.Connected k (decAdj ms σs)) {p : Nat} {hf : Bool}
    (hm : Spor.lam3 p hf ∈ σs) (h6 : ns p = 6) :
    σs = [.lam3 p false] ∧ quivAs ms p = 0 ∧ quivSy ms p = 0 ∧
      ((k = 1 ∧ quivFD ms p = 8) ∨
       (k = 2 ∧ ∃ q < k, q ≠ p ∧ ns q = 3 ∧ quivAD ms p q = 1 ∧ quivFD ms p = 0 ∧
          quivFD ms q = 2 ∧ quivAs ms q = 0 ∧ quivSy ms q = 0)) := by
  obtain ⟨hp, _, hhalf⟩ := hσ _ hm
  have hff : hf = false := by
    cases hf
    · rfl
    · have := hhalf rfl; omega
  subst hff
  have hpm := List.perm_cons_erase hm
  generalize σs.erase (Spor.lam3 p false) = rest at hpm
  have hrw := rest_wf hσ hpm
  have E := hbal p hp
  rw [sporL_perm hpm] at E
  unfold decL at E
  simp only [Spor.load, if_true, h6] at E
  have h20 : mulB false * ell3 6 = 20 := rfl
  rw [h20, show quivN ns p = 7 by unfold quivN; omega] at E
  -- no other sporadic hyper at `p`
  have hnm : ∀ σ' ∈ rest, p ∉ σ'.nodes := by
    intro σ' hσ' hx
    obtain ⟨hf', rfl⟩ := Spor.big (hrw σ' hσ') hx (by omega)
    have h2 : (Spor.lam3 p hf').load ns p ≤ sporL ns rest p :=
      le_lsum_of_mem (f := fun σ => σ.load ns p) hσ'
    simp only [Spor.load, if_true, h6] at h2
    have : mulB hf' * ell3 6 ≥ 1 * 10 := Nat.mul_le_mul (mulB_pos hf') (by decide)
    omega
  have hr0 := sporL_zero_of (ns := ns) hnm
  rw [hr0] at E
  have hA : quivAs ms p = 0 := by
    have : 2 * (6 - 1) * quivAs ms p ≤ 8 := by omega
    omega
  have hS : quivSy ms p = 0 := by
    have : 2 * (6 + 3) * quivSy ms p ≤ 8 := by omega
    omega
  rw [hA, hS] at E
  have hsingle : ∀ S : Nat → Prop, (∀ x < k, S x) → (∀ x, S x → ∀ σ' ∈ rest, x ∉ σ'.nodes) →
      σs = [.lam3 p false] :=
    fun S hall hS => sigma_single hσ hpm hall (fun σ' hσ' x hx => hS x hx σ' hσ')
  by_cases hnb : ∀ j < k, quivAD ms p j = 0
  · -- no neighbour
    have hfs : Quiver.fsum k (fun j => quivAD ms p j * quivN ns j) = 0 :=
      fsum_zero_of (fun j hj => by rw [hnb j hj]; simp)
    have hall := closed_all hconn (S := fun x => x = p) hp rfl (by
      intro x y hx hxy hpos
      subst hx
      rcases decAdj_cases hpos with h | ⟨σ', hσ', hx', hy'⟩
      · have := hnb y (decAdj_supp hwf hσ hpos).2; omega
      · rcases List.mem_cons.mp (hpm.mem_iff.mp hσ') with rfl | hσr
        · simpa [Spor.nodes] using hy'
        · exact absurd hx' (hnm σ' hσr))
    refine ⟨hsingle _ hall (fun x hx => by subst hx; exact hnm), hA, hS, .inl ⟨?_, by omega⟩⟩
    refine Nat.le_antisymm ?_ (by omega)
    refine Classical.byContradiction fun h2 => ?_
    have := hall 0 (by omega); have := hall 1 (by omega); omega
  · -- one neighbour `q`, an `SU(4)`
    have ⟨q, hq, hpq⟩ : ∃ q < k, 0 < quivAD ms p q :=
      Classical.byContradiction fun hn => hnb fun j hj =>
        Classical.byContradiction fun h => hn ⟨j, hj, Nat.pos_of_ne_zero h⟩
    have hfq := Quiver.Shifted.single_le_fsum k (fun j => quivAD ms p j * quivN ns j) hq
    try simp only at hfq
    have hqp : q ≠ p := by
      intro e; subst e
      have hev : quivAD ms q q % 2 = 0 := by
        rw [quivAD_eq]; exact quivA_loop_even _ (baseOf_wf ms hwf) q
      have : quivAD ms q q * quivN ns q ≥ 2 * 7 :=
        Nat.mul_le_mul (by omega) (by unfold quivN; omega)
      omega
    have Eq := hbal q hq
    unfold decL at Eq
    have hfp := Quiver.Shifted.single_le_fsum k (fun j => quivAD ms q j * quivN ns j) hp
    try simp only at hfp
    rw [quivAD_symm ms q p] at hfp
    have h7 : quivAD ms p q * quivN ns p ≥ 1 * 7 :=
      Nat.mul_le_mul (by omega) (by unfold quivN; omega)
    have hNq : quivN ns q = 4 := by
      have : quivAD ms p q * quivN ns q ≤ 4 := by omega
      have : quivN ns q ≥ 4 := by omega
      have : quivAD ms p q * quivN ns q ≥ 1 * quivN ns q := Nat.mul_le_mul_right _ (by omega)
      omega
    have h3q : ns q = 3 := by unfold quivN at hNq; omega
    have h1 : quivAD ms p q = 1 := by
      rw [hNq] at hfq
      have : quivAD ms p q * 4 ≤ 4 := by omega
      omega
    rw [h1, hNq] at hfq
    have hFp : quivFD ms p = 0 := by omega
    have hfs4 : Quiver.fsum k (fun j => quivAD ms p j * quivN ns j) = 4 := by omega
    -- the other neighbours of `p`: none
    have hpo : ∀ j < k, j ≠ q → quivAD ms p j = 0 := by
      intro j hj hjq
      have h2 := Quiver.SOUSp.fsum_two k (fun j => quivAD ms p j * quivN ns j) hq hj (Ne.symm hjq)
      try simp only at h2
      rw [h1, hNq, hfs4] at h2
      refine Classical.byContradiction fun hne => ?_
      have : quivAD ms p j * quivN ns j ≥ 1 * 2 :=
        Nat.mul_le_mul (by omega) (by have := hns j hj; unfold quivN; omega)
      omega
    -- at `q`: budget `16 = 2·7 + 2`
    rw [h3q, show quivN ns q = 4 from hNq] at Eq
    have hqo : ∀ j < k, j ≠ p → quivAD ms q j = 0 := by
      intro j hj hjp
      have h2 := Quiver.SOUSp.fsum_two k (fun j => quivAD ms q j * quivN ns j) hp hj (Ne.symm hjp)
      try simp only at h2
      rw [quivAD_symm ms q p, h1, show quivN ns p = 7 by unfold quivN; omega] at h2
      refine Classical.byContradiction fun hne => ?_
      by_cases hjq : j = q
      · subst hjq
        have hev : quivAD ms j j % 2 = 0 := by
          rw [quivAD_eq]; exact quivA_loop_even _ (baseOf_wf ms hwf) j
        have : quivAD ms j j * quivN ns j ≥ 2 * 4 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have : quivAD ms q j * quivN ns j ≥ 1 * 2 :=
          Nat.mul_le_mul (by omega) (by have := hns j hj; unfold quivN; omega)
        omega
    have hfsq : Quiver.fsum k (fun j => quivAD ms q j * quivN ns j) = 7 := by
      rw [fsum_eq_ssum, ssum_single hp (fun j hj hjp => by rw [hqo j hj hjp]; simp)]
      rw [quivAD_symm ms q p, h1]; unfold quivN; omega
    rw [hfsq] at Eq
    have hnq : ∀ σ' ∈ σs, q ∉ σ'.nodes := not_mem_of_small hσ (x := q) (by omega)
    rw [sporL_zero_of (ns := ns) hnq] at Eq
    have hAq : quivAs ms q = 0 := by
      have : 2 * (3 - 1) * quivAs ms q ≤ 2 := by omega
      omega
    have hSq : quivSy ms q = 0 := by
      have : 2 * (3 + 3) * quivSy ms q ≤ 2 := by omega
      omega
    have hall := closed_all hconn (S := fun x => x = p ∨ x = q) hp (.inl rfl) (by
      intro x y hx hxy hpos
      have hyk := (decAdj_supp hwf hσ hpos).2
      rcases hx with rfl | rfl
      · rcases decAdj_cases hpos with h | ⟨σ', hσ', hx', hy'⟩
        · exact .inr (Classical.byContradiction fun hyq => by have := hpo y hyk hyq; omega)
        · rcases List.mem_cons.mp (hpm.mem_iff.mp hσ') with rfl | hσr
          · exact .inl (by simpa [Spor.nodes] using hy')
          · exact absurd hx' (hnm σ' hσr)
      · rcases decAdj_cases hpos with h | ⟨σ', hσ', hx', _⟩
        · exact .inl (Classical.byContradiction fun hyp => by have := hqo y hyk hyp; omega)
        · exact absurd hx' (hnq σ' hσ'))
    refine ⟨hsingle _ hall (fun x hx σ' hσ' => by
        rcases hx with rfl | rfl
        · exact hnm σ' hσ'
        · exact hnq σ' (hpm.mem_iff.mpr (List.mem_cons_of_mem _ hσ'))), hA, hS,
      .inr ⟨?_, q, hq, hqp, h3q, h1, hFp, by omega, hAq, hSq⟩⟩
    refine Nat.le_antisymm ?_ (by omega)
    refine Classical.byContradiction fun h2 => ?_
    have := hall 0 (by omega); have := hall 1 (by omega); have := hall 2 (by omega); omega

/-- At an `SU(4)` node `c` with budget `≤ 4`, a sporadic neighbour is an `SU(2)` (via a
`(6, 2)` half-hyper). -/
theorem lamF_nbr {σ : Spor} (hσ : σ.WF k ns) {c d : Nat} (hc : c ∈ σ.nodes) (hd : d ∈ σ.nodes)
    (hcd : c ≠ d) (h3 : ns c = 3) (hl : σ.load ns c ≤ 4) : ns d = 1 := by
  have hm := mulB_pos
  cases σ with
  | lam3 p hf =>
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc hd; omega
  | adjF a b hf =>
    obtain ⟨_, _, _, h1, h2⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  | adj3 a b hf =>
    obtain ⟨_, _, _, h1, h2⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  | tri p q r hf =>
    obtain ⟨_, _, _, _, _, _, h1, h2, h3'⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> omega
  | lamF a b hf =>
    obtain ⟨_, _, hab, h3a, hbw⟩ := hσ
    have := hm hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl
    · have hdb : d = b := by omega
      subst hdb
      simp only [Spor.load, if_true] at hl
      have : 2 * mulB hf * (ns d + 1) ≥ 2 * 1 * (ns d + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      omega
    · simp only [Spor.load, if_neg (Ne.symm hab), if_true] at hl
      rcases hbw with h | ⟨_, rfl⟩
      · omega
      · have : mulB false = 2 := rfl
        omega

/-- `4·[c,d ∈ σ] + 4·[c,d' ∈ σ] ≤ load at c` for an `SU(4)` node `c`. -/
theorem lamF_two {σ : Spor} (hσ : σ.WF k ns) {c d d' : Nat} (hcd : c ≠ d) (hcd' : c ≠ d')
    (hdd : d ≠ d') (h3 : ns c = 3) :
    4 * (if c ∈ σ.nodes ∧ d ∈ σ.nodes then 1 else 0) +
      4 * (if c ∈ σ.nodes ∧ d' ∈ σ.nodes then 1 else 0) ≤ σ.load ns c := by
  by_cases hc : c ∈ σ.nodes
  · have hl := Spor.load_ge3 hσ hc
    have hge : 4 ≤ σ.load ns c := by
      cases σ with
      | lamF a b hf =>
        obtain ⟨_, _, hab, h3a, hbw⟩ := hσ
        have := mulB_pos hf
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
        simp only [Spor.load]
        split
        · have : 2 * mulB hf * (ns b + 1) ≥ 2 * 1 * (0 + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega)
          omega
        · split <;> omega
      | lam3 p hf =>
        obtain ⟨_, h, _⟩ := hσ
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; omega
      | adjF a b hf =>
        obtain ⟨_, _, _, h1, h2⟩ := hσ
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega
      | adj3 a b hf =>
        obtain ⟨_, _, _, h1, h2⟩ := hσ
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega
      | tri p q r hf =>
        obtain ⟨_, _, _, _, _, _, h1, h2, h3'⟩ := hσ
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> omega
    have : ¬ (d ∈ σ.nodes ∧ d' ∈ σ.nodes) := by
      intro ⟨h1, h2⟩
      cases σ with
      | tri p q r hf =>
        obtain ⟨_, _, _, _, _, _, e1, e2, e3⟩ := hσ
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> omega
      | lam3 =>
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc h1 h2; omega
      | adjF =>
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc h1 h2; omega
      | adj3 =>
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc h1 h2; omega
      | lamF =>
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hc h1 h2; omega
    by_cases h1 : d ∈ σ.nodes <;> by_cases h2 : d' ∈ σ.nodes <;> simp_all <;> omega
  · simp [hc]

/-- **`Λ² ⊗ □` of `SU(4) × SU(3)` or `SU(4) × SU(4)`.** It is a full hyper, and its component
has at most three nodes: the two ends and possibly one `SU(2)`. -/
theorem lamF_big (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (hconn : Quiver.Connected k (decAdj ms σs)) {a b : Nat} {hf : Bool}
    (hm : Spor.lamF a b hf ∈ σs) (h2 : 2 ≤ ns b) :
    hf = false ∧ k ≤ 3 ∧ ∀ i < k, i ≠ a → i ≠ b → ns i = 1 := by
  obtain ⟨ha, hb, hab, h3a, hbw⟩ := hσ _ hm
  obtain ⟨h23, rfl⟩ : (ns b = 2 ∨ ns b = 3) ∧ hf = false := by
    rcases hbw with h | h
    · omega
    · exact h
  have hpm := List.perm_cons_erase hm
  generalize σs.erase (Spor.lamF a b false) = rest at hpm
  have hrw := rest_wf hσ hpm
  have Ea := hbal a ha; have Eb := hbal b hb
  rw [sporL_perm hpm] at Ea Eb
  simp only [Spor.load, if_true, if_neg (Ne.symm hab)] at Ea Eb
  have hm2 : mulB false = 2 := rfl
  rw [hm2] at Ea Eb
  rw [show quivN ns a = 4 by unfold quivN; omega] at Ea
  -- the saturated end `s` and the end `c` with budget `4`
  obtain ⟨s, c, hsc, hs, hc, h3c, hDs, hrs, hbud⟩ : ∃ s c, ((s = a ∧ c = b) ∨ (s = b ∧ c = a)) ∧
      s < k ∧ c < k ∧ ns c = 3 ∧ decL k ns ms s = 0 ∧ sporL ns rest s = 0 ∧
      decL k ns ms c + sporL ns rest c = 4 := by
    rcases h23 with e | e
    · rw [show quivN ns b = 3 by unfold quivN; omega] at Eb; rw [e] at Ea
      exact ⟨b, a, .inr ⟨rfl, rfl⟩, hb, ha, h3a, by omega, by omega, by omega⟩
    · rw [show quivN ns b = 4 by unfold quivN; omega] at Eb; rw [e] at Ea
      exact ⟨a, b, .inl ⟨rfl, rfl⟩, ha, hb, e, by omega, by omega, by omega⟩
  have hcs : c ≠ s := by rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hσab : ∀ x, x ∈ (Spor.lamF a b false).nodes ↔ x = s ∨ x = c := by
    intro x; simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false]
    rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  -- neighbours of `c` outside `{s, c}`
  have hD : ∀ d, d ≠ s → d ≠ c → 0 < decAdj ms σs c d →
      0 < quivAD ms c d ∨ ∃ σ' ∈ rest, c ∈ σ'.nodes ∧ d ∈ σ'.nodes := by
    intro d hds hdc hpos
    rcases decAdj_cases hpos with h | ⟨σ', hσ', hc', hd'⟩
    · exact .inl h
    · rcases List.mem_cons.mp (hpm.mem_iff.mp hσ') with rfl | hσr
      · exact absurd ((hσab d).mp hd') (by omega)
      · exact .inr ⟨σ', hσr, hc', hd'⟩
  have hD1 : ∀ d, d ≠ s → d ≠ c → 0 < decAdj ms σs c d → ns d = 1 := by
    intro d hds hdc hpos
    have hdk := (decAdj_supp hwf hσ hpos).2
    rcases hD d hds hdc hpos with h | ⟨σ', hσr, hc', hd'⟩
    · unfold decL at hbud
      have h1 := Quiver.Shifted.single_le_fsum k (fun j => quivAD ms c j * quivN ns j) hdk
      try simp only at h1
      have : quivAD ms c d * quivN ns d ≥ 1 * quivN ns d := Nat.mul_le_mul_right _ (by omega)
      have : quivN ns d ≤ 2 := by omega
      unfold quivN at this; have := hns d hdk; omega
    · have hl : σ'.load ns c ≤ sporL ns rest c := le_lsum_of_mem (f := fun σ => σ.load ns c) hσr
      exact lamF_nbr (hrw σ' hσr) hc' hd' (Ne.symm hdc) h3c (by omega)
  have huniq : ∀ d d', d ≠ s → d ≠ c → d' ≠ s → d' ≠ c → 0 < decAdj ms σs c d →
      0 < decAdj ms σs c d' → d = d' := by
    intro d d' hds hdc hds' hdc' hp1 hp2
    refine Classical.byContradiction fun hdd => ?_
    have hdk := (decAdj_supp hwf hσ hp1).2
    have hdk' := (decAdj_supp hwf hσ hp2).2
    have hsplit : ∀ x, x ≠ s → x ≠ c → sporAdj σs c x = sporAdj rest c x := by
      intro x hxs hxc
      unfold sporAdj; rw [lsum_perm_cons hpm]
      rw [if_neg (fun h => by have := (hσab x).mp h.2; omega)]; simp
    have hs4 : 4 * sporAdj rest c d + 4 * sporAdj rest c d' ≤ sporL ns rest c := by
      unfold sporAdj sporL
      rw [← lsum_map_mul, ← lsum_map_mul, ← lsum_map_add]
      exact lsum_map_le_suf (fun σ' hσ' => lamF_two (hrw σ' hσ') (Ne.symm hdc) (Ne.symm hdc') hdd h3c)
    have hf2 := Quiver.SOUSp.fsum_two k (fun j => quivAD ms c j * quivN ns j) hdk hdk' hdd
    try simp only at hf2
    have hN1 : quivAD ms c d * quivN ns d ≥ 2 * quivAD ms c d := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by have := hns d hdk; unfold quivN; omega)
    have hN2 : quivAD ms c d' * quivN ns d' ≥ 2 * quivAD ms c d' := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by have := hns d' hdk'; unfold quivN; omega)
    unfold decAdj at hp1 hp2
    rw [hsplit d hds hdc] at hp1; rw [hsplit d' hds' hdc'] at hp2
    unfold decL at hbud
    omega
  -- the closed set `{s, c} ∪ N(c)`
  have hall := closed_all hconn (S := fun x => x = s ∨ x = c ∨ (x ≠ s ∧ x ≠ c ∧
      0 < decAdj ms σs c x)) hs (.inl rfl) (by
    intro x y hx hxy hpos
    rcases hx with rfl | rfl | ⟨hxs, hxc, hcx⟩
    · rcases (hσab y).mp (nbr_sub hwf hσ hpm hDs hrs hpos) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · by_cases hys : y = s
      · exact .inl hys
      · exact .inr (.inr ⟨hys, Ne.symm hxy, hpos⟩)
    · have hx1 := hD1 x hxs hxc hcx
      have hxk := (decAdj_supp hwf hσ hpos).1
      have hyk := (decAdj_supp hwf hσ hpos).2
      have := pendant hns hσ hbal hxk hc hyk hx1 (by omega) hxc hxy
        (by rw [decAdj_symm]; exact hcx) hpos
      exact .inr (.inl this))
  refine ⟨rfl, ?_, ?_⟩
  · by_cases hex : ∃ d0 < k, d0 ≠ s ∧ d0 ≠ c ∧ 0 < decAdj ms σs c d0
    · obtain ⟨d0, _, h0s, h0c, h0⟩ := hex
      have h3 : ∀ x < k, x = s ∨ x = c ∨ x = d0 := by
        intro x hx
        rcases hall x hx with h | h | ⟨h1, h2, h3⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (huniq x d0 h1 h2 h0s h0c h3 h0))
      refine Classical.byContradiction fun h4 => ?_
      have := h3 0 (by omega); have := h3 1 (by omega); have := h3 2 (by omega)
      have := h3 3 (by omega)
      omega
    · have h2' : ∀ x < k, x = s ∨ x = c := by
        intro x hx
        rcases hall x hx with h | h | ⟨h1, h2, h3⟩
        · exact .inl h
        · exact .inr h
        · exact absurd ⟨x, hx, h1, h2, h3⟩ hex
      refine Classical.byContradiction fun h4 => ?_
      have := h2' 0 (by omega); have := h2' 1 (by omega); have := h2' 2 (by omega)
      omega
  · intro i hi hia hib
    have his : i ≠ s := by rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hic : i ≠ c := by rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    rcases hall i hi with h | h | ⟨h1, h2, h3⟩
    · exact absurd h his
    · exact absurd h hic
    · exact hD1 i h1 h2 h3

end

/-! ## Non-vacuity -/

/-- Affine `D̃₄` with centre `SU(4)`, three `SU(2)` legs and one `(6, 2)` half-hyper leg whose
`SU(2)` carries one fundamental (case 4 of `su_classification`). -/
example : Conformal (suG 5 fun i => if i = 0 then 3 else 1)
      [⟨[[1, 0, 0], [1], [0], [0], [0]], false⟩, ⟨[[1, 0, 0], [0], [1], [0], [0]], false⟩,
       ⟨[[1, 0, 0], [0], [0], [1], [0]], false⟩, ⟨[[0, 1, 0], [0], [0], [0], [1]], true⟩,
       ⟨[[0, 0, 0], [0], [0], [0], [1]], false⟩] ∧
    Valid (suG 5 fun i => if i = 0 then 3 else 1) ⟨[[0, 1, 0], [0], [0], [0], [1]], true⟩ := by
  unfold Conformal Valid Pseudoreal; decide

/-- `SU(7)` with `Λ³`, coupled to `SU(4)` with one fundamental (`lam3_su7`). -/
example : Conformal (suG 2 fun i => if i = 0 then 6 else 3)
      [⟨[[0, 0, 1, 0, 0, 0], [0, 0, 0]], false⟩, ⟨[[1, 0, 0, 0, 0, 0], [1, 0, 0]], false⟩,
       ⟨[[0, 0, 0, 0, 0, 0], [1, 0, 0]], false⟩] := by
  unfold Conformal; decide

/-- `SU(4) × SU(4) × SU(2)` with `(6, 4)` and a bifundamental `(4, 2)` (`lamF_big`). -/
example : Conformal (suG 3 fun i => if i = 2 then 1 else 3)
      [⟨[[0, 1, 0], [1, 0, 0], [0]], false⟩, ⟨[[0, 0, 0], [1, 0, 0], [1]], false⟩] := by
  unfold Conformal; decide

end Semisimple
end N2
