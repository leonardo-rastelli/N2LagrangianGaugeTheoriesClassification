import N2Classification.Semisimple.SUFinalTri

/-!
# All-`SU` contents: the effective quiver, and the complete classification

**The effective quiver.** In a component without trifundamentals and `adj ⊗ □` hypers the
sporadic hypers are `Λ³` of `SU(6/7/8)` (node-local) and the `Λ² ⊗ □` of `SU(4)_a × SU(N_b)`
(`N_b = 2, 3, 4`). Replace each `Λ² ⊗ □` by a bifundamental `a — b` (`effA`). Then the
effective quiver is balanced, `(A_eff N)ᵢ ≤ 2 Nᵢ` (`eff_node`):
* at `a`: the `Λ² ⊗ □` loads `2 (1|2) N_b ≥ 2 N_b`;
* at `b` with `N_b = 3, 4` (full hyper): it loads `12 ≥ 2 · 4`;
* at `b` with `N_b = 2` (`SU(2)`, the `(6, 2)` half-hyper, load `6`): `b` is pendant, so its
  remaining budget `2` is two fundamental half-hypers and nothing else; the effective
  bifundamental replaces exactly `6 + 2 = 8` ([BT] §4.3.2: an `SU(2)` node may be replaced by
  the `Λ²` of `SU(4)`).
`Λ³`, `Λ²`, `S²`, fundamentals are non-negative slack. Hence (`su_effective_classification`)
the effective quiver is finite ADE (any labels, the deficits being filled by the decorations
and sporadic hypers according to the balance), or affine ADE with `N = tδ`, and then there
are no `Λ²`, `S²`, `Λ³` at all, no `(6,3)`, `(6,4)`, every sporadic hyper is a `(6, 2)`
half-hyper at an `SU(2)` leaf, and the only fundamentals are the two half-hypers at those
leaves.

**`su_classification`** (the main theorem): every connected conformal all-`SU` content is
1. all-`SU(2)` (trivalent graphs: trifundamentals, bifundamentals, `adj ⊗ □` of `SU(2)²`,
   adjoints, fundamentals with four flavours at every node), or
2. the isolated `SU(3) × SU(2)` half-hyper in `(8, 2)`, or
3. an effective finite ADE quiver with the balance, or
4. an effective affine ADE quiver as above.
-/

namespace N2
namespace Semisimple

/-- The effective bifundamental of a `Λ² ⊗ □`. -/
def Spor.effE : Spor → Nat → Nat → Nat
  | .lamF a b _, i, j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0
  | _, _, _ => 0

/-- `∑ⱼ effE i j · Nⱼ` in closed form. -/
def Spor.effR (ns : Nat → Nat) : Spor → Nat → Nat
  | .lamF a b _, i => if i = a then ns b + 1 else if i = b then ns a + 1 else 0
  | _, _ => 0

/-- The doublet end of a `Λ² ⊗ □`. -/
def Spor.bEnd : Spor → Nat → Nat
  | .lamF _ b _, i => if i = b then 1 else 0
  | _, _ => 0

/-- The effective quiver: bifundamentals and adjoints, plus one edge per `Λ² ⊗ □`. -/
def effA (ms : List SUDMatter) (σs : List Spor) (i j : Nat) : Nat :=
  quivAD ms i j + lsum (σs.map fun σ => σ.effE i j)

/-- Number of `Λ² ⊗ □` hypers whose doublet end is `i`. -/
def sporB (σs : List Spor) (i : Nat) : Nat := lsum (σs.map fun σ => σ.bEnd i)

/-- No trifundamentals, no `adj ⊗ □`: the sporadic hypers are `Λ³` and `Λ² ⊗ □`. -/
def NoTri (σs : List Spor) : Prop :=
  ∀ σ ∈ σs, (∃ p hf, σ = .lam3 p hf) ∨ (∃ a b hf, σ = .lamF a b hf)

section
variable {k : Nat} {ns : Nat → Nat}

theorem lsum_zero_of {α : Type} {f : α → Nat} {l : List α} (h : ∀ x ∈ l, f x = 0) :
    lsum (l.map f) = 0 := by
  rw [lsum_map_congr h]; exact lsum_map_zero l

theorem lsum_eq_of_le {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) = lsum (l.map g) →
      ∀ x ∈ l, f x = g x
  | [], _, _, _, hx => by simp at hx
  | y :: l, hle, heq, x, hx => by
    simp only [List.map_cons, lsum] at heq
    have h1 := hle y List.mem_cons_self
    have h2 := lsum_map_le_suf (f := f) (g := g) (l := l)
      (fun z hz => hle z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact lsum_eq_of_le (fun z hz => hle z (List.mem_cons_of_mem _ hz)) (by omega) x hx

theorem lsum_perm_cons {α : Type} {f : α → Nat} {l rest : List α} {a : α}
    (hp : l.Perm (a :: rest)) : lsum (l.map f) = f a + lsum (rest.map f) := by
  rw [lsum_perm (hp.map f)]; rfl

theorem Spor.effE_symm (σ : Spor) (i j : Nat) : σ.effE i j = σ.effE j i := by
  cases σ <;> simp only [Spor.effE]
  split <;> split <;> omega

theorem Spor.effE_diag {σ : Spor} (hσ : σ.WF k ns) (i : Nat) : σ.effE i i = 0 := by
  cases σ <;> simp only [Spor.effE]
  obtain ⟨_, _, hab, _⟩ := hσ
  rw [if_neg (by omega)]

theorem Spor.effE_supp {σ : Spor} (hσ : σ.WF k ns) {i j : Nat} (h : 0 < σ.effE i j) :
    i < k ∧ j < k := by
  cases σ <;> simp only [Spor.effE] at h <;> try omega
  obtain ⟨ha, hb, _⟩ := hσ
  split at h <;> omega

theorem Spor.effE_fsum {σ : Spor} (hσ : σ.WF k ns) (i : Nat) :
    Quiver.fsum k (fun j => σ.effE i j * quivN ns j) = σ.effR ns i := by
  cases σ with
  | lamF a b hf =>
    obtain ⟨ha, hb, hab, _⟩ := hσ
    simp only [Spor.effE, Spor.effR]
    by_cases e1 : i = a
    · subst e1
      rw [fsum_eq_ssum, ssum_single hb (fun j _ hj => by rw [if_neg (by omega)]; simp)]
      simp [quivN]
    · by_cases e2 : i = b
      · subst e2
        rw [fsum_eq_ssum, ssum_single ha (fun j _ hj => by rw [if_neg (by omega)]; simp)]
        simp [quivN, e1]
      · rw [if_neg e1, if_neg e2]
        exact fsum_zero_of (fun j _ => by rw [if_neg (by omega)]; simp)
  | lam3 => simp only [Spor.effE, Spor.effR, Nat.zero_mul]; exact fsum_zero_of (fun _ _ => rfl)
  | adjF => simp only [Spor.effE, Spor.effR, Nat.zero_mul]; exact fsum_zero_of (fun _ _ => rfl)
  | adj3 => simp only [Spor.effE, Spor.effR, Nat.zero_mul]; exact fsum_zero_of (fun _ _ => rfl)
  | tri => simp only [Spor.effE, Spor.effR, Nat.zero_mul]; exact fsum_zero_of (fun _ _ => rfl)

theorem effA_fsum {ms : List SUDMatter} {σs : List Spor} (hσ : ∀ σ ∈ σs, σ.WF k ns) (i : Nat) :
    Quiver.fsum k (fun j => effA ms σs i j * quivN ns j) =
      Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) + lsum (σs.map fun σ => σ.effR ns i) := by
  unfold effA
  simp only [Nat.add_mul]
  rw [Quiver.fsum_add]
  congr 1
  simp only [Quiver.lsum_map_mul_right]
  rw [Quiver.fsum_lsum]
  exact lsum_map_congr (fun σ hσm => Spor.effE_fsum (hσ σ hσm) i)

theorem effA_symm (ms : List SUDMatter) (σs : List Spor) (i j : Nat) :
    effA ms σs i j = effA ms σs j i := by
  unfold effA; rw [quivAD_symm]; congr 1
  exact lsum_map_congr (fun σ _ => σ.effE_symm i j)

theorem Spor.effR_pos {σ : Spor} {i : Nat} (h : 0 < σ.effR ns i) : i ∈ σ.nodes := by
  cases σ <;> simp only [Spor.effR] at h <;> try omega
  simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false]
  split at h
  · exact .inl ‹_›
  · split at h
    · exact .inr ‹_›
    · omega

theorem Spor.bEnd_pos {σ : Spor} {i : Nat} (h : 0 < σ.bEnd i) : ∃ a hf, σ = .lamF a i hf := by
  cases σ <;> simp only [Spor.bEnd] at h <;> try omega
  split at h
  · subst_vars; exact ⟨_, _, rfl⟩
  · omega

/-- **The effective quiver is balanced** at every node, and the equality case. -/
theorem eff_node (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (hno : NoTri σs) {i : Nat} (hi : i < k) :
    Quiver.fsum k (fun j => effA ms σs i j * quivN ns j) ≤ 2 * quivN ns i ∧
    (Quiver.fsum k (fun j => effA ms σs i j * quivN ns j) = 2 * quivN ns i →
      quivFD ms i = 2 * sporB σs i ∧ quivAs ms i = 0 ∧ quivSy ms i = 0 ∧
      ∀ σ ∈ σs, i ∈ σ.nodes → ∃ a b, σ = .lamF a b true ∧ ns b = 1) := by
  rw [effA_fsum hσ i]
  have E := hbal i hi
  unfold decL at E
  have hmB := mulB_pos
  by_cases hα : ns i = 1 ∧ ∃ a hf, Spor.lamF a i hf ∈ σs
  · -- `i` is the `SU(2)` end of a `(6, 2)` half-hyper
    obtain ⟨h1, a, hf0, hm0⟩ := hα
    obtain ⟨ha, _, hai, h3a, _⟩ := hσ _ hm0
    have hp := List.perm_cons_erase hm0
    generalize σs.erase (Spor.lamF a i hf0) = rest at hp
    rw [sporL_perm hp] at E
    simp only [Spor.load, if_neg (Ne.symm hai), if_true] at E
    rw [h1] at E
    have hNi : quivN ns i = 2 := by unfold quivN; omega
    have hNa : quivN ns a = 4 := by unfold quivN; omega
    rw [hNi] at E ⊢
    have hm1 := hmB hf0
    -- no other sporadic hyper at `i`
    have hrest : ∀ σ ∈ rest, i ∉ σ.nodes := by
      intro σ hσr hin
      have hσw := hσ σ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hσr))
      have hle : σ.load ns i ≤ sporL ns rest i := le_lsum_of_mem (f := fun σ => σ.load ns i) hσr
      rcases hno σ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hσr)) with ⟨p, hf, rfl⟩ | ⟨a', b', hf, rfl⟩
      · simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hin; subst hin
        obtain ⟨_, h5, _⟩ := hσw; omega
      · simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hin
        obtain ⟨_, _, hab', h3, _⟩ := hσw
        rcases hin with rfl | rfl
        · omega
        · simp only [Spor.load, if_neg (Ne.symm hab'), if_true] at hle
          have := hmB hf; omega
    have hr0 : sporL ns rest i = 0 :=
      lsum_zero_of (fun σ hσr => σ.load_of_not_mem ns (hrest σ hσr))
    have hR0 : lsum (rest.map fun σ => σ.effR ns i) = 0 :=
      lsum_zero_of (fun σ hσr => Classical.byContradiction fun hne =>
        hrest σ hσr (Spor.effR_pos (Nat.pos_of_ne_zero hne)))
    have hB0 : lsum (rest.map fun σ => σ.bEnd i) = 0 :=
      lsum_zero_of (fun σ hσr => Classical.byContradiction fun hne => by
        obtain ⟨a', hf', rfl⟩ := Spor.bEnd_pos (Nat.pos_of_ne_zero hne)
        exact hrest _ hσr (by simp [Spor.nodes]))
    -- `i` is pendant: its only neighbour is `a`
    have hda : 0 < decAdj ms σs i a := by
      have : (if i ∈ (Spor.lamF a i hf0).nodes ∧ a ∈ (Spor.lamF a i hf0).nodes then 1 else 0)
          ≤ sporAdj σs i a :=
        le_lsum_of_mem (f := fun σ => if i ∈ σ.nodes ∧ a ∈ σ.nodes then 1 else 0) hm0
      rw [if_pos (by simp [Spor.nodes])] at this
      unfold decAdj; omega
    have hAD : ∀ j < k, quivAD ms i j = 0 := by
      intro j hj
      by_cases eji : j = i
      · subst eji
        have hev : quivAD ms j j % 2 = 0 := by
          rw [quivAD_eq]; exact quivA_loop_even _ (baseOf_wf ms hwf) j
        have h2 := Quiver.Shifted.single_le_fsum k (fun j' => quivAD ms j j' * quivN ns j') hj
        try simp only at h2
        rw [hNi] at h2
        omega
      · by_cases eja : j = a
        · subst eja
          have h2 := Quiver.Shifted.single_le_fsum k (fun j' => quivAD ms i j' * quivN ns j') hj
          try simp only at h2
          rw [hNa] at h2
          omega
        · refine Classical.byContradiction fun hne => eja ?_
          exact pendant hns hσ hbal hi ha hj h1 (by omega) (Ne.symm hai) (Ne.symm eji) hda
            (by unfold decAdj; omega)
    have hfs : Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) = 0 :=
      fsum_zero_of (fun j hj => by rw [hAD j hj]; simp)
    rw [hfs] at E ⊢
    have hhf : hf0 = true := by
      cases hf0
      · have : mulB false = 2 := rfl
        rw [this] at E; omega
      · rfl
    subst hhf
    have hmt : mulB true = 1 := rfl
    rw [hmt, hr0] at E
    rw [lsum_perm_cons hp, hR0]
    simp only [Spor.effR, if_neg (Ne.symm hai), if_true]
    rw [h3a]
    refine ⟨by omega, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · unfold sporB; rw [lsum_perm_cons hp, hB0]; simp only [Spor.bEnd, if_true]; omega
    · refine Classical.byContradiction fun hne => ?_
      have := quivAs_pos ms hwf (Nat.pos_of_ne_zero hne); omega
    · omega
    · intro σ hσm hin
      rcases List.mem_cons.mp (hp.mem_iff.mp hσm) with rfl | hσr
      · exact ⟨a, i, rfl, h1⟩
      · exact absurd hin (hrest σ hσr)
  · -- every other node: the effective edges are paid for by the sporadic loads
    have hpt : ∀ σ ∈ σs, 2 * σ.effR ns i ≤ σ.load ns i ∧
        (2 * σ.effR ns i = σ.load ns i → (i ∈ σ.nodes → ∃ a b, σ = .lamF a b true ∧ ns b = 1) ∧
          σ.bEnd i = 0) := by
      intro σ hσm
      have hσw := hσ σ hσm
      rcases hno σ hσm with ⟨p, hf, rfl⟩ | ⟨a, b, hf, rfl⟩
      · simp only [Spor.effR, Spor.bEnd, Nat.mul_zero, Nat.zero_le, true_and, and_true]
        intro h0 hin
        have := Spor.load_pos hσw hin; omega
      · obtain ⟨ha, hb, hab, h3a, hbw⟩ := hσw
        have hm := hmB hf
        by_cases e1 : i = a
        · subst e1
          simp only [Spor.effR, Spor.load, Spor.bEnd, if_true, if_neg hab]
          refine ⟨?_, fun heq => ⟨fun _ => ?_, trivial⟩⟩
          · have : 2 * (ns b + 1) ≤ 2 * mulB hf * (ns b + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · have hm1 : mulB hf = 1 := by
              have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (ns b))
                (show 2 * 1 * (ns b + 1) = 2 * mulB hf * (ns b + 1) by omega)
              omega
            have hft : hf = true := by
              cases hf
              · have : mulB false = 2 := rfl
                omega
              · rfl
            subst hft
            exact ⟨i, b, rfl, hbw.elim id (fun h => absurd h.2 (by simp))⟩
        · by_cases e2 : i = b
          · subst e2
            have hn1 : ns i ≠ 1 := fun h => hα ⟨h, a, hf, hσm⟩
            have hff : hf = false ∧ (ns i = 2 ∨ ns i = 3) := by
              rcases hbw with h | ⟨h, h'⟩
              · exact absurd h hn1
              · exact ⟨h', h⟩
            obtain ⟨rfl, _⟩ := hff
            simp only [Spor.effR, Spor.load, Spor.bEnd, if_neg e1, if_true]
            have : mulB false = 2 := rfl
            rw [this, h3a]
            omega
          · simp only [Spor.effR, Spor.bEnd, if_neg e1, if_neg e2, Nat.mul_zero, Nat.zero_le,
              true_and]
            refine fun _ => ⟨fun hin => ?_, trivial⟩
            simp [Spor.nodes] at hin; omega
    have hsum : 2 * lsum (σs.map fun σ => σ.effR ns i) ≤ sporL ns σs i := by
      rw [← lsum_map_mul]; exact lsum_map_le_suf (fun σ hσm => (hpt σ hσm).1)
    refine ⟨by unfold quivN at E ⊢; omega, fun heq => ?_⟩
    have hsl : quivFD ms i + 2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i +
        (sporL ns σs i - 2 * lsum (σs.map fun σ => σ.effR ns i)) = 0 := by
      unfold quivN at E heq; omega
    have hF : quivFD ms i = 0 := by omega
    have hS : quivSy ms i = 0 := by
      refine Classical.byContradiction fun hne => ?_
      have : 2 * (ns i + 3) * quivSy ms i ≥ 1 := Nat.mul_pos (by omega) (by omega)
      omega
    have hA : quivAs ms i = 0 := by
      refine Classical.byContradiction fun hne => ?_
      have h3 := quivAs_pos ms hwf (Nat.pos_of_ne_zero hne)
      have : 2 * (ns i - 1) * quivAs ms i ≥ 1 := Nat.mul_pos (by omega) (by omega)
      omega
    have heqs : ∀ σ ∈ σs, 2 * σ.effR ns i = σ.load ns i := by
      refine lsum_eq_of_le (f := fun σ => 2 * σ.effR ns i) (g := fun σ => σ.load ns i)
        (fun σ hσm => (hpt σ hσm).1) ?_
      rw [lsum_map_mul]; unfold sporL at hsum hsl; omega
    refine ⟨?_, hA, hS, fun σ hσm hin => ((hpt σ hσm).2 (heqs σ hσm)).1 hin⟩
    rw [hF]; unfold sporB
    rw [lsum_zero_of (fun σ hσm => ((hpt σ hσm).2 (heqs σ hσm)).2)]

/-- **Classification of components without trifundamentals and `adj ⊗ □`** (all ranks, any
number of nodes). The effective quiver `effA` (bifundamentals, adjoints, and an edge for every
`Λ² ⊗ □`) is finite ADE, or affine ADE with `N = tδ`; in the affine case every sporadic hyper
is a `(6, 2)` half-hyper of `SU(4) × SU(2)`, there are no `Λ²` or `S²`, and the only
fundamentals are two half-hypers at the `SU(2)` end of each `(6, 2)`. -/
theorem su_effective_classification (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter}
    {σs : List Spor} (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns)
    (hbal : SUBal k ns ms σs) (hno : NoTri σs) (hk : 0 < k)
    (hconn : Quiver.Connected k (decAdj ms σs)) :
    (∃ P vs, Quiver.IsFiniteADE P ∧ Quiver.IsoTo k (effA ms σs) P vs) ∨
    (∃ P vs, Quiver.IsAffineADE P ∧ Quiver.IsoTo k (effA ms σs) P vs ∧
      (∃ t, 0 < t ∧ ∀ a < P.m, quivN ns (vs.getD a 0) = t * P.δ a) ∧
      (∀ σ ∈ σs, ∃ a b, σ = .lamF a b true ∧ ns a = 3 ∧ ns b = 1) ∧
      ∀ i < k, quivFD ms i = 2 * sporB σs i ∧ quivAs ms i = 0 ∧ quivSy ms i = 0) := by
  have hsupp : Quiver.Supported k (effA ms σs) := by
    intro i j hpos
    unfold effA at hpos
    by_cases h1 : 0 < quivAD ms i j
    · exact quivAD_supp hwf h1
    · obtain ⟨σ, hσm, hp⟩ := exists_of_lsum_pos (f := fun σ => σ.effE i j) σs (by omega)
      exact Spor.effE_supp (hσ σ hσm) hp
  have hconn' : Quiver.Connected k (effA ms σs) := by
    intro i j hi hj
    refine reach_mono (fun x y hxy hpos => ?_) (hconn i j hi hj)
    unfold decAdj at hpos
    unfold effA
    by_cases h1 : 0 < quivAD ms x y
    · omega
    · obtain ⟨σ, hσm, hx, hy⟩ := sporAdj_pos (σs := σs) (i := x) (j := y) (by omega)
      have : σ.effE x y ≤ lsum (σs.map fun σ => σ.effE x y) :=
        le_lsum_of_mem (f := fun σ => σ.effE x y) hσm
      rcases hno σ hσm with ⟨p, hf, rfl⟩ | ⟨a, b, hf, rfl⟩
      · simp [Spor.nodes] at hx hy; omega
      · simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        have h1 : (Spor.lamF a b hf).effE x y = 1 := by
          simp only [Spor.effE]; rw [if_pos (by omega)]
        omega
  have hloop : ∀ i < k, effA ms σs i i % 2 = 0 := by
    intro i _
    unfold effA
    rw [lsum_zero_of (fun σ hσm => Spor.effE_diag (hσ σ hσm) i), Nat.add_zero, quivAD_eq]
    exact quivA_loop_even _ (baseOf_wf ms hwf) i
  rcases Quiver.classification_balanced k (effA ms σs) (quivN ns) hk (effA_symm ms σs) hsupp
      hconn' hloop (fun i _ => Nat.succ_pos _)
      (fun i hi => (eff_node hns hwf hσ hbal hno hi).1) with h | ⟨P, vs, hP, hiso, hN, hex⟩
  · exact .inl h
  · have hnd := fun i hi => (eff_node hns hwf hσ hbal hno hi).2 (hex i hi)
    refine .inr ⟨P, vs, hP, hiso, hN, fun σ hσm => ?_, fun i hi => ?_⟩
    · obtain ⟨x, hx⟩ := σ.nodes_ne_nil
      obtain ⟨a, b, rfl, hb⟩ := (hnd x (Spor.nodes_lt (hσ σ hσm) hx)).2.2.2 σ hσm hx
      exact ⟨a, b, rfl, (hσ _ hσm).2.2.2.1, hb⟩
    · exact ⟨(hnd i hi).1, (hnd i hi).2.1, (hnd i hi).2.2.1⟩

theorem decAdj_of_mem {ms : List SUDMatter} {σs : List Spor} {σ : Spor} (hσm : σ ∈ σs)
    {i j : Nat} (hi : i ∈ σ.nodes) (hj : j ∈ σ.nodes) : 0 < decAdj ms σs i j := by
  have : (if i ∈ σ.nodes ∧ j ∈ σ.nodes then 1 else 0) ≤ sporAdj σs i j :=
    le_lsum_of_mem (f := fun σ => if i ∈ σ.nodes ∧ j ∈ σ.nodes then 1 else 0) hσm
  rw [if_pos ⟨hi, hj⟩] at this
  unfold decAdj; omega

/-- **Classification of conformal all-`SU` gauge theories** (gauge algebra `⊕_{i<k} 𝔰𝔲(Nᵢ)`,
any `k ≥ 1`, any ranks; a connected content `c`, i.e. the hypergraph of hypers connects all
nodes). The content decomposes (`SUDecomp`) into decorated quiver matter `ms` (bifundamentals,
adjoints, fundamentals, `Λ²`, `S²`) and sporadic hypers `σs` (`Λ³` of `SU(6/7/8)`, `adj ⊗ □`
of `SU(2)²` and of `SU(3) × SU(2)`, `Λ² ⊗ □` of `SU(4) × SU(2/3/4)`, `SU(2)³`
trifundamentals) satisfying the balance `SUBal` at every node, and exactly one of:

1. **all nodes are `SU(2)`** ([BT] §3.4): the sporadic hypers are trifundamentals and
   `adj ⊗ □`'s, no `Λ²`, and every node has four flavours,
   `4·∑ⱼ Aᵢⱼ + Fᵢ + 8·syᵢ + ∑_σ σ.load i = 8` (trivalent graphs);
2. **the isolated `SU(3) × SU(2)`**: two nodes and a single half-hyper in `(8, 2)`;
3. **an effective finite ADE quiver**: no trifundamental or `adj ⊗ □`; the quiver `effA` of
   bifundamentals, adjoints and `Λ² ⊗ □` edges is a finite ADE Dynkin diagram (with any labels,
   the deficits filled according to `SUBal`);
4. **an effective affine ADE quiver** with `N = tδ`: the only sporadic hypers are `(6, 2)`
   half-hypers of `SU(4) × SU(2)`, there are no `Λ²`, `S²`, and the only fundamentals are two
   half-hypers at the `SU(2)` end of every `(6, 2)`. -/
theorem su_classification (hns : ∀ b < k, 1 ≤ ns b) (hk : 0 < k) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c)
    (hconn : Quiver.Connected k (hyperAdj (suG k ns) c)) :
    ∃ ms : List SUDMatter, ∃ σs : List Spor, (∀ m ∈ ms, m.WF k ns) ∧ (∀ σ ∈ σs, σ.WF k ns) ∧
      SUDecomp k ns c ms σs ∧ SUBal k ns ms σs ∧ Quiver.Connected k (decAdj ms σs) ∧
      ( -- 1. all-`SU(2)`: trivalent graphs
        ((∀ i < k, ns i = 1) ∧
          (∀ σ ∈ σs, (∃ p q r hf, σ = .tri p q r hf) ∨ (∃ a b hf, σ = .adjF a b hf)) ∧
          (∀ i < k, quivAs ms i = 0) ∧
          ∀ i < k, 4 * Quiver.fsum k (fun j => quivAD ms i j) + quivFD ms i + 8 * quivSy ms i +
            sporL ns σs i = 8) ∨
        -- 2. the isolated `SU(3) × SU(2)`
        (k = 2 ∧ ms = [] ∧ ∃ a b, σs = [.adj3 a b true] ∧ ns a = 2 ∧ ns b = 1) ∨
        -- 3. effective finite ADE
        (NoTri σs ∧ ∃ P vs, Quiver.IsFiniteADE P ∧ Quiver.IsoTo k (effA ms σs) P vs) ∨
        -- 4. effective affine ADE
        (∃ P vs, Quiver.IsAffineADE P ∧ Quiver.IsoTo k (effA ms σs) P vs ∧
          (∃ t, 0 < t ∧ ∀ a < P.m, quivN ns (vs.getD a 0) = t * P.δ a) ∧
          (∀ σ ∈ σs, ∃ a b, σ = .lamF a b true ∧ ns a = 3 ∧ ns b = 1) ∧
          ∀ i < k, quivFD ms i = 2 * sporB σs i ∧ quivAs ms i = 0 ∧ quivSy ms i = 0)) := by
  obtain ⟨ms, σs, hwf, hσ, hdec, hconnT, hbal⟩ := su_decomp hns c hv hc
  have hconn' := hconnT hconn
  refine ⟨ms, σs, hwf, hσ, hdec, hbal, hconn', ?_⟩
  by_cases hI : ∃ σ ∈ σs, (∃ p q r hf, σ = .tri p q r hf) ∨ (∃ a b hf, σ = .adjF a b hf)
  · left
    obtain ⟨y, y', hy, hy', hyy, h1, h1', hadj⟩ : ∃ y y', y < k ∧ y' < k ∧ y ≠ y' ∧
        ns y = 1 ∧ ns y' = 1 ∧ 0 < decAdj ms σs y y' := by
      obtain ⟨σ, hσm, ⟨p, q, r, hf, rfl⟩ | ⟨a, b, hf, rfl⟩⟩ := hI
      · obtain ⟨hp, hq, _, hpq, _, _, h1, h2, _⟩ := hσ _ hσm
        exact ⟨p, q, hp, hq, hpq, h1, h2, decAdj_of_mem hσm (by simp [Spor.nodes])
          (by simp [Spor.nodes])⟩
      · obtain ⟨ha, hb, hab, h1, h2⟩ := hσ _ hσm
        exact ⟨a, b, ha, hb, hab, h1, h2, decAdj_of_mem hσm (by simp [Spor.nodes])
          (by simp [Spor.nodes])⟩
    have h2 := su2_component hns hwf hσ hbal hconn' hy hy' hyy h1 h1' hadj
    exact ⟨h2, su2_family hwf hσ hbal h2⟩
  right
  by_cases hII : ∃ a b hf, Spor.adj3 a b hf ∈ σs
  · left
    obtain ⟨a, b, hf, hm⟩ := hII
    obtain ⟨_, _, _, h2a, h1b⟩ := hσ _ hm
    obtain ⟨hk2, hms, hσs⟩ := adj3_isolated hwf hσ hbal hconn' hm
    exact ⟨hk2, hms, a, b, hσs, h2a, h1b⟩
  right
  have hno : NoTri σs := by
    intro σ hσm
    cases σ with
    | lam3 p hf => exact .inl ⟨p, hf, rfl⟩
    | lamF a b hf => exact .inr ⟨a, b, hf, rfl⟩
    | adjF a b hf => exact absurd ⟨_, hσm, .inr ⟨a, b, hf, rfl⟩⟩ hI
    | tri p q r hf => exact absurd ⟨_, hσm, .inl ⟨p, q, r, hf, rfl⟩⟩ hI
    | adj3 a b hf => exact absurd ⟨a, b, hf, hσm⟩ hII
  rcases su_effective_classification hns hwf hσ hbal hno hk hconn' with h | h
  · exact .inl ⟨hno, h⟩
  · exact .inr h

end

end Semisimple
end N2
