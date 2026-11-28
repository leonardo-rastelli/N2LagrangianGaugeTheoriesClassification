import N2Classification.Semisimple.SUSporadic

/-!
# All-`SU` contents: the load of the sporadic hypers, and the decomposition

* `su_sporadic_load` (formerly a target): the contribution of a sporadic hyper at node `i` is
  `ind □ᵢ · sporLoad`, `sporLoad = (1|2) · ℓ(Rᵢ) · ∏_{j≠i} dim Rⱼ`, with `ℓ(□) = 1`,
  `ℓ(Λ³) = 6, 10, 15` for `SU(6), SU(7), SU(8)`, `ℓ(adj) = 4, 6` for `SU(2), SU(3)`,
  `ℓ(Λ²) = 2` for `SU(4)`.
* `Spor`: the sporadic hypers as combinatorial data (nodes and per-node loads, in units of
  `ind □`), `spor_lift`.
* **`su_decomp`**: a conformal all-`SU` content is a decorated quiver `ms : List SUDMatter` plus
  a list `σs : List Spor`, with the balance at every node
  `2 (A N)ᵢ + Fᵢ + 2(Nᵢ-2) asᵢ + 2(Nᵢ+2) syᵢ + ∑_σ σ.load i = 4 Nᵢ`,
  and the connectivity of the content (hypergraph `hyperAdj`: two nodes are adjacent when a
  hyper is charged under both) passes to the decomposed data (`decAdj`).
-/

namespace N2
namespace Semisimple

/-! ## The load of the sporadic hypers -/

/-- `ℓ` of the irreps occurring in sporadic hypers (`ℓ(□) = 1`): `Λ³` of `SU(6), SU(7), SU(8)`
(`6, 10, 15`), `adj` of `SU(2)`, `SU(3)` (`4, 6`), `Λ²` of `SU(4)` (`2`), `□`, `□̄` (`1`),
trivial (`0`). -/
def ellSU (n : Nat) (w : List Nat) : Nat :=
  if w = List.replicate n 0 then 0
  else if w = fw n false ∨ w = fw n true then 1
  else if n = 1 ∧ w = [2] then 4
  else if n = 2 ∧ w = [1, 1] then 6
  else if n = 3 ∧ w = [0, 1, 0] then 2
  else if w = lam3W n false ∨ w = lam3W n true then (n - 1) * (n - 2) / 2
  else 0

/-- Contribution of a sporadic hyper at node `i`, in units of `ind □ᵢ`. -/
def sporLoad (k : Nat) (ns : Nat → Nat) (h : SHyper) (i : Nat) : Nat :=
  mulH h * ellSU (ns i) (wAt h i) * dimExcept (suG k ns) h i

/-- The irreps (rank, weight) that occur at a charged node of a sporadic hyper. -/
def EllCase (n : Nat) (w : List Nat) : Prop :=
  (n = 1 ∧ (w = [1] ∨ w = [2])) ∨ (n = 2 ∧ (w = [1, 1] ∨ IsFund 2 w)) ∨
    (n = 3 ∧ (w = [0, 1, 0] ∨ IsFund 3 w)) ∨ ((n = 5 ∨ n = 6 ∨ n = 7) ∧ ∃ s, w = lam3W n s)

theorem ind_ell {n : Nat} {w : List Nat} (h : EllCase n w) : (A n).ind w = uA n * ellSU n w := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
    ⟨rfl | rfl | rfl, s, rfl⟩ <;> first | decide | (cases s <;> decide)

theorem ind_ell_triv (n : Nat) :
    (A n).ind (List.replicate n 0) = uA n * ellSU n (List.replicate n 0) := by
  rw [ind_zero_A]; simp [ellSU]

theorem ellCase_spor {na nb : Nat} {wa wb : List Nat} {half : Bool}
    (h : SporPair na wa nb wb half) : EllCase na wa ∧ EllCase nb wb := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, h23, hf, _⟩
  · exact ⟨.inl ⟨rfl, .inr rfl⟩, .inl ⟨rfl, .inl rfl⟩⟩
  · exact ⟨.inr (.inl ⟨rfl, .inl rfl⟩), .inl ⟨rfl, .inl rfl⟩⟩
  · exact ⟨.inr (.inr (.inl ⟨rfl, .inl rfl⟩)), .inl ⟨rfl, .inl rfl⟩⟩
  · refine ⟨.inr (.inr (.inl ⟨rfl, .inl rfl⟩)), ?_⟩
    rcases h23 with rfl | rfl
    · exact .inr (.inl ⟨rfl, .inr hf⟩)
    · exact .inr (.inr (.inl ⟨rfl, .inr hf⟩))

section
variable {k : Nat} {ns : Nat → Nat}

/-- At a charged node, a sporadic hyper carries one of the irreps of `EllCase`. -/
theorem sporadic_ellCase {h : SHyper} (hs : SUSporadic k ns h) {i : Nat}
    (hi : i ∈ charged (suG k ns) h) : EllCase (ns i) (wAt h i) := by
  rcases hs with ⟨p, hcp, h567, s, hw⟩ | ⟨p, q, hcp, hsp⟩ | ⟨p, q, r, hcp, h1, h2, h3, w1, w2, w3⟩
  · rw [hcp] at hi; simp at hi; subst hi
    exact .inr (.inr (.inr ⟨h567, s, hw⟩))
  · rw [hcp] at hi; simp at hi
    rcases hsp with hsp | hsp
    · have := ellCase_spor hsp
      rcases hi with rfl | rfl
      · exact this.1
      · exact this.2
    · have := ellCase_spor hsp
      rcases hi with rfl | rfl
      · exact this.2
      · exact this.1
  · rw [hcp] at hi; simp at hi
    rcases hi with rfl | rfl | rfl
    · rw [h1, w1]; exact .inl ⟨rfl, .inl rfl⟩
    · rw [h2, w2]; exact .inl ⟨rfl, .inl rfl⟩
    · rw [h3, w3]; exact .inl ⟨rfl, .inl rfl⟩

/-- **The sporadic hypers contribute `ind □ᵢ · sporLoad` at node `i`.** -/
theorem su_sporadic_load (hns : ∀ b < k, 1 ≤ ns b) {h : SHyper}
    (hv : Valid (suG k ns) h) (hs : SUSporadic k ns h) {i : Nat} (hi : i < k) :
    contribAt (suG k ns) i h = uA (ns i) * sporLoad k ns h i := by
  have _ := hns; have _ := hv
  have hind : (A (ns i)).ind (wAt h i) = uA (ns i) * ellSU (ns i) (wAt h i) := by
    by_cases hc : i ∈ charged (suG k ns) h
    · exact ind_ell (sporadic_ellCase hs hc)
    · rw [triv_of_not_mem hi hc]; exact ind_ell_triv _
  unfold contribAt sporLoad
  rw [fac_suG ns hi, hind]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

end

/-! ## Sporadic hypers as combinatorial data -/

/-- The sporadic hypers: `Λ³` of `SU(6/7/8)` at `p`; `adj ⊗ □` of `SU(2)_a × SU(2)_b`;
`adj ⊗ □` of `SU(3)_a × SU(2)_b`; `Λ² ⊗ □` of `SU(4)_a × SU(N_b)` (`N_b = 2, 3, 4`); the
`SU(2)³` trifundamental. The flag is `half`. -/
inductive Spor
  | lam3 (p : Nat) (hf : Bool)
  | adjF (a b : Nat) (hf : Bool)
  | adj3 (a b : Nat) (hf : Bool)
  | lamF (a b : Nat) (hf : Bool)
  | tri (p q r : Nat) (hf : Bool)
deriving Repr, DecidableEq

/-- `ℓ(Λ³)` of `SU(n+1)`: `6, 10, 15` for `n = 5, 6, 7`. -/
def ell3 (n : Nat) : Nat := (n - 1) * (n - 2) / 2

namespace Spor

def nodes : Spor → List Nat
  | lam3 p _ => [p]
  | adjF a b _ => [a, b]
  | adj3 a b _ => [a, b]
  | lamF a b _ => [a, b]
  | tri p q r _ => [p, q, r]

def WF (k : Nat) (ns : Nat → Nat) : Spor → Prop
  | lam3 p hf => p < k ∧ (ns p = 5 ∨ ns p = 6 ∨ ns p = 7) ∧ (hf = true → ns p = 5)
  | adjF a b _ => a < k ∧ b < k ∧ a ≠ b ∧ ns a = 1 ∧ ns b = 1
  | adj3 a b _ => a < k ∧ b < k ∧ a ≠ b ∧ ns a = 2 ∧ ns b = 1
  | lamF a b hf => a < k ∧ b < k ∧ a ≠ b ∧ ns a = 3 ∧
      (ns b = 1 ∨ ((ns b = 2 ∨ ns b = 3) ∧ hf = false))
  | tri p q r _ => p < k ∧ q < k ∧ r < k ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ns p = 1 ∧ ns q = 1 ∧ ns r = 1

/-- Load at node `i`, in units of `ind □ᵢ`. -/
def load (ns : Nat → Nat) : Spor → Nat → Nat
  | lam3 p hf, i => if i = p then mulB hf * ell3 (ns p) else 0
  | adjF a b hf, i => if i = a then 8 * mulB hf else if i = b then 3 * mulB hf else 0
  | adj3 a b hf, i => if i = a then 12 * mulB hf else if i = b then 8 * mulB hf else 0
  | lamF a b hf, i => if i = a then 2 * mulB hf * (ns b + 1) else if i = b then 6 * mulB hf else 0
  | tri p q r hf, i => if i = p ∨ i = q ∨ i = r then 4 * mulB hf else 0

/-- `σ` describes the hyper `h`: half/full flag and the irreps at the nodes of `σ` (`h` is
trivial elsewhere when `charged h = σ.nodes`). -/
def Rep (ns : Nat → Nat) : Spor → SHyper → Prop
  | lam3 p hf, h => h.half = hf ∧ ∃ s, wAt h p = lam3W (ns p) s
  | adjF a b hf, h => h.half = hf ∧ wAt h a = [2] ∧ wAt h b = [1]
  | adj3 a b hf, h => h.half = hf ∧ wAt h a = [1, 1] ∧ wAt h b = [1]
  | lamF a b hf, h => h.half = hf ∧ wAt h a = [0, 1, 0] ∧ IsFund (ns b) (wAt h b)
  | tri p q r hf, h => h.half = hf ∧ wAt h p = [1] ∧ wAt h q = [1] ∧ wAt h r = [1]

theorem load_of_not_mem (ns : Nat → Nat) (σ : Spor) {i : Nat} (hi : i ∉ σ.nodes) :
    σ.load ns i = 0 := by
  cases σ <;> simp_all [nodes, load]

end Spor

section
variable {k : Nat} {ns : Nat → Nat}

theorem fprod_two {n i j : Nat} {f : Nat → Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (h : ∀ b < n, b ≠ i → b ≠ j → f b = 1) : fprod n f = f i * f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ]
    by_cases hin : i = n
    · subst hin
      rw [fprod_single (show j < i by omega) (fun b hb hbj => h b (by omega) (by omega) hbj)]
      exact Nat.mul_comm _ _
    · by_cases hjn : j = n
      · subst hjn
        rw [fprod_single (show i < j by omega) (fun b hb hbi => h b (by omega) hbi (by omega))]
      · rw [ih (by omega) (by omega) (fun b hb h1 h2 => h b (by omega) h1 h2),
          h n (by omega) (Ne.symm hin) (Ne.symm hjn)]
        simp

theorem dimExcept_three (h : SHyper) {i q r : Nat} (hq : q < k) (hr : r < k)
    (hiq : i ≠ q) (hir : i ≠ r) (hqr : q ≠ r)
    (hz : ∀ b < k, b ≠ i → b ≠ q → b ≠ r → wAt h b = List.replicate (ns b) 0) :
    dimExcept (suG k ns) h i = (A (ns q)).dim (wAt h q) * (A (ns r)).dim (wAt h r) := by
  unfold dimExcept
  rw [suG_length, fprod_two hq hr hqr, if_neg (Ne.symm hiq), if_neg (Ne.symm hir),
    fac_suG ns hq, fac_suG ns hr]
  intro b hb h1 h2
  by_cases hbi : b = i
  · simp [hbi]
  · rw [if_neg hbi, fac_suG ns hb, hz b hb hbi h1 h2, dim_zero_A]

theorem ellSU_fund {n : Nat} {w : List Nat} (hn : n = 1 ∨ n = 2 ∨ n = 3) (hw : IsFund n w) :
    ellSU n w = 1 ∧ (A n).dim w = n + 1 := by
  rcases hn with rfl | rfl | rfl <;> rcases hw with rfl | rfl <;> decide

/-- **Lifting a sporadic hyper** to `Spor` data: same charged nodes, and the contribution at
every node is `ind □ᵢ · σ.load i`. -/
theorem spor_lift (hns : ∀ b < k, 1 ≤ ns b) {h : SHyper} (hv : Valid (suG k ns) h)
    (hs : SUSporadic k ns h) :
    ∃ σ : Spor, σ.WF k ns ∧ σ.Rep ns h ∧ (∀ i, i ∈ charged (suG k ns) h ↔ i ∈ σ.nodes) ∧
      ∀ i < k, contribAt (suG k ns) i h = uA (ns i) * σ.load ns i := by
  have key : ∀ σ : Spor, (∀ i, i ∈ charged (suG k ns) h ↔ i ∈ σ.nodes) →
      (∀ i ∈ σ.nodes, i < k → sporLoad k ns h i = σ.load ns i) →
      ∀ i < k, contribAt (suG k ns) i h = uA (ns i) * σ.load ns i := by
    intro σ hn hl i hi
    rw [su_sporadic_load hns hv hs hi]
    by_cases hm : i ∈ σ.nodes
    · rw [hl i hm hi]
    · rw [σ.load_of_not_mem ns hm]
      have : wAt h i = List.replicate (ns i) 0 := triv_of_not_mem hi (fun h' => hm ((hn i).mp h'))
      unfold sporLoad; rw [this]; simp [ellSU]
  rcases id hs with ⟨p, hcp, h567, s, hw⟩ | ⟨p, q, hcp, hsp⟩ |
    ⟨p, q, r, hcp, h1, h2, h3, w1, w2, w3⟩
  · have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hn : ∀ i, i ∈ charged (suG k ns) h ↔ i ∈ (Spor.lam3 p h.half).nodes := by
      intro i; rw [hcp]; simp [Spor.nodes]
    have hhalf : h.half = true → ns p = 5 := by
      intro hh
      have hsd := (hv.2.2.2 hh).1 p (by rw [suG_length]; exact hp)
      rw [fac_suG ns hp, hw] at hsd
      rcases h567 with e | e | e
      · exact e
      · rw [e] at hsd; exfalso; cases s <;> revert hsd <;> decide
      · rw [e] at hsd; exfalso; cases s <;> revert hsd <;> decide
    refine ⟨.lam3 p h.half, ⟨hp, h567, hhalf⟩, ⟨rfl, s, hw⟩, hn, key _ hn ?_⟩
    intro i hi _
    simp [Spor.nodes] at hi; subst hi
    unfold sporLoad
    rw [dimExcept_one h (zero_of_charged_single hcp), hw, mulH_eq]
    simp only [Spor.load, if_true, Nat.mul_one]
    congr 1
    rcases h567 with e | e | e <;> rw [e] <;> cases s <;> decide
  · have hnd := nodup_charged (gs := suG k ns) h
    rw [hcp] at hnd
    have hpq : p ≠ q := by simpa using hnd
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    have hz : ∀ b < k, b ≠ p → b ≠ q → wAt h b = List.replicate (ns b) 0 :=
      fun b hb h1 h2 => triv_of_not_mem hb (by rw [hcp]; simp [h1, h2])
    have dP : dimExcept (suG k ns) h p = (A (ns q)).dim (wAt h q) := dimExcept_two hns h hq hpq hz
    have dQ : dimExcept (suG k ns) h q = (A (ns p)).dim (wAt h p) :=
      dimExcept_two hns h hp (Ne.symm hpq) (fun b hb h1 h2 => hz b hb h2 h1)
    -- the generic two-node case, with `(a, b)` an orientation of `{p, q}`
    have two : ∀ a b, (a = p ∧ b = q) ∨ (a = q ∧ b = p) →
        SporPair (ns a) (wAt h a) (ns b) (wAt h b) h.half →
        ∃ σ : Spor, σ.WF k ns ∧ σ.Rep ns h ∧ (∀ i, i ∈ charged (suG k ns) h ↔ i ∈ σ.nodes) ∧
          ∀ i < k, contribAt (suG k ns) i h = uA (ns i) * σ.load ns i := by
      intro a b hab hsp
      have ha : a < k := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hb : b < k := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hab' : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have dA : dimExcept (suG k ns) h a = (A (ns b)).dim (wAt h b) := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact dP
        · exact dQ
      have dB : dimExcept (suG k ns) h b = (A (ns a)).dim (wAt h a) := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact dQ
        · exact dP
      have hn2 : ∀ σ : Spor, σ.nodes = [a, b] →
          ∀ i, i ∈ charged (suG k ns) h ↔ i ∈ σ.nodes := by
        intro σ e i; rw [hcp, e]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
      rcases hsp with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4, e5⟩
      · refine ⟨.adjF a b h.half, ⟨ha, hb, hab', e1, e3⟩, ⟨rfl, e2, e4⟩, hn2 _ rfl, key _ (hn2 _ rfl) ?_⟩
        intro i hi _
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
        unfold sporLoad
        rcases hi with rfl | rfl
        · rw [dA, e1, e2, e3, e4, mulH_eq]; simp only [Spor.load, if_true]
          show mulB h.half * 4 * 2 = 8 * mulB h.half; omega
        · rw [dB, e1, e2, e3, e4, mulH_eq]; simp only [Spor.load, if_neg hab'.symm, if_true]
          show mulB h.half * 1 * 3 = 3 * mulB h.half; omega
      · refine ⟨.adj3 a b h.half, ⟨ha, hb, hab', e1, e3⟩, ⟨rfl, e2, e4⟩, hn2 _ rfl, key _ (hn2 _ rfl) ?_⟩
        intro i hi _
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
        unfold sporLoad
        rcases hi with rfl | rfl
        · rw [dA, e1, e2, e3, e4, mulH_eq]; simp only [Spor.load, if_true]
          show mulB h.half * 6 * 2 = 12 * mulB h.half; omega
        · rw [dB, e1, e2, e3, e4, mulH_eq]; simp only [Spor.load, if_neg hab'.symm, if_true]
          show mulB h.half * 1 * 8 = 8 * mulB h.half; omega
      · refine ⟨.lamF a b h.half, ⟨ha, hb, hab', e1, .inl e3⟩,
          ⟨rfl, e2, by rw [e3, e4]; exact isFund_A1⟩, hn2 _ rfl,
          key _ (hn2 _ rfl) ?_⟩
        intro i hi _
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
        unfold sporLoad
        rcases hi with rfl | rfl
        · rw [dA, e1, e2, e3, e4, mulH_eq]; simp only [Spor.load, if_true]; rw [e3]
          show mulB h.half * 2 * 2 = 2 * mulB h.half * (1 + 1); omega
        · rw [dB, e1, e2, e3, e4, mulH_eq]; simp only [Spor.load, if_neg hab'.symm, if_true]
          show mulB h.half * 1 * 6 = 6 * mulB h.half; omega
      · refine ⟨.lamF a b h.half, ⟨ha, hb, hab', e1, .inr ⟨e3, e5⟩⟩, ⟨rfl, e2, e4⟩, hn2 _ rfl,
          key _ (hn2 _ rfl) ?_⟩
        have hfb := ellSU_fund (n := ns b) (by omega) e4
        intro i hi _
        simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
        unfold sporLoad
        rcases hi with rfl | rfl
        · rw [dA, e1, e2, hfb.2, mulH_eq]; simp only [Spor.load, if_true]
          show mulB h.half * 2 * (ns b + 1) = 2 * mulB h.half * (ns b + 1)
          rw [Nat.mul_comm (mulB h.half) 2]
        · rw [dB, hfb.1, e1, e2, mulH_eq]; simp only [Spor.load, if_neg hab'.symm, if_true]
          show mulB h.half * 1 * 6 = 6 * mulB h.half; omega
    rcases hsp with hsp | hsp
    · exact two p q (.inl ⟨rfl, rfl⟩) hsp
    · exact two q p (.inr ⟨rfl, rfl⟩) hsp
  · have hnd := nodup_charged (gs := suG k ns) h
    rw [hcp] at hnd
    have hpq : p ≠ q := fun e => by subst e; simp at hnd
    have hpr : p ≠ r := fun e => by subst e; simp at hnd
    have hqr : q ≠ r := fun e => by subst e; simp at hnd
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    have hr : r < k := charged_lt (by rw [hcp]; simp)
    have hz : ∀ b < k, b ≠ p → b ≠ q → b ≠ r → wAt h b = List.replicate (ns b) 0 :=
      fun b hb h1 h2 h3 => triv_of_not_mem hb (by rw [hcp]; simp [h1, h2, h3])
    have hn : ∀ i, i ∈ charged (suG k ns) h ↔ i ∈ (Spor.tri p q r h.half).nodes := by
      intro i; rw [hcp]; simp [Spor.nodes]
    refine ⟨.tri p q r h.half, ⟨hp, hq, hr, hpq, hpr, hqr, h1, h2, h3⟩, ⟨rfl, w1, w2, w3⟩, hn, key _ hn ?_⟩
    intro i hi _
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    have hl : i = p ∨ i = q ∨ i = r := hi
    simp only [Spor.load, hl, if_true]
    unfold sporLoad
    rcases hi with rfl | rfl | rfl
    · rw [dimExcept_three h hq hr hpq hpr hqr hz, h1, h2, h3, w1, w2, w3, mulH_eq]
      show mulB h.half * 1 * (2 * 2) = 4 * mulB h.half; omega
    · rw [dimExcept_three h hp hr (Ne.symm hpq) hqr hpr
        (fun b hb e1 e2 e3 => hz b hb e2 e1 e3), h1, h2, h3, w1, w2, w3, mulH_eq]
      show mulB h.half * 1 * (2 * 2) = 4 * mulB h.half; omega
    · rw [dimExcept_three h hp hq (Ne.symm hpr) (Ne.symm hqr) hpq
        (fun b hb e1 e2 e3 => hz b hb e2 e3 e1), h1, h2, h3, w1, w2, w3, mulH_eq]
      show mulB h.half * 1 * (2 * 2) = 4 * mulB h.half; omega

end

/-! ## The decomposition of a conformal all-`SU` content -/

/-- Hypergraph adjacency of a content: the number of hypers charged under both `i` and `j`. -/
def hyperAdj (gs : List SimpleData) (c : List SHyper) (i j : Nat) : Nat :=
  lsum (c.map fun h => if i ∈ charged gs h ∧ j ∈ charged gs h then 1 else 0)

/-- Adjacency of sporadic data: the number of sporadic hypers through both `i` and `j`. -/
def sporAdj (σs : List Spor) (i j : Nat) : Nat :=
  lsum (σs.map fun σ => if i ∈ σ.nodes ∧ j ∈ σ.nodes then 1 else 0)

/-- Adjacency of decomposed data. -/
def decAdj (ms : List SUDMatter) (σs : List Spor) (i j : Nat) : Nat :=
  quivAD ms i j + sporAdj σs i j

/-- Total sporadic load at `i`. -/
def sporL (ns : Nat → Nat) (σs : List Spor) (i : Nat) : Nat := lsum (σs.map fun σ => σ.load ns i)

/-- The nodes of decorated matter. -/
def SUDMatter.supp : SUDMatter → List Nat
  | .base (.edge p q _ _) => [p, q]
  | .base (.adj p) => [p]
  | .base (.fund p _ _) => [p]
  | .asym p _ => [p]
  | .sym p _ => [p]

theorem exists_of_lsum_pos {α : Type} {f : α → Nat} (l : List α) :
    0 < lsum (l.map f) → ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => intro h; simp [lsum] at h
  | cons x l ih =>
    intro h
    simp only [List.map_cons, lsum] at h
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self, hx⟩
    · obtain ⟨y, hy, hy'⟩ := ih (by omega)
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem le_lsum_of_mem {α : Type} {f : α → Nat} {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ lsum (l.map f) := lsum_le_of_mem' (List.mem_map_of_mem hx)

/-- `F2` (not in core). -/
inductive F2 {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : F2 P [] []
  | cons {a b la lb} : P a b → F2 P la lb → F2 P (a :: la) (b :: lb)

theorem forall₂_of_forall_exists {α β : Type} {P : α → β → Prop} :
    ∀ l : List β, (∀ b ∈ l, ∃ a, P a b) → ∃ la : List α, F2 P la l
  | [], _ => ⟨[], .nil⟩
  | b :: l, H => by
    obtain ⟨a, ha⟩ := H b List.mem_cons_self
    obtain ⟨la, hla⟩ := forall₂_of_forall_exists l (fun x hx => H x (List.mem_cons_of_mem _ hx))
    exact ⟨a :: la, .cons ha hla⟩

theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} :
    ∀ {la : List α} {lb : List β}, F2 P la lb → ∀ {b}, b ∈ lb → ∃ a ∈ la, P a b
  | _, _, .nil, _, hb => by simp at hb
  | a :: _, _ :: _, .cons hab hr, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_mem_right hr hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall₂_mem_left {α β : Type} {P : α → β → Prop} :
    ∀ {la : List α} {lb : List β}, F2 P la lb → ∀ {a}, a ∈ la → ∃ b ∈ lb, P a b
  | _, _, .nil, _, ha => by simp at ha
  | _ :: _, b :: _, .cons hab hr, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_mem_left hr ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem lsum_forall₂ {α β : Type} {P : α → β → Prop} {f : α → Nat} {g : β → Nat}
    (hfg : ∀ a b, P a b → g b = f a) :
    ∀ {la : List α} {lb : List β}, F2 P la lb → lsum (lb.map g) = lsum (la.map f)
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons hab hr => by
    simp only [List.map_cons, lsum]; rw [hfg _ _ hab, lsum_forall₂ hfg hr]

theorem F2.imp {α β : Type} {P Q : α → β → Prop} (H : ∀ a b, P a b → Q a b) :
    ∀ {la : List α} {lb : List β}, F2 P la lb → F2 Q la lb
  | _, _, .nil => .nil
  | _, _, .cons h r => .cons (H _ _ h) (F2.imp H r)

/-- `(ms, σs)` is a decomposition of the content `c`: up to order, `c` is the decorated matter
`ms` followed by hypers `sp`, the `j`-th of which is described by the `j`-th `σ` (same charged
nodes, same irreps, same half/full flag). -/
def SUDecomp (k : Nat) (ns : Nat → Nat) (c : List SHyper) (ms : List SUDMatter) (σs : List Spor) :
    Prop :=
  ∃ sp : List SHyper, (ms.map (SUDMatter.toHyper k ns) ++ sp).Perm c ∧
    (∀ h ∈ sp, SUSporadic k ns h) ∧
    F2 (fun σ h => σ.Rep ns h ∧ ∀ i, i ∈ charged (suG k ns) h ↔ i ∈ σ.nodes) σs sp

theorem reach_mono {A B : Nat → Nat → Nat} (H : ∀ i j, i ≠ j → 0 < A i j → 0 < B i j)
    {i j : Nat} (h : Quiver.Reach A i j) : Quiver.Reach B i j := by
  induction h with
  | refl => exact .refl _
  | @step b d _ hjk ih =>
    by_cases e : b = d
    · subst e; exact ih
    · exact .step ih (H _ _ e hjk)

section
variable {k : Nat} {ns : Nat → Nat}

theorem charged_toHyperD (m : SUDMatter) {i : Nat}
    (hi : i ∈ charged (suG k ns) (m.toHyper k ns)) : i ∈ m.supp := by
  have hlt := charged_lt hi
  have hnt := (mem_charged.mp hi).2
  refine Classical.byContradiction fun hn => hnt ?_
  unfold TrivAt; rw [fac_suG ns hlt, zeroW_A]
  cases m with
  | base m =>
    cases m with
    | edge p q s t =>
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      simp only [wAt, SUDMatter.toHyper, SUMatter.toHyper]
      rw [getD_map_range k _ _ hlt]; simp [hn.1, hn.2]
    | adj p =>
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hn
      simp only [wAt, SUDMatter.toHyper, SUMatter.toHyper]
      rw [getD_map_range k _ _ hlt]; simp [hn]
    | fund p s hf =>
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hn
      simp only [wAt, SUDMatter.toHyper, SUMatter.toHyper]
      rw [getD_map_range k _ _ hlt]; simp [hn]
  | asym p s =>
    simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hn
    simp only [wAt, SUDMatter.toHyper]
    rw [getD_map_range k _ _ hlt]; simp [hn]
  | sym p s =>
    simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hn
    simp only [wAt, SUDMatter.toHyper]
    rw [getD_map_range k _ _ hlt]; simp [hn]

theorem e_of_supp (m : SUDMatter) {i j : Nat} (hij : i ≠ j) (hi : i ∈ m.supp) (hj : j ∈ m.supp) :
    m.e i j = 1 := by
  cases m with
  | base m =>
    cases m with
    | edge p q s t =>
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hi hj
      simp only [SUDMatter.e, SUMatter.e]
      rw [if_pos (by omega)]
    | adj p => simp [SUDMatter.supp] at hi hj; omega
    | fund p s hf => simp [SUDMatter.supp] at hi hj; omega
  | asym p s => simp [SUDMatter.supp] at hi hj; omega
  | sym p s => simp [SUDMatter.supp] at hi hj; omega

/-- **Decomposition of a conformal all-`SU` content** (all ranks, any number of nodes). There
are decorated quiver matter `ms` and sporadic data `σs` such that the balance
`2 (A N)ᵢ + Fᵢ + 2(Nᵢ-2) asᵢ + 2(Nᵢ+2) syᵢ + ∑_σ σ.load i = 4 Nᵢ` holds at every node, and the
connectivity of the content passes to `decAdj ms σs`. -/
theorem su_decomp (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) :
    ∃ ms : List SUDMatter, ∃ σs : List Spor, (∀ m ∈ ms, m.WF k ns) ∧ (∀ σ ∈ σs, σ.WF k ns) ∧
      SUDecomp k ns c ms σs ∧
      (Quiver.Connected k (hyperAdj (suG k ns) c) → Quiver.Connected k (decAdj ms σs)) ∧
      ∀ i < k, 2 * Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) + quivFD ms i +
        2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i + sporL ns σs i =
          4 * quivN ns i := by
  obtain ⟨ms, sp, hwf, hsp, hperm, hbal⟩ := su_shifted_balance hns c hv hc
  have hmem : ∀ h, h ∈ c ↔ h ∈ ms.map (SUDMatter.toHyper k ns) ++ sp := fun h => hperm.mem_iff.symm
  obtain ⟨σs, hσ⟩ := forall₂_of_forall_exists (P := fun (σ : Spor) h => σ.WF k ns ∧
      σ.Rep ns h ∧ (∀ i, i ∈ charged (suG k ns) h ↔ i ∈ σ.nodes) ∧
      ∀ i < k, contribAt (suG k ns) i h = uA (ns i) * σ.load ns i) sp
    (fun h hh => spor_lift hns (hv h ((hmem h).mpr (List.mem_append_right _ hh))) (hsp h hh))
  refine ⟨ms, σs, hwf, ?_, ⟨sp, hperm, hsp, F2.imp (fun _ _ H => ⟨H.2.1, H.2.2.1⟩) hσ⟩, ?_, ?_⟩
  · intro σ hσm
    obtain ⟨_, _, H⟩ := forall₂_mem_left hσ hσm
    exact H.1
  · intro hconn i j hi hj
    refine reach_mono (fun x y hxy hpos => ?_) (hconn i j hi hj)
    obtain ⟨h, hh, hpos'⟩ := exists_of_lsum_pos _ hpos
    have hxy' : x ∈ charged (suG k ns) h ∧ y ∈ charged (suG k ns) h :=
      Classical.byContradiction fun hn => by simp [hn] at hpos'
    rcases List.mem_append.mp ((hmem h).mp hh) with hm | hs
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      have he := e_of_supp m hxy (charged_toHyperD m hxy'.1) (charged_toHyperD m hxy'.2)
      have : m.e x y ≤ quivAD ms x y := le_lsum_of_mem (f := fun (m : SUDMatter) => m.e x y) hm'
      unfold decAdj; omega
    · obtain ⟨σ, hσm, _, _, hn, _⟩ := forall₂_mem_right hσ hs
      have : (if x ∈ σ.nodes ∧ y ∈ σ.nodes then 1 else 0) ≤ sporAdj σs x y :=
        le_lsum_of_mem (f := fun σ => if x ∈ σ.nodes ∧ y ∈ σ.nodes then 1 else 0) hσm
      rw [if_pos ⟨(hn x).mp hxy'.1, (hn y).mp hxy'.2⟩] at this
      unfold decAdj; omega
  · intro i hi
    have hs : lsum (sp.map (contribAt (suG k ns) i)) = uA (ns i) * sporL ns σs i := by
      unfold sporL
      rw [← lsum_map_mul]
      exact lsum_forall₂ (f := fun σ => uA (ns i) * σ.load ns i) (fun σ h H => H.2.2.2 i hi) hσ
    have := hbal i hi
    rw [hs, ← Nat.mul_add] at this
    apply Nat.eq_of_mul_eq_mul_left (uA_pos _ (hns i hi))
    rw [this]; exact Nat.mul_comm _ _

end

end Semisimple
end N2
