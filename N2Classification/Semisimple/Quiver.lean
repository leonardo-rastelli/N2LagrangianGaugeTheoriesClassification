import N2Classification.Semisimple.SUFacts
import N2Classification.Quiver.Graph

/-!
# Q7 skeleton: from an SU content to a balanced quiver

Gauge algebra `⊕_{i<k} 𝔰𝔲(nsᵢ + 1)` (`suG k ns`), with matter built from

* `edge p q s t`: a full bifundamental `□_p ⊗ □_q` (`s`, `t` choose `□` or `□̄`), `p ≠ q`;
* `adj p`: a full adjoint of node `p`;
* `fund p s half`: a (half- if `half`) hyper in `□` or `□̄` of node `p`.

`SUMatter.toHyper` gives the corresponding hyper of the semisimple model of `Defs.lean`, i.e.
the trivial representation at every other node. From the list `ms` of matter we read off the
quiver:

* `quivA ms i j` = number of bifundamentals between `i ≠ j`; `quivA ms i i` = `2 · #adjoints`;
* `quivN ns i = nsᵢ + 1` (the `N` of `SU(N)`);
* `quivF ms i` = number of fundamentals of node `i`, counted in half-hypers.

**Bridge** (`su_conformal_iff`): the content is conformal iff at every node
`2 (A N)ᵢ + Fᵢ = 4 Nᵢ`, i.e. the fundamentals fill the deficit `Fᵢ/2 = 2Nᵢ − (AN)ᵢ`.
**Classification** (`su_quiver_classification`): for a connected such quiver,
`Quiver.classification_balanced` applies: the quiver is finite ADE, or affine ADE with
`N = tδ` and no fundamentals.

This uses only `ℓ(□) = ℓ(□̄) = 1`, `ℓ(adj) = 2N`, `dim □ = N`, `dim 0 = 1` (`SUFacts.lean`),
valid for all `N ≥ 2`.
-/

namespace N2
namespace Semisimple

/-- The gauge algebra `⊕_{i<k} 𝔰𝔲(nsᵢ+1)`. -/
def suG (k : Nat) (ns : Nat → Nat) : List SimpleData := (List.range k).map fun i => A (ns i)

/-- Matter of an SU quiver. -/
inductive SUMatter
  | edge (p q : Nat) (s t : Bool)
  | adj (p : Nat)
  | fund (p : Nat) (s half : Bool)
deriving Repr, DecidableEq

namespace SUMatter

/-- Nodes in range; the two ends of a bifundamental are distinct. -/
def WF (k : Nat) : SUMatter → Prop
  | edge p q _ _ => p ≠ q ∧ p < k ∧ q < k
  | adj p => p < k
  | fund p _ _ => p < k

/-- The hyper of the semisimple model. -/
def toHyper (k : Nat) (ns : Nat → Nat) : SUMatter → SHyper
  | edge p q s t => ⟨(List.range k).map fun b =>
      if b = p then fw (ns b) s else if b = q then fw (ns b) t else List.replicate (ns b) 0, false⟩
  | adj p => ⟨(List.range k).map fun b =>
      if b = p then (A (ns b)).adjoint else List.replicate (ns b) 0, false⟩
  | fund p s hf => ⟨(List.range k).map fun b =>
      if b = p then fw (ns b) s else List.replicate (ns b) 0, hf⟩

/-- Contribution to the adjacency matrix (loops count twice). -/
def e : SUMatter → Nat → Nat → Nat
  | edge p q _ _, i, j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then 1 else 0
  | adj p, i, j => if i = p ∧ j = p then 2 else 0
  | fund .., _, _ => 0

/-- Fundamentals, in half-hypers. -/
def f : SUMatter → Nat → Nat
  | fund p _ hf, i => if i = p then (if hf then 1 else 2) else 0
  | _, _ => 0

end SUMatter

def quivA (ms : List SUMatter) (i j : Nat) : Nat := lsum (ms.map fun m => m.e i j)
def quivF (ms : List SUMatter) (i : Nat) : Nat := lsum (ms.map fun m => m.f i)
def quivN (ns : Nat → Nat) (i : Nat) : Nat := ns i + 1

/-! ## Per-hyper computation -/

theorem suG_length (k : Nat) (ns : Nat → Nat) : (suG k ns).length = k := by simp [suG]

theorem getD_map_range {α : Type} (k : Nat) (F : Nat → α) (d : α) {b : Nat} (hb : b < k) :
    ((List.range k).map F).getD b d = F b := by
  simp [List.getD_eq_getElem?_getD, hb]

theorem fac_suG {k : Nat} (ns : Nat → Nat) {b : Nat} (hb : b < k) :
    fac (suG k ns) b = A (ns b) := getD_map_range k _ _ hb

theorem fsum_eq_ssum (n : Nat) (f : Nat → Nat) : Quiver.fsum n f = ssum n f := rfl

section
variable {k : Nat} {ns : Nat → Nat}

/-- `dimExcept` when every node other than `i` and `q` carries the trivial representation. -/
theorem dimExcept_two (hns : ∀ b < k, 1 ≤ ns b) (h : SHyper) {i q : Nat} (hq : q < k)
    (hiq : i ≠ q)
    (hz : ∀ b < k, b ≠ i → b ≠ q → wAt h b = List.replicate (ns b) 0) :
    dimExcept (suG k ns) h i = (A (ns q)).dim (wAt h q) := by
  unfold dimExcept
  rw [suG_length, fprod_single hq, if_neg (Ne.symm hiq), fac_suG ns hq]
  intro b hb hbq
  by_cases hbi : b = i
  · simp [hbi]
  · rw [if_neg hbi, fac_suG ns hb, hz b hb hbi hbq, dim_zero_A]

theorem dimExcept_one (h : SHyper) {i : Nat}
    (hz : ∀ b < k, b ≠ i → wAt h b = List.replicate (ns b) 0) :
    dimExcept (suG k ns) h i = 1 := by
  unfold dimExcept
  rw [suG_length]
  apply fprod_one
  intro b hb
  by_cases hbi : b = i
  · simp [hbi]
  · rw [if_neg hbi, fac_suG ns hb, hz b hb hbi, dim_zero_A]

theorem contrib_zero_of (h : SHyper) {i : Nat} (hi : i < k)
    (hz : wAt h i = List.replicate (ns i) 0) : contribAt (suG k ns) i h = 0 := by
  apply contribAt_trivial
  unfold TrivAt; rw [hz, fac_suG ns hi, zeroW_A]

theorem fsum_zero_of {g : Nat → Nat} (h : ∀ j < k, g j = 0) : Quiver.fsum k g = 0 := by
  rw [Quiver.fsum_congr k h, Quiver.fsum_zero_fun]

/-- **Per-hyper identity.** At the node `i`, the matter `m` contributes
`ind □ᵢ · (2 ∑ⱼ eᵢⱼ Nⱼ + fᵢ)`. -/
theorem contrib_toHyper (hns : ∀ b < k, 1 ≤ ns b) (m : SUMatter) (hm : m.WF k) {i : Nat}
    (hi : i < k) :
    contribAt (suG k ns) i (m.toHyper k ns) =
      uA (ns i) * (2 * Quiver.fsum k (fun j => m.e i j * quivN ns j) + m.f i) := by
  have hw : ∀ b < k, wAt (m.toHyper k ns) b = (m.toHyper k ns).ws.getD b [] := fun _ _ => rfl
  cases m with
  | edge p q s t =>
    obtain ⟨hpq, hp, hq⟩ := hm
    have hwb : ∀ b < k, wAt (SUMatter.toHyper k ns (.edge p q s t)) b =
        if b = p then fw (ns b) s else if b = q then fw (ns b) t else
          List.replicate (ns b) 0 := fun b hb => getD_map_range k _ _ hb
    by_cases hip : i = p
    · subst hip
      have hd := dimExcept_two hns (SUMatter.toHyper k ns (.edge i q s t)) hq hpq
        (fun b hb h1 h2 => by rw [hwb b hb, if_neg h1, if_neg h2])
      rw [hwb q hq, if_neg (Ne.symm hpq), if_pos rfl, dim_fw _ (hns q hq)] at hd
      have hs : Quiver.fsum k (fun j => SUMatter.e (.edge i q s t) i j * quivN ns j) =
          quivN ns q := by
        rw [fsum_eq_ssum, ssum_single hq]
        · simp [SUMatter.e]
        · intro b _ hbq; simp [SUMatter.e, hbq, hpq]
      rw [hs]
      unfold contribAt
      rw [hd, hwb i hi, if_pos rfl, fac_suG ns hi, ind_fw _ (hns i hi)]
      simp only [mulH, SUMatter.f, quivN, SUMatter.toHyper]
      grind
    by_cases hiq : i = q
    · subst hiq
      have hd := dimExcept_two hns (SUMatter.toHyper k ns (.edge p i s t)) hp (Ne.symm hpq)
        (fun b hb h1 h2 => by rw [hwb b hb, if_neg h2, if_neg h1])
      rw [hwb p hp, if_pos rfl, dim_fw _ (hns p hp)] at hd
      have hs : Quiver.fsum k (fun j => SUMatter.e (.edge p i s t) i j * quivN ns j) =
          quivN ns p := by
        rw [fsum_eq_ssum, ssum_single hp]
        · simp [SUMatter.e]
        · intro b _ hbp; simp [SUMatter.e, hbp, Ne.symm hpq]
      rw [hs]
      unfold contribAt
      rw [hd, hwb i hi, if_neg hip, if_pos rfl, fac_suG ns hi, ind_fw _ (hns i hi)]
      simp only [mulH, SUMatter.f, quivN, SUMatter.toHyper]
      grind
    · rw [contrib_zero_of _ hi (by rw [hwb i hi, if_neg hip, if_neg hiq]),
        fsum_zero_of (fun j _ => by simp [SUMatter.e, hip, hiq])]
      simp [SUMatter.f]
  | adj p =>
    have hwb : ∀ b < k, wAt (SUMatter.toHyper k ns (.adj p)) b =
        if b = p then (A (ns b)).adjoint else List.replicate (ns b) 0 :=
      fun b hb => getD_map_range k _ _ hb
    by_cases hip : i = p
    · subst hip
      have hd := dimExcept_one (ns := ns) (SUMatter.toHyper k ns (.adj i))
        (fun b hb h1 => by rw [hwb b hb, if_neg h1])
      have hs : Quiver.fsum k (fun j => SUMatter.e (.adj i) i j * quivN ns j) =
          2 * quivN ns i := by
        rw [fsum_eq_ssum, ssum_single hi]
        · simp [SUMatter.e]
        · intro b _ hbi; simp [SUMatter.e, hbi]
      rw [hs]
      unfold contribAt
      rw [hd, hwb i hi, if_pos rfl, fac_suG ns hi, ind_adjoint_A _ (hns i hi)]
      simp only [mulH, SUMatter.f, quivN, SUMatter.toHyper]
      grind
    · rw [contrib_zero_of _ hi (by rw [hwb i hi, if_neg hip]),
        fsum_zero_of (fun j _ => by simp [SUMatter.e, hip])]
      simp [SUMatter.f]
  | fund p s hf =>
    have hwb : ∀ b < k, wAt (SUMatter.toHyper k ns (.fund p s hf)) b =
        if b = p then fw (ns b) s else List.replicate (ns b) 0 :=
      fun b hb => getD_map_range k _ _ hb
    have hs : Quiver.fsum k (fun j => SUMatter.e (.fund p s hf) i j * quivN ns j) = 0 :=
      fsum_zero_of (fun j _ => by simp [SUMatter.e])
    rw [hs]
    by_cases hip : i = p
    · subst hip
      have hd := dimExcept_one (ns := ns) (SUMatter.toHyper k ns (.fund i s hf))
        (fun b hb h1 => by rw [hwb b hb, if_neg h1])
      unfold contribAt
      rw [hd, hwb i hi, if_pos rfl, fac_suG ns hi, ind_fw _ (hns i hi)]
      simp only [mulH, SUMatter.f, SUMatter.toHyper, if_true]
      cases hf <;> simp <;> grind
    · rw [contrib_zero_of _ hi (by rw [hwb i hi, if_neg hip])]
      simp [SUMatter.f, hip]

/-! ## The bridge -/

/-- **Bridge to the quiver data.** An SU content made of bifundamentals, adjoints and
fundamentals is conformal iff at every node `2 (A N)ᵢ + Fᵢ = 4 Nᵢ` (`Fᵢ` = number of
fundamental half-hypers). -/
theorem su_conformal_iff (hns : ∀ b < k, 1 ≤ ns b) (ms : List SUMatter)
    (hwf : ∀ m ∈ ms, m.WF k) :
    Conformal (suG k ns) (ms.map (SUMatter.toHyper k ns)) ↔
      ∀ i < k, 2 * Quiver.fsum k (fun j => quivA ms i j * quivN ns j) + quivF ms i =
        4 * quivN ns i := by
  have key : ∀ i < k, lsum ((ms.map (SUMatter.toHyper k ns)).map (contribAt (suG k ns) i)) =
      uA (ns i) * (2 * Quiver.fsum k (fun j => quivA ms i j * quivN ns j) + quivF ms i) := by
    intro i hi
    rw [List.map_map]
    have : ∀ m ∈ ms, (contribAt (suG k ns) i ∘ SUMatter.toHyper k ns) m =
        uA (ns i) * (2 * Quiver.fsum k (fun j => m.e i j * quivN ns j) + m.f i) :=
      fun m hm => contrib_toHyper hns m (hwf m hm) hi
    rw [Quiver.lsum_map_congr ms this, lsum_map_mul, Quiver.lsum_map_add, lsum_map_mul]
    congr 2
    unfold quivA
    rw [← Quiver.fsum_lsum]
    congr 1
    apply Quiver.fsum_congr; intro j _
    rw [Quiver.lsum_map_mul_right]
  unfold Conformal targetAt
  rw [suG_length]
  constructor
  · intro H i hi
    have h1 := H i hi
    rw [key i hi, fac_suG ns hi, target_A_uA _ (hns i hi)] at h1
    apply Nat.eq_of_mul_eq_mul_left (uA_pos _ (hns i hi))
    rw [h1, quivN]; grind
  · intro H i hi
    rw [key i hi, fac_suG ns hi, target_A_uA _ (hns i hi), H i hi, quivN]; grind

/-! ## Properties of the extracted quiver -/

theorem quivA_symm (ms : List SUMatter) (i j : Nat) : quivA ms i j = quivA ms j i := by
  unfold quivA
  apply Quiver.lsum_map_congr; intro m _
  cases m with
  | edge p q s t => simp only [SUMatter.e]; by_cases h1 : i = p <;> by_cases h2 : j = q <;>
      by_cases h3 : i = q <;> by_cases h4 : j = p <;> simp_all
  | adj p => simp only [SUMatter.e]; by_cases h1 : i = p <;> by_cases h2 : j = p <;> simp_all
  | fund => rfl

theorem quivA_supported (ms : List SUMatter) (hwf : ∀ m ∈ ms, m.WF k) :
    Quiver.Supported k (quivA ms) := by
  intro i j hij
  unfold quivA at hij
  have : ∃ m ∈ ms, 0 < m.e i j := by
    refine Classical.byContradiction fun hne => ?_
    have : lsum (ms.map fun m => m.e i j) = 0 := by
      rw [Quiver.lsum_map_congr ms (g := fun _ => 0) (fun m hm => by
        show m.e i j = 0; exact Nat.eq_zero_of_not_pos (fun h => hne ⟨m, hm, h⟩)),
        Quiver.lsum_map_zero]
    omega
  obtain ⟨m, hm, hpos⟩ := this
  have hw := hwf m hm
  cases m with
  | edge p q s t =>
    simp only [SUMatter.e] at hpos; split at hpos
    · rename_i h; obtain ⟨_, hp, hq⟩ := hw
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · omega
  | adj p =>
    simp only [SUMatter.e] at hpos; split at hpos
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hw, hw⟩
    · omega
  | fund => simp [SUMatter.e] at hpos

theorem quivA_loop_even (ms : List SUMatter) (hwf : ∀ m ∈ ms, m.WF k) (i : Nat) :
    quivA ms i i % 2 = 0 := by
  unfold quivA
  have : ∀ m ∈ ms, m.e i i = 2 * (if m = .adj i then 1 else 0) := by
    intro m hm
    have hw := hwf m hm
    cases m with
    | edge p q s t =>
      obtain ⟨hpq, _, _⟩ := hw
      simp only [SUMatter.e, reduceCtorEq, if_false]
      split
      · rename_i h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hpq
      · rfl
    | adj p => by_cases h : i = p <;> simp [SUMatter.e, h, eq_comm]
    | fund => simp [SUMatter.e]
  rw [Quiver.lsum_map_congr ms this, lsum_map_mul]
  omega

/-- **Classification of conformal SU quivers** (bifundamentals, adjoints, fundamentals).
A connected conformal content of this kind is a finite ADE quiver (with fundamentals filling
the deficits), or an affine ADE quiver with `N = tδ` and no fundamentals at all. -/
theorem su_quiver_classification (hns : ∀ b < k, 1 ≤ ns b) (ms : List SUMatter)
    (hwf : ∀ m ∈ ms, m.WF k) (hk : 0 < k) (hconn : Quiver.Connected k (quivA ms))
    (hconf : Conformal (suG k ns) (ms.map (SUMatter.toHyper k ns))) :
    (∃ P vs, Quiver.IsFiniteADE P ∧ Quiver.IsoTo k (quivA ms) P vs) ∨
    (∃ P vs, Quiver.IsAffineADE P ∧ Quiver.IsoTo k (quivA ms) P vs ∧
      (∃ t, 0 < t ∧ ∀ a < P.m, quivN ns (vs.getD a 0) = t * P.δ a) ∧
      ∀ i < k, quivF ms i = 0) := by
  have hbal := (su_conformal_iff hns ms hwf).mp hconf
  rcases Quiver.classification_balanced k (quivA ms) (quivN ns) hk (quivA_symm ms)
      (quivA_supported ms hwf) hconn (fun i _ => quivA_loop_even ms hwf i)
      (fun i _ => Nat.succ_pos _)
      (fun i hi => by have := hbal i hi; omega) with h | ⟨P, vs, hP, hiso, hN, hex⟩
  · exact .inl h
  · refine .inr ⟨P, vs, hP, hiso, hN, fun i hi => ?_⟩
    have := hbal i hi; have := hex i hi; omega

end

/-- Non-vacuity: the `Â₁` quiver `SU(3) × SU(3)` with two bifundamentals is conformal. -/
example : Conformal (suG 2 fun _ => 2)
    ([SUMatter.edge 0 1 false false, .edge 0 1 false true].map (SUMatter.toHyper 2 fun _ => 2)) := by
  rw [su_conformal_iff (fun _ _ => by omega) _ (by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [SUMatter.WF])]
  decide

/-- Non-vacuity: `SU(2)` with four fundamental hypers. -/
example : Conformal (suG 1 fun _ => 1)
    ((List.replicate 4 (SUMatter.fund 0 false false)).map (SUMatter.toHyper 1 fun _ => 1)) := by
  rw [su_conformal_iff (fun _ _ => by omega) _ (by
    intro m hm; rw [List.eq_of_mem_replicate hm]; simp [SUMatter.WF])]
  decide

end Semisimple
end N2
