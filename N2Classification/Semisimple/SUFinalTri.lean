import N2Classification.Semisimple.SUFinalLoad
import N2Classification.Quiver.SOUSp

/-!
# All-`SU` contents: components with `SU(2)³` trifundamentals; the isolated `SU(3) × SU(2)`

Everything here is about decomposed data (`ms : List SUDMatter`, `σs : List Spor`) satisfying
the balance `SUBal` of `su_decomp`, connected for `decAdj`.

* `pendant`: an `SU(2)` node incident to a node of rank `N ≥ 3` has no other neighbour
  (its budget `8` is exceeded otherwise).
* **`su2_component`**: if two `SU(2)` nodes are adjacent (a bifundamental, a trifundamental or
  an `adj ⊗ □` of `SU(2) × SU(2)`), every node of the component is `SU(2)`.
* **`su2_family`**: an all-`SU(2)` content: the sporadic hypers are trifundamentals and
  `adj ⊗ □`'s only, and at every node
  `4 · #(bifundamental legs) + F + 8 · #adj + ∑ σ.load = 8`, where a trifundamental leg weighs
  `4` (half-hyper) or `8` (full), and `adj ⊗ □` weighs `8` at its adjoint end, `3` at its
  doublet end ([BT] §3.4: Gaiotto's trivalent graphs, every `SU(2)` has "four flavours").
* **`adj3_isolated`**: a component containing the `adj ⊗ □` of `SU(3) × SU(2)` is exactly that
  half-hyper: two nodes, no other matter ([BT] Table 3, ★).
-/

namespace N2
namespace Semisimple

section
variable {k : Nat} {ns : Nat → Nat}

/-- Decorated load at `i` (units of `ind □ᵢ`). -/
def decL (k : Nat) (ns : Nat → Nat) (ms : List SUDMatter) (i : Nat) : Nat :=
  2 * Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) + quivFD ms i +
    2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i

/-- The balance of decomposed data: at every node, decorated load + sporadic load `= 4 Nᵢ`. -/
def SUBal (k : Nat) (ns : Nat → Nat) (ms : List SUDMatter) (σs : List Spor) : Prop :=
  ∀ i < k, decL k ns ms i + sporL ns σs i = 4 * quivN ns i

theorem mulB_pos (hf : Bool) : 1 ≤ mulB hf := by cases hf <;> decide

theorem lsum_map_le_suf {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) ≤ lsum (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, lsum]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (lsum_map_le_suf (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem quivAD_symm (ms : List SUDMatter) (i j : Nat) : quivAD ms i j = quivAD ms j i := by
  rw [quivAD_eq, quivAD_eq, quivA_symm]

theorem sporAdj_symm (σs : List Spor) (i j : Nat) : sporAdj σs i j = sporAdj σs j i := by
  unfold sporAdj; congr 1; apply List.map_congr_left; intro σ _
  by_cases h1 : i ∈ σ.nodes <;> by_cases h2 : j ∈ σ.nodes <;> simp [h1, h2]

theorem decAdj_symm (ms : List SUDMatter) (σs : List Spor) (i j : Nat) :
    decAdj ms σs i j = decAdj ms σs j i := by
  unfold decAdj; rw [quivAD_symm, sporAdj_symm]

theorem Spor.nodes_lt {σ : Spor} (hσ : σ.WF k ns) {i : Nat} (hi : i ∈ σ.nodes) : i < k := by
  cases σ <;> simp only [Spor.WF, Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hσ hi
    <;> omega

theorem Spor.load_pos {σ : Spor} (hσ : σ.WF k ns) {i : Nat} (hi : i ∈ σ.nodes) :
    0 < σ.load ns i := by
  cases σ with
  | lam3 p hf =>
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
    have := mulB_pos hf
    simp only [Spor.load, if_true]
    rcases hσ.2.1 with e | e | e <;> rw [e] <;> simp [ell3] <;> omega
  | adjF a b hf =>
    have := mulB_pos hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]; split <;> (try split) <;> omega
  | adj3 a b hf =>
    have := mulB_pos hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]; split <;> (try split) <;> omega
  | lamF a b hf =>
    have := mulB_pos hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]
    split
    · exact Nat.mul_pos (Nat.mul_pos (by omega) this) (by omega)
    · split <;> omega
  | tri p q r hf =>
    have := mulB_pos hf
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [Spor.load]; rw [if_pos hi]; omega

theorem Spor.nodes_ne_nil (σ : Spor) : ∃ i, i ∈ σ.nodes := by
  cases σ <;> exact ⟨_, List.mem_cons_self⟩

theorem quivAD_supp {ms : List SUDMatter} (hwf : ∀ m ∈ ms, m.WF k ns) {i j : Nat}
    (h : 0 < quivAD ms i j) : i < k ∧ j < k := by
  rw [quivAD_eq] at h; exact quivA_supported _ (baseOf_wf ms hwf) i j h

theorem sporAdj_pos {σs : List Spor} {i j : Nat} (h : 0 < sporAdj σs i j) :
    ∃ σ ∈ σs, i ∈ σ.nodes ∧ j ∈ σ.nodes := by
  obtain ⟨σ, hσ, hp⟩ := exists_of_lsum_pos _ h
  refine ⟨σ, hσ, ?_⟩
  exact Classical.byContradiction fun hn => by simp [hn] at hp

theorem decAdj_supp {ms : List SUDMatter} {σs : List Spor} (hwf : ∀ m ∈ ms, m.WF k ns)
    (hσ : ∀ σ ∈ σs, σ.WF k ns) {i j : Nat} (h : 0 < decAdj ms σs i j) : i < k ∧ j < k := by
  unfold decAdj at h
  by_cases h1 : 0 < quivAD ms i j
  · exact quivAD_supp hwf h1
  · obtain ⟨σ, hσm, hi, hj⟩ := sporAdj_pos (σs := σs) (i := i) (j := j) (by omega)
    exact ⟨Spor.nodes_lt (hσ σ hσm) hi, Spor.nodes_lt (hσ σ hσm) hj⟩

/-- A set of nodes containing `a`, closed under adjacency, is everything (connectivity). -/
theorem closed_all {A : Nat → Nat → Nat} (hconn : Quiver.Connected k A) {S : Nat → Prop}
    {a : Nat} (ha : a < k) (hS : S a) (hcl : ∀ x y, S x → x ≠ y → 0 < A x y → S y) :
    ∀ x < k, S x := by
  intro x hx
  have hr := hconn a x ha hx
  clear hx
  induction hr with
  | refl => exact hS
  | @step b d _ hbd ih =>
    by_cases e : b = d
    · subst e; exact ih
    · exact hcl b d ih e hbd

theorem lsum_le_of_le_map {α : Type} {f : α → Nat} {l : List α} {x : α} (hx : x ∈ l) :
    f x ≤ lsum (l.map f) := le_lsum_of_mem hx

/-- `6·[y,z ∈ σ] + 3·[y,w ∈ σ] ≤ load at y`, for an `SU(2)` node `y` and `N_z ≥ 3`. -/
theorem spor_pend (σ : Spor) (hσ : σ.WF k ns) {y z w : Nat}
    (hy : ns y = 1) (hz : 2 ≤ ns z) (hzw : z ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    6 * (if y ∈ σ.nodes ∧ z ∈ σ.nodes then 1 else 0) +
      3 * (if y ∈ σ.nodes ∧ w ∈ σ.nodes then 1 else 0) ≤ σ.load ns y := by
  have hm := mulB_pos
  cases σ with
  | lam3 p hf =>
    obtain ⟨_, h5⟩ := hσ
    have : y ≠ p := fun e => by subst e; omega
    simp [Spor.nodes, Spor.load, this]
  | adjF a b hf =>
    obtain ⟨_, _, hab, h1, h2⟩ := hσ
    have hza : z ≠ a := fun e => by subst e; omega
    have hzb : z ≠ b := fun e => by subst e; omega
    have := hm hf
    simp only [Spor.nodes, Spor.load, List.mem_cons, List.not_mem_nil, or_false, hza, hzb,
      or_self, and_false, if_false]
    by_cases e1 : y = a
    · subst e1; simp; split <;> omega
    · by_cases e2 : y = b
      · subst e2; simp [e1]; split <;> omega
      · simp [e1, e2]
  | adj3 a b hf =>
    obtain ⟨_, _, hab, h1, h2⟩ := hσ
    have hya : y ≠ a := fun e => by subst e; omega
    have hzb : z ≠ b := fun e => by subst e; omega
    have := hm hf
    simp only [Spor.nodes, Spor.load, List.mem_cons, List.not_mem_nil, or_false, hya, hzb,
      false_or, or_false, if_false]
    by_cases e2 : y = b
    · subst e2
      by_cases e3 : z = a <;> by_cases e4 : w = a <;> simp [e3, e4, hab, Ne.symm hab, hyw, Ne.symm hyw, hyz, Ne.symm hyz] <;> omega
    · simp [e2]
  | lamF a b hf =>
    obtain ⟨_, _, hab, h1, h2⟩ := hσ
    have hya : y ≠ a := fun e => by subst e; omega
    have := hm hf
    by_cases e2 : y = b
    · subst e2
      have hzb : z ≠ y := fun e => by subst e; omega
      simp only [Spor.nodes, Spor.load, List.mem_cons, List.not_mem_nil, or_false, hya, hzb,
        false_or, or_false, if_false]
      by_cases e3 : z = a <;> by_cases e4 : w = a <;>
        simp [e3, e4, hab, Ne.symm hab, Ne.symm hyw, Ne.symm hyz] <;> omega
    · simp [Spor.nodes, hya, e2]
  | tri p q r hf =>
    obtain ⟨_, _, _, _, _, _, h1, h2, h3⟩ := hσ
    have hzp : z ≠ p := fun e => by subst e; omega
    have hzq : z ≠ q := fun e => by subst e; omega
    have hzr : z ≠ r := fun e => by subst e; omega
    have := hm hf
    simp only [Spor.nodes, Spor.load, List.mem_cons, List.not_mem_nil, or_false, hzp, hzq, hzr,
      or_self, and_false, if_false]
    split <;> split <;> simp_all <;> omega

/-- **Pendant `SU(2)` nodes.** An `SU(2)` node `y` adjacent to a node `z` of rank `N_z ≥ 3`
has no other neighbour. -/
theorem pendant (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs) {y z w : Nat}
    (hy : y < k) (hz : z < k) (hw : w < k) (h1 : ns y = 1) (h2 : 2 ≤ ns z) (hyz : y ≠ z)
    (hyw : y ≠ w) (hdz : 0 < decAdj ms σs y z) (hdw : 0 < decAdj ms σs y w) : w = z := by
  refine Classical.byContradiction fun hzw => ?_
  have E := hbal y hy
  unfold decL at E
  rw [h1] at E
  have hN : quivN ns y = 2 := by unfold quivN; omega
  rw [hN] at E
  have hf2 := Quiver.SOUSp.fsum_two k (fun j => quivAD ms y j * quivN ns j) hz hw (Ne.symm hzw)
  try simp only at hf2
  have hs : 6 * sporAdj σs y z + 3 * sporAdj σs y w ≤ sporL ns σs y := by
    unfold sporAdj sporL
    rw [← lsum_map_mul, ← lsum_map_mul, ← lsum_map_add]
    apply lsum_map_le_suf
    intro σ hσm
    have := spor_pend σ (hσ σ hσm) h1 h2 (Ne.symm hzw) hyz hyw
    simpa using this
  have hNz : quivAD ms y z * quivN ns z ≥ 3 * quivAD ms y z := by
    rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ (by unfold quivN; omega)
  have hNw : quivAD ms y w * quivN ns w ≥ 2 * quivAD ms y w := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by have := hns w hw; unfold quivN; omega)
  unfold decAdj at hdz hdw
  omega

/-- **All-`SU(2)` components.** If two adjacent nodes are `SU(2)`, every node is `SU(2)`. -/
theorem su2_component (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (hconn : Quiver.Connected k (decAdj ms σs)) {y y' : Nat} (hy : y < k) (hy' : y' < k)
    (hyy : y ≠ y') (h1 : ns y = 1) (h1' : ns y' = 1) (hadj : 0 < decAdj ms σs y y') :
    ∀ i < k, ns i = 1 := by
  have := closed_all hconn (S := fun x => ns x = 1 ∧ ∃ u, u < k ∧ u ≠ x ∧ ns u = 1 ∧
      0 < decAdj ms σs x u) hy ⟨h1, y', hy', Ne.symm hyy, h1', hadj⟩ ?_
  · exact fun i hi => (this i hi).1
  intro x d ⟨hx1, u, hu, hux, hu1, hxu⟩ hxd hpos
  have ⟨hxk, hdk⟩ := decAdj_supp hwf hσ hpos
  have hd1 : ns d = 1 := by
    refine Classical.byContradiction fun hne => ?_
    have h2 : 2 ≤ ns d := by have := hns d hdk; omega
    have := pendant hns hσ hbal hxk hdk hu hx1 h2 hxd (Ne.symm hux) hpos hxu
    subst this; exact hne hu1
  exact ⟨hd1, x, hxk, hxd, hx1, by rw [decAdj_symm]; exact hpos⟩

/-- **All-`SU(2)` contents** ([BT] §3.4, generalized quivers / trivalent graphs). If every
node is `SU(2)`, the sporadic hypers are trifundamentals and `adj ⊗ □`'s of `SU(2) × SU(2)`,
there are no `Λ²`, and every node has "four flavours":
`4 · ∑ⱼ Aᵢⱼ + Fᵢ + 8 · syᵢ + ∑_σ σ.load i = 8` (`A` counts bifundamentals, adjoints twice;
`syᵢ` = adjoints written as `S²`; trifundamental legs weigh `4·(1|2)`, `adj ⊗ □` weighs
`8` at the adjoint end and `3` at the doublet end). -/
theorem su2_family {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (h2 : ∀ i < k, ns i = 1) :
    (∀ σ ∈ σs, (∃ p q r hf, σ = .tri p q r hf) ∨ (∃ a b hf, σ = .adjF a b hf)) ∧
    (∀ i < k, quivAs ms i = 0) ∧
    ∀ i < k, 4 * Quiver.fsum k (fun j => quivAD ms i j) + quivFD ms i + 8 * quivSy ms i +
      sporL ns σs i = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσm
    have H := hσ σ hσm
    cases σ with
    | lam3 p hf => obtain ⟨hp, h, _⟩ := H; have := h2 p hp; omega
    | adjF a b hf => exact .inr ⟨a, b, hf, rfl⟩
    | adj3 a b hf => obtain ⟨ha, _, _, h, _⟩ := H; have := h2 a ha; omega
    | lamF a b hf => obtain ⟨ha, _, _, h, _⟩ := H; have := h2 a ha; omega
    | tri p q r hf => exact .inl ⟨p, q, r, hf, rfl⟩
  · intro i hi
    refine Classical.byContradiction fun hne => ?_
    have := quivAs_pos ms hwf (Nat.pos_of_ne_zero hne)
    have := h2 i hi; omega
  · intro i hi
    have E := hbal i hi
    unfold decL at E
    have hc : Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) =
        2 * Quiver.fsum k (fun j => quivAD ms i j) := by
      rw [← Quiver.fsum_mul_left]
      apply Quiver.fsum_congr; intro j hj
      unfold quivN; rw [h2 j hj]; exact Nat.mul_comm _ _
    rw [hc, h2 i hi] at E
    unfold quivN at E; rw [h2 i hi] at E
    omega

/-- Every piece of decorated matter loads each of its nodes. -/
theorem decL_pos {ms : List SUDMatter} (hwf : ∀ m ∈ ms, m.WF k ns)
    {m : SUDMatter} (hm : m ∈ ms) {p : Nat} (hp : p ∈ m.supp) : 0 < decL k ns ms p := by
  have hW := hwf m hm
  unfold decL
  cases m with
  | base m =>
    cases m with
    | edge a b s t =>
      obtain ⟨hab, ha, hb⟩ := hW
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp
      have hq : ∃ q, q < k ∧ (SUDMatter.base (.edge a b s t)).e p q = 1 := by
        rcases hp with rfl | rfl
        · exact ⟨b, hb, by simp [SUDMatter.e, SUMatter.e]⟩
        · exact ⟨a, ha, by simp [SUDMatter.e, SUMatter.e]⟩
      obtain ⟨q, hqk, hq⟩ := hq
      have h1 : (SUDMatter.base (.edge a b s t)).e p q ≤ quivAD ms p q :=
        le_lsum_of_mem (f := fun (m : SUDMatter) => m.e p q) hm
      have h2 := Quiver.Shifted.single_le_fsum k (fun j => quivAD ms p j * quivN ns j) hqk
      try simp only at h2
      have : quivAD ms p q * quivN ns q ≥ 1 := Nat.mul_pos (by omega) (by unfold quivN; omega)
      omega
    | adj a =>
      have ha : a < k := hW
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      have h1 : (SUDMatter.base (.adj p)).e p p ≤ quivAD ms p p :=
        le_lsum_of_mem (f := fun (m : SUDMatter) => m.e p p) hm
      simp [SUDMatter.e, SUMatter.e] at h1
      have h2 := Quiver.Shifted.single_le_fsum k (fun j => quivAD ms p j * quivN ns j) ha
      try simp only at h2
      have : quivAD ms p p * quivN ns p ≥ 1 := Nat.mul_pos (by omega) (by unfold quivN; omega)
      omega
    | fund a s hf =>
      simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      have h1 : (SUDMatter.base (.fund p s hf)).f p ≤ quivFD ms p :=
        le_lsum_of_mem (f := fun (m : SUDMatter) => m.f p) hm
      have : (SUDMatter.base (.fund p s hf)).f p ≥ 1 := by
        simp only [SUDMatter.f, SUMatter.f, if_true]; split <;> omega
      omega
  | asym a s =>
    obtain ⟨_, h3⟩ := hW
    simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    have h1 : (SUDMatter.asym p s).as p ≤ quivAs ms p :=
      le_lsum_of_mem (f := fun (m : SUDMatter) => m.as p) hm
    simp [SUDMatter.as] at h1
    have : 2 * (ns p - 1) * quivAs ms p ≥ 1 := Nat.mul_pos (by omega) (by omega)
    omega
  | sym a s =>
    simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    have h1 : (SUDMatter.sym p s).sy p ≤ quivSy ms p :=
      le_lsum_of_mem (f := fun (m : SUDMatter) => m.sy p) hm
    simp [SUDMatter.sy] at h1
    have : 2 * (ns p + 3) * quivSy ms p ≥ 1 := Nat.mul_pos (by omega) (by omega)
    omega

theorem SUDMatter.supp_ne (m : SUDMatter) : ∃ p, p ∈ m.supp := by
  cases m with
  | base m => cases m <;> exact ⟨_, List.mem_cons_self⟩
  | asym => exact ⟨_, List.mem_cons_self⟩
  | sym => exact ⟨_, List.mem_cons_self⟩

theorem SUDMatter.supp_lt {m : SUDMatter} (hm : m.WF k ns) {p : Nat} (hp : p ∈ m.supp) :
    p < k := by
  cases m with
  | base m =>
    cases m <;> simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      simp only [SUDMatter.WF, SUMatter.WF] at hm <;> omega
  | asym => simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp ▸ hm.1
  | sym => simp only [SUDMatter.supp, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp ▸ hm

/-- With no decorated load at `x`, there are no bifundamentals at `x`. -/
theorem quivAD_zero_of_decL {ms : List SUDMatter} {x : Nat} (h : decL k ns ms x = 0) {j : Nat}
    (hj : j < k) : quivAD ms x j = 0 := by
  unfold decL at h
  have h2 := Quiver.Shifted.single_le_fsum k (fun j => quivAD ms x j * quivN ns j) hj
  try simp only at h2
  refine Classical.byContradiction fun hne => ?_
  have : quivAD ms x j * quivN ns j ≥ 1 := Nat.mul_pos (by omega) (by unfold quivN; omega)
  omega

theorem sporL_perm {σs rest : List Spor} {σ : Spor} (hp : σs.Perm (σ :: rest)) (i : Nat) :
    sporL ns σs i = σ.load ns i + sporL ns rest i := by
  unfold sporL; rw [lsum_perm (hp.map _)]; rfl

/-- Neighbours of a node `x` whose whole load comes from one sporadic hyper `σ`. -/
theorem nbr_sub {ms : List SUDMatter} {σs rest : List Spor} {σ : Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns)
    (hp : σs.Perm (σ :: rest)) {x : Nat} (hD : decL k ns ms x = 0) (hr : sporL ns rest x = 0)
    {y : Nat} (h : 0 < decAdj ms σs x y) : y ∈ σ.nodes := by
  have ⟨_, hyk⟩ := decAdj_supp hwf hσ h
  unfold decAdj at h
  rw [quivAD_zero_of_decL hD hyk] at h
  obtain ⟨σ', hσ', hx, hy⟩ := sporAdj_pos (σs := σs) (i := x) (j := y) (by omega)
  rcases List.mem_cons.mp (hp.mem_iff.mp hσ') with rfl | hrest
  · exact hy
  · exfalso
    have h1 := Spor.load_pos (hσ σ' hσ') hx
    have h2 : σ'.load ns x ≤ sporL ns rest x := le_lsum_of_mem (f := fun σ => σ.load ns x) hrest
    omega

/-- **The isolated `SU(3) × SU(2)` theory** ([BT] Table 3, ★). A component containing the
`adj ⊗ □` of `SU(3) × SU(2)` consists of this half-hyper only. -/
theorem adj3_isolated {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs)
    (hconn : Quiver.Connected k (decAdj ms σs)) {a b : Nat} {hf : Bool}
    (hm : Spor.adj3 a b hf ∈ σs) :
    k = 2 ∧ ms = [] ∧ σs = [.adj3 a b true] := by
  obtain ⟨ha, hb, hab, h2a, h1b⟩ := hσ _ hm
  have hp := List.perm_cons_erase hm
  generalize σs.erase (Spor.adj3 a b hf) = rest at hp
  have Ea := hbal a ha; have Eb := hbal b hb
  rw [sporL_perm hp] at Ea Eb
  simp only [Spor.load, if_true, if_neg (Ne.symm hab)] at Ea Eb
  unfold quivN at Ea Eb; rw [h2a] at Ea; rw [h1b] at Eb
  have hm1 := mulB_pos hf
  have hhf : hf = true := by
    cases hf
    · have : mulB false = 2 := rfl
      rw [this] at Ea; omega
    · rfl
  subst hhf
  simp only [mulB, if_true] at Ea Eb
  have hDa : decL k ns ms a = 0 := by omega
  have hDb : decL k ns ms b = 0 := by omega
  have hra : sporL ns rest a = 0 := by omega
  have hrb : sporL ns rest b = 0 := by omega
  have hall := closed_all hconn (S := fun x => x = a ∨ x = b) ha (.inl rfl) (by
    intro x y hx _ hpos
    have := fun hD hr => nbr_sub (x := x) (y := y) hwf hσ hp hD hr hpos
    rcases hx with rfl | rfl
    · simpa [Spor.nodes] using this hDa hra
    · simpa [Spor.nodes] using this hDb hrb)
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.le_antisymm ?_ (by omega)
    refine Classical.byContradiction fun h3 => ?_
    have := hall 0 (by omega); have := hall 1 (by omega); have := hall 2 (by omega); omega
  · refine List.eq_nil_iff_forall_not_mem.mpr fun m hmm => ?_
    obtain ⟨p, hpm⟩ := m.supp_ne
    have hpos := decL_pos hwf hmm hpm
    rcases hall p (SUDMatter.supp_lt (hwf m hmm) hpm) with rfl | rfl <;> omega
  · have hr : rest = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun σ' hσ' => ?_
      obtain ⟨x, hx⟩ := σ'.nodes_ne_nil
      have hσ'w := hσ σ' (hp.mem_iff.mpr (List.mem_cons_of_mem _ hσ'))
      have h1 := Spor.load_pos hσ'w hx
      have h2 : σ'.load ns x ≤ sporL ns rest x := le_lsum_of_mem (f := fun σ => σ.load ns x) hσ'
      rcases hall x (Spor.nodes_lt hσ'w hx) with rfl | rfl <;> omega
    rw [hr] at hp
    exact List.perm_singleton.mp hp

end

end Semisimple
end N2
