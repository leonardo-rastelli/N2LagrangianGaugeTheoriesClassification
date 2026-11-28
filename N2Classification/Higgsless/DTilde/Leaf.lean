import N2Classification.Higgsless.DTilde.PlaceSk
import N2Classification.Higgsless.DTilde.VarData
import N2Classification.Higgsless.Cover.FinReg

/-!
# Leaf-type mixed `SO(7)`: the `D̃` case analysis (`dlf_`)

`dlf_leafmix_witness`: a flavor-free `D4Uniform` realisation of a `D̃_{M+4}` skeleton (`M ≥ 1`)
with a mixed `SO(7)` node, all of whose `8_s` edges go to leaves (`dlf_LeafMix`, the predicate
`dtl_LeafMix` of `Targets/HiggslessDtilde.lean`), has a Higgs witness — every rank, every length.

* A mixed `SO(7)` sends its `8_s` edges to leaves, so it is an end `0` or `M`, its path edge is
  a `7`, and at least one of its leaves is an `8_s` (end configuration `1`: both leaves `8_s`,
  `2`/`3`: one).  Every other node plays one role on all its edges (`dlf_single`).
* Types alternate along the edges (`dtT b0 M`), and mixed ends are `SO`-type.
* `dlf_DVar_all` gives a split witness with exactly these mixed ends and spinor leaves, placed
  by `dlf_place`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver TreeCtx

/-- Number of edges at a node (as `dtl_deg`). -/
def dlf_deg (s : Skeleton) (v : Nat) : Nat := (s.edges.filter fun e => e.a == v || e.b == v).length

/-- **Leaf-type mixed `SO(7)`s** (as `dtl_LeafMix`). -/
def dlf_LeafMix (s : Skeleton) : Prop :=
  ∀ x k k', k < s.edges.length → k' < s.edges.length →
    ((s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x) →
    ((s.edges.getD k' dE).a = x ∨ (s.edges.getD k' dE).b = x) → kindAt s x = .fac (.B 3) →
    ade_crep x (s.edges.getD k dE) = .S → ade_crep x (s.edges.getD k' dE) ≠ .S →
    dlf_deg s (ade_oend x (s.edges.getD k dE)) = 1

theorem dlf_filter_one {α : Type} (p : α → Bool) :
    ∀ (l : List α) (j : Nat) (d : α), j < l.length → p (l.getD j d) = true →
      1 ≤ (l.filter p).length
  | [], _, _, h, _ => absurd h (by simp)
  | y :: l, 0, d, _, hp => by
    simp only [List.getD_cons_zero] at hp; simp [List.filter_cons, hp]
  | y :: l, j + 1, d, hj, hp => by
    simp only [List.getD_cons_succ] at hp
    have := dlf_filter_one p l j d (by simp at hj; omega) hp
    rw [List.filter_cons]; split <;> simp <;> omega

theorem dlf_filter_two {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i j : Nat) (d : α), i < j → j < l.length → p (l.getD i d) = true →
      p (l.getD j d) = true → 2 ≤ (l.filter p).length
  | [], _, _, _, _, h, _, _ => absurd h (by simp)
  | y :: l, 0, j + 1, d, _, hj, hi, hp => by
    simp only [List.getD_cons_zero] at hi
    simp only [List.getD_cons_succ] at hp
    have := dlf_filter_one p l j d (by simp at hj; omega) hp
    simp [List.filter_cons, hi]; omega
  | _ :: _, _, 0, _, h, _, _, _ => absurd h (by omega)
  | y :: l, i + 1, j + 1, d, hij, hj, hi, hp => by
    simp only [List.getD_cons_succ] at hi hp
    have := dlf_filter_two p l i j d (by omega) (by simp at hj; omega) hi hp
    rw [List.filter_cons]; split <;> simp <;> omega

theorem dlf_deg_two {s : Skeleton} {x k k' : Nat} (hk : k < s.edges.length)
    (hk' : k' < s.edges.length) (hne : k ≠ k')
    (h1 : (s.edges.getD k dE).a = x ∨ (s.edges.getD k dE).b = x)
    (h2 : (s.edges.getD k' dE).a = x ∨ (s.edges.getD k' dE).b = x) : 2 ≤ dlf_deg s x := by
  unfold dlf_deg
  have p1 : ((s.edges.getD k dE).a == x || (s.edges.getD k dE).b == x) = true := by
    rcases h1 with h | h <;> simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or]
  have p2 : ((s.edges.getD k' dE).a == x || (s.edges.getD k' dE).b == x) = true := by
    rcases h2 with h | h <;> simp only [h, beq_self_eq_true, Bool.or_true, Bool.true_or]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact dlf_filter_two (fun e => e.a == x || e.b == x) s.edges k k' dE h hk' p1 p2
  · exact dlf_filter_two (fun e => e.a == x || e.b == x) s.edges k' k dE h hk p2 p1

/-- The configuration of an end `x` (leaf edges `l1, l2`, path edge `p`). -/
noncomputable def dlf_cfg {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M)) (x l1 l2 p : Nat) :
    Nat := by
  classical
  exact if C.K x = .fac (.B 3) ∧ ¬ (C.Rp l1 x = C.Rp p x ∧ C.Rp l2 x = C.Rp p x) then
    (if C.Rp l1 x = .S then (if C.Rp l2 x = .S then 1 else 2) else 3) else 0

section Ana
variable {s : Skeleton} {M : Nat} (C : TreeCtx s (dtilde M))
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hM : 1 ≤ M)
include D hfs hff hb hM

/-- At an `SO(7)` node every edge is a `7` or an `8_s`. -/
theorem dlf_B3_rep {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hB : C.K a = .fac (.B 3)) : C.Rp e a = .S ∨ C.Rp e a = .V := by
  obtain ⟨ρ, r, -⟩ := dt_role C D hfs hff hb hM he h
  rw [hB] at r
  rcases ade_roleOf_inv r with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨n, h1, -⟩ | ⟨h1, -⟩ | ⟨n, h1, -⟩ |
    ⟨-, h2, -⟩ | ⟨n, -, h2, -⟩ | ⟨n, h1, -⟩ | ⟨h1, -⟩ <;> first | cases h1 | simp [h2]

theorem dlf_B3_role {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (hB : C.K a = .fac (.B 3)) :
    roleOf (C.K a) (C.Rp e a) = some (if C.Rp e a = .S then .so7S else .soV 7) := by
  rcases dlf_B3_rep C D hfs hff hb hM he h hB with h1 | h1 <;> rw [h1, hB] <;> rfl

/-- A path vertex has two distinct skeleton edges. -/
theorem dlf_deg_path {a : Nat} (ha : a ≤ M) (hf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true) :
    2 ≤ dlf_deg s (C.vx a) := by
  have L := fun {x : Nat} (hx : x < M + 4) => dt_lt (M := M) hx
  have two : ∀ e e' b b', e < M + 4 → e' < M + 4 → e ≠ e' → C.Ends e a b → C.Ends e' a b' →
      2 ≤ dlf_deg s (C.vx a) := by
    intro e e' b b' he he' hne h h'
    exact dlf_deg_two (C.ks_lt e (L he)) (C.ks_lt e' (L he')) (fun hk => hne (C.ks_inj e (L he) e' (L he') hk))
      (Ends.inc C (L he) h) (Ends.inc C (L he') h')
  by_cases h0 : a = 0
  · subst h0; exact two 0 4 _ _ (by omega) (by omega) (by omega) (dt_E0 C hM).1 (dt_E0 C hM).2.2
  · by_cases hMa : a = M
    · subst hMa; exact two 2 (a + 3) _ _ (by omega) (by omega) (by omega) (dt_EM C hM).1 (dt_EM C hM).2.2
    · exact two (a + 3) (a + 4) _ _ (by omega) (by omega) (by omega)
        (dt_EMid C (by omega) (by omega)).1 (dt_EMid C (by omega) (by omega)).2

/-- **An `8_s` edge at a mixed `SO(7)` goes to a leaf.** -/
theorem dlf_S_leaf (hL : dlf_LeafMix s) (hf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true)
    {e e' a b b' : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') (hB : C.K a = .fac (.B 3))
    (hS : C.Rp e a = .S) (hS' : C.Rp e' a ≠ .S) : M < b := by
  have := hL (C.vx a) (C.ks e) (C.ks e') (C.ks_lt e he) (C.ks_lt e' he') (Ends.inc C he h)
    (Ends.inc C he' h') hB hS hS'
  have ho : ade_oend (C.vx a) (s.edges.getD (C.ks e) dE) = C.vx b := Ends.oend C he h
  rw [ho] at this
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  by_cases hb' : b ≤ M
  · have := dlf_deg_path C D hfs hff hb hM hb' hf; omega
  · omega

/-- The edges at a vertex and their other ends. -/
theorem dlf_inc {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    (a = 0 ∧ ((e = 0 ∧ b = M + 1) ∨ (e = 1 ∧ b = M + 2) ∨ (e = 4 ∧ b = 1))) ∨
    (a = M ∧ ((e = 2 ∧ b = M + 3) ∨ (e = 3 ∧ b = M + 4) ∨ (e = M + 3 ∧ b = M - 1))) ∨
    (0 < a ∧ a < M ∧ ((e = a + 3 ∧ b = a - 1) ∨ (e = a + 4 ∧ b = a + 1))) ∨
    (M < a ∧ e = a - M - 1 ∧ e < 4) := by
  rw [dt_len] at he
  rcases dt_ends he h with ⟨h4, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨h4, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · right; right; right; exact ⟨by omega, by omega, h4⟩
  · unfold dtEnd; split
    · left; refine ⟨rfl, ?_⟩; omega
    · right; left; refine ⟨rfl, ?_⟩; omega
  · by_cases h0 : e - 4 = 0
    · left; refine ⟨h0, ?_⟩; omega
    · right; right; left; refine ⟨by omega, by omega, ?_⟩; omega
  · by_cases hM' : e - 3 = M
    · right; left; refine ⟨hM', ?_⟩; omega
    · right; right; left; refine ⟨by omega, by omega, ?_⟩; omega

/-- **The end configuration** (`x = 0`: leaves `0, 1`, path `4`; `x = M`: leaves `2, 3`,
path `M + 3`). -/
theorem dlf_cfg_spec (hL : dlf_LeafMix s) (hf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true)
    {x l1 l2 p : Nat} (hx : x = 0 ∧ l1 = 0 ∧ l2 = 1 ∧ p = 4 ∨ x = M ∧ l1 = 2 ∧ l2 = 3 ∧ p = M + 3) :
    dlf_cfg C x l1 l2 p ≤ 3 ∧
    (dlf_cfg C x l1 l2 p = 0 → C.K x = .fac (.B 3) →
      C.Rp l1 x = C.Rp p x ∧ C.Rp l2 x = C.Rp p x) ∧
    (dlf_cfg C x l1 l2 p ≠ 0 → C.K x = .fac (.B 3) ∧ C.Rp p x = .V ∧
      (C.Rp l1 x = .S ↔ (dlf_cfg C x l1 l2 p = 1 ∨ dlf_cfg C x l1 l2 p = 2)) ∧
      (C.Rp l1 x = .V ↔ ¬ (dlf_cfg C x l1 l2 p = 1 ∨ dlf_cfg C x l1 l2 p = 2)) ∧
      (C.Rp l2 x = .S ↔ (dlf_cfg C x l1 l2 p = 1 ∨ dlf_cfg C x l1 l2 p = 3)) ∧
      (C.Rp l2 x = .V ↔ ¬ (dlf_cfg C x l1 l2 p = 1 ∨ dlf_cfg C x l1 l2 p = 3))) := by
  have L := fun {y : Nat} (hy : y < M + 4) => dt_lt (M := M) hy
  -- the three edges at `x` and the path neighbour
  obtain ⟨q, E1, E2, Ep, hq⟩ : ∃ q, C.Ends l1 x (M + 1 + l1) ∧ C.Ends l2 x (M + 1 + l2) ∧
      C.Ends p x q ∧ q ≤ M := by
    rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨a1, a2, a3⟩ := dt_E0 C hM; exact ⟨1, a1, a2, a3, hM⟩
    · obtain ⟨a1, a2, a3⟩ := dt_EM C hM; exact ⟨x - 1, a1, a2, a3, by omega⟩
  have hl1 : l1 < M + 4 := by rcases hx with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
  have hl2 : l2 < M + 4 := by rcases hx with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> omega
  have hp : p < M + 4 := by rcases hx with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> omega
  classical
  unfold dlf_cfg
  by_cases hc : C.K x = .fac (.B 3) ∧ ¬ (C.Rp l1 x = C.Rp p x ∧ C.Rp l2 x = C.Rp p x)
  · rw [if_pos hc]
    obtain ⟨hB, hne⟩ := hc
    have r1 := dlf_B3_rep C D hfs hff hb hM (L hl1) E1 hB
    have r2 := dlf_B3_rep C D hfs hff hb hM (L hl2) E2 hB
    have rp := dlf_B3_rep C D hfs hff hb hM (L hp) Ep hB
    -- the path edge is a `7`
    have hpV : C.Rp p x = .V := by
      rcases rp with h | h
      · exfalso
        have : ∃ l b', l < M + 4 ∧ C.Ends l x b' ∧ C.Rp l x ≠ .S :=
          if h1 : C.Rp l1 x = .S then
            ⟨l2, _, hl2, E2, fun h2 => hne ⟨by rw [h1, h], by rw [h2, h]⟩⟩
          else ⟨l1, _, hl1, E1, h1⟩
        obtain ⟨l, b', hl, El, hlS⟩ := this
        have := dlf_S_leaf C D hfs hff hb hM hL hf (L hp) Ep (L hl) El hB h hlS
        omega
      · exact h
    have neq : ∀ r : Rep, r = .S ∨ r = .V → (r = .V ↔ ¬ r = .S) := by
      intro r hr; rcases hr with rfl | rfl <;> simp
    refine ⟨by split <;> (try split) <;> omega, fun h => absurd h (by split <;> (try split) <;> omega),
      fun _ => ⟨hB, hpV, ?_, ?_, ?_, ?_⟩⟩
    · by_cases h1 : C.Rp l1 x = .S
      · simp only [h1, if_true]; split <;> simp
      · simp only [h1, if_false]; simp
    · rw [neq _ r1]
      by_cases h1 : C.Rp l1 x = .S
      · simp only [h1, if_true]; split <;> simp
      · simp only [h1, if_false]; simp
    · by_cases h1 : C.Rp l1 x = .S
      · simp only [h1, if_true]
        by_cases h2 : C.Rp l2 x = .S
        · simp [h2]
        · simp [h2]
      · simp only [h1, if_false]
        have : C.Rp l2 x = .S := by
          rcases r2 with h2 | h2
          · exact h2
          · exfalso; apply hne
            rcases r1 with h1' | h1'
            · exact absurd h1' h1
            · exact ⟨by rw [h1', hpV], by rw [h2, hpV]⟩
        simp [this]
    · rw [neq _ r2]
      by_cases h1 : C.Rp l1 x = .S
      · simp only [h1, if_true]
        by_cases h2 : C.Rp l2 x = .S
        · simp [h2]
        · simp [h2]
      · simp only [h1, if_false]
        have : C.Rp l2 x = .S := by
          rcases r2 with h2 | h2
          · exact h2
          · exfalso; apply hne
            rcases r1 with h1' | h1'
            · exact absurd h1' h1
            · exact ⟨by rw [h1', hpV], by rw [h2, hpV]⟩
        simp [this]
  · simp only [hc, if_false]
    refine ⟨by omega, fun _ hB => ?_, fun h => absurd rfl h⟩
    by_cases h' : C.Rp l1 x = C.Rp p x ∧ C.Rp l2 x = C.Rp p x
    · exact h'
    · exact absurd ⟨hB, h'⟩ hc

/-- **No mixing away from the mixed ends**: at an `SO(7)` vertex that is not a mixed end, all
edges carry the same irrep. -/
theorem dlf_nomix (hL : dlf_LeafMix s) (hf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true)
    {e e' a b b' : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b') (hB : C.K a = .fac (.B 3))
    (h0 : a = 0 → dlf_cfg C 0 0 1 4 = 0) (hMa : a = M → dlf_cfg C M 2 3 (M + 3) = 0) :
    C.Rp e a = C.Rp e' a := by
  have L := fun {y : Nat} (hy : y < M + 4) => dt_lt (M := M) hy
  -- two edges at `a` with different irreps: one is `S`, so its other end is a leaf
  have key : ∀ {x y bx by'}, x < M + 4 → y < M + 4 → C.Ends x a bx → C.Ends y a by' →
      C.Rp x a = .S → C.Rp y a ≠ .S → M < bx := by
    intro x y bx by' hx hy Ex Ey hS hS'
    exact dlf_S_leaf C D hfs hff hb hM hL hf (L hx) Ex (L hy) Ey hB hS hS'
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  rw [dt_len] at he he'
  rcases dlf_inc C D hfs hff hb hM (L he) h with ⟨rfl, -⟩ | ⟨haM', -⟩ | ⟨ha0, haM, -⟩ | ⟨hMa', hea, -⟩
  · -- `a = 0`, configuration `0`
    have c := (dlf_cfg_spec C D hfs hff hb hM hL hf (Or.inl ⟨rfl, rfl, rfl, rfl⟩)).2.1 (h0 rfl) hB
    have all : ∀ {x bx}, x < M + 4 → C.Ends x 0 bx → C.Rp x 0 = C.Rp 4 0 := by
      intro x bx hx Ex
      rcases dlf_inc C D hfs hff hb hM (L hx) Ex with ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ | ⟨h0', -⟩ |
        ⟨h0', -⟩ | ⟨h0', -⟩
      · exact c.1
      · exact c.2
      · rfl
      · omega
      · omega
      · omega
    rw [all he h, all he' h']
  · -- `a = M`
    have hMa'' := haM'.symm
    subst hMa''
    have c := (dlf_cfg_spec C D hfs hff hb hM hL hf (Or.inr ⟨rfl, rfl, rfl, rfl⟩)).2.1 (hMa rfl) hB
    have all : ∀ {x bx}, x < M + 4 → C.Ends x M bx → C.Rp x M = C.Rp (M + 3) M := by
      intro x bx hx Ex
      rcases dlf_inc C D hfs hff hb hM (L hx) Ex with ⟨h0', -⟩ | ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ |
        ⟨-, h0', -⟩ | ⟨h0', -⟩
      · omega
      · exact c.1
      · exact c.2
      · rfl
      · omega
      · omega
    rw [all he h, all he' h']
  · -- interior: both edges go to path vertices
    have r := fun {x bx} (hx : x < M + 4) (Ex : C.Ends x a bx) =>
      dlf_B3_rep C D hfs hff hb hM (L hx) Ex hB
    have bnd : ∀ {x bx}, x < M + 4 → C.Ends x a bx → bx ≤ M := by
      intro x bx hx Ex
      rcases dlf_inc C D hfs hff hb hM (L hx) Ex with ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨-, -, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ |
        ⟨h0', -⟩ <;> omega
    rcases r he h with h1 | h1 <;> rcases r he' h' with h2 | h2
    · rw [h1, h2]
    · have := key he he' h h' h1 (by rw [h2]; simp); have := bnd he h; omega
    · have := key he' he h' h h2 (by rw [h1]; simp); have := bnd he' h'; omega
    · rw [h1, h2]
  · -- a leaf: one edge
    rcases dlf_inc C D hfs hff hb hM (L he') h' with ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨-, h0', -⟩ | ⟨-, he'', -⟩
    · omega
    · omega
    · omega
    · rw [hea, he'']

/-- **A single role** at a vertex where the `SO(7)` irreps agree. -/
theorem dlf_single {e a b e' b' : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b)
    (he' : e' < (dtilde M).edges.length) (h' : C.Ends e' a b')
    (hB3 : C.K a = .fac (.B 3) → C.Rp e a = C.Rp e' a) :
    roleOf (C.K a) (C.Rp e a) = roleOf (C.K a) (C.Rp e' a) := by
  obtain ⟨ρ, r, s1, -⟩ := dt_role C D hfs hff hb hM he h
  obtain ⟨ρ', r', s1', -⟩ := dt_role C D hfs hff hb hM he' h'
  by_cases hA : C.K a = .fac (.A 1)
  · have f1 : C.Rp e a = .F := by
      have := r; rw [hA] at this
      rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 (dt_no_adj C D hfs hff hb hM he h hA)
    have f2 : C.Rp e' a = .F := by
      have := r'; rw [hA] at this
      rcases ade_A1_roles this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd h1 (dt_no_adj C D hfs hff hb hM he' h' hA)
    rw [f1, f2]
  by_cases hC : C.K a = .fac (.C 2)
  · rw [dt_C2_single C D hfs hff hb hM he h he' h' hC]
  by_cases hB : C.K a = .fac (.B 3)
  · rw [hB3 hB]
  · rw [r, r', ade_role_det r s1 hA hC hB, ade_role_det r' s1' hA hC hB]

/-- The type of an edge end is the type of its vertex. -/
theorem dlf_so_const {e a b : Nat} (he : e < (dtilde M).edges.length) (h : C.Ends e a b) :
    ∃ ρ, roleOf (C.K a) (C.Rp e a) = some ρ ∧ roleSO ρ = roleSO (dtRho C a) := by
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨hfe, b', hb'⟩ := dt_fe C hM hl.1
  obtain ⟨ρ, r, -⟩ := dt_role C D hfs hff hb hM he h
  obtain ⟨ρ', r', -⟩ := dt_role C D hfs hff hb hM hfe hb'
  have hd : dtRho C a = ρ' := by unfold dtRho; rw [r']; rfl
  refine ⟨ρ, r, ?_⟩
  rw [hd]
  by_cases hB : C.K a = .fac (.B 3)
  · have b1 := dlf_B3_role C D hfs hff hb hM he h hB
    have b2 := dlf_B3_role C D hfs hff hb hM hfe hb' hB
    rw [r] at b1; rw [r'] at b2
    cases b1; cases b2
    split <;> split <;> rfl
  · have := dlf_single C D hfs hff hb hM he h hfe hb' (fun h' => absurd h' hB)
    rw [r, r'] at this; cases this; rfl

theorem dlf_alt {e : Nat} (he : e < (dtilde M).edges.length) :
    roleSO (dtRho C (pE (dtilde M) e).1) = !roleSO (dtRho C (pE (dtilde M) e).2) := by
  have h : C.Ends e (pE (dtilde M) e).1 (pE (dtilde M) e).2 := Or.inl ⟨rfl, rfl⟩
  have hl := Ends.lt C he h
  rw [dt_m] at hl
  obtain ⟨-, -, F3⟩ := C.view D hfs hff he h
  obtain ⟨ρ, σ, r1, r2, -, -, so, -⟩ :=
    F3 (dt_no_so4 C D hfs hff hb hM hl.1) (dt_no_so4 C D hfs hff hb hM hl.2)
  obtain ⟨ρ', r1', s1⟩ := dlf_so_const C D hfs hff hb hM he h
  obtain ⟨σ', r2', s2⟩ := dlf_so_const C D hfs hff hb hM he (Or.inr ⟨rfl, rfl⟩ : C.Ends e _ _)
  rw [r1] at r1'; cases r1'
  rw [r2] at r2'; cases r2'
  rw [← s1, ← s2, so]; cases roleSO ρ <;> rfl

theorem dlf_types : ∀ a < M + 5, roleSO (dtRho C a) = dtT (roleSO (dtRho C 0)) M a := by
  generalize hb0 : roleSO (dtRho C 0) = b0
  have hpath : ∀ i ≤ M, roleSO (dtRho C i) = dtT b0 M i := by
    intro i hi
    induction i with
    | zero => rw [dtT_path (by omega)]; simp [hb0]
    | succ i ih =>
      have a := dlf_alt C D hfs hff hb hM (dt_lt (M := M) (e := 4 + i) (by omega))
      rw [dt_pE_path M (by omega)] at a
      simp only at a
      rw [ih (by omega), dtT_path (by omega)] at a
      rw [dtT_path hi]
      revert a
      generalize roleSO (dtRho C (i + 1)) = x
      by_cases hp : i % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
        cases b0 <;> cases x <;> decide
      · rw [if_neg hp, if_pos (by omega)]
        cases b0 <;> cases x <;> decide
  have hleaf : ∀ j < 4, roleSO (dtRho C (M + 1 + j)) = dtT b0 M (M + 1 + j) := by
    intro j hj
    have a := dlf_alt C D hfs hff hb hM (dt_lt (M := M) (e := j) (by omega))
    rw [dt_pE_leaf M hj] at a
    simp only at a
    by_cases hj2 : j < 2
    · have h0 : (if j < 2 then 0 else M) = 0 := if_pos hj2
      rw [h0] at a
      rw [a, hpath 0 (by omega), dtT_path (by omega), dtT_l0 (by omega) (by omega)]
      simp
    · have h0 : (if j < 2 then 0 else M) = M := if_neg hj2
      rw [h0] at a
      rw [a, hpath M (Nat.le_refl M), dtT_path (Nat.le_refl M), dtT_lM (by omega)]
      by_cases hM2 : M % 2 = 0
      · rw [if_pos hM2, if_pos hM2]
      · rw [if_neg hM2, if_neg hM2]; simp
  intro a ha
  by_cases hp : a ≤ M
  · exact hpath a hp
  · have := hleaf (a - M - 1) (by omega)
    rwa [show M + 1 + (a - M - 1) = a by omega] at this

end Ana

/-- **Leaf-type mixed `SO(7)` on `D̃_{M+4}`, `M ≥ 1`: a Higgs witness**, every rank and length. -/
theorem dlf_leafmix_witness {s : Skeleton} {M : Nat} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hb : budgetOK s = true) (hf : ffB s = true) (hS : EffShape s (dtilde M)) (hM : 1 ≤ M)
    (hR : Realizes s fs c) (hB : ¬ ade_NoMixB3 s) (hL : dlf_LeafMix s) :
    HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  obtain ⟨vs, hiso⟩ := hS
  have hsimp := tree_simple (P := dtilde M) (Or.inr (Or.inl ⟨M, rfl⟩))
  obtain ⟨C, -⟩ := treeCtx_of hiso hf hsimp.1 hsimp.2 (by
      intro e he
      rw [dt_m]
      simp only [dtilde, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl | rfl) | h
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · unfold chainEdges at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp at hi; exact ⟨by omega, by omega⟩)
  have hhalf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true := C.half
  have hsurj := C.fin_surj D.ends hsimp.1 hsimp.2
  have L := fun {y : Nat} (hy : y < M + 4) => dt_lt (M := M) hy
  generalize hc0 : dlf_cfg C 0 0 1 4 = c0
  generalize hcM : dlf_cfg C M 2 3 (M + 3) = cM
  have S0 := dlf_cfg_spec C D hfs hff hb hM hL hhalf (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have SM := dlf_cfg_spec C D hfs hff hb hM hL hhalf (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  rw [hc0] at S0; rw [hcM] at SM
  generalize hb0 : roleSO (dtRho C 0) = b0
  have hT := dlf_types C D hfs hff hb hM
  rw [hb0] at hT
  -- mixed vertices
  have hmx : ∀ a, dmx M c0 cM a = true ↔ (a = 0 ∧ c0 ≠ 0) ∨ (a = M ∧ cM ≠ 0) := by
    intro a; unfold dmx; simp
  -- a mixed end is an `SO(7)` of type `SO`
  have hmxT : ∀ a < M + 5, dmx M c0 cM a = true → dtT b0 M a = true ∧ C.K a = .fac (.B 3) := by
    intro a ha h
    have hB3 : C.K a = .fac (.B 3) := by
      rcases (hmx a).mp h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact (S0.2.2 h').1
      · exact (SM.2.2 h').1
    refine ⟨?_, hB3⟩
    rw [← hT a ha]
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM (a := a) ha
    have := dlf_B3_role C D hfs hff hb hM hfe hb' hB3
    unfold dtRho; rw [this]; simp only [Option.getD_some]
    split <;> rfl
  -- `D̃` has a mixed end
  have hne : c0 ≠ 0 ∨ cM ≠ 0 := by
    rcases Nat.eq_zero_or_pos c0 with h0 | h0
    · rcases Nat.eq_zero_or_pos cM with h1 | h1
      · exfalso; apply hB
        intro x k k' hk hk' hx hx' hBx
        obtain ⟨e, he, rfl⟩ := hsurj k hk
        obtain ⟨e', he', rfl⟩ := hsurj k' hk'
        -- `x` is a pattern vertex at both edges
        have endv : ∀ {e}, e < (dtilde M).edges.length →
            ((s.edges.getD (C.ks e) dE).a = x ∨ (s.edges.getD (C.ks e) dE).b = x) →
            ∃ a b, x = C.vx a ∧ C.Ends e a b := by
          intro e he hx
          have hr := C.rng e he
          rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (change (C.sE e).a = x ∨ (C.sE e).b = x at hx) <;> rcases hx with hx | hx
          · exact ⟨_, _, by rw [← hx, h1], Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, _, by rw [← hx, h2], Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, _, by rw [← hx, h1], Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, _, by rw [← hx, h2], Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨a, b, rfl, h⟩ := endv he hx
        obtain ⟨a', b', hxa, h'⟩ := endv he' hx'
        have hl := Ends.lt C he h
        have hl' := Ends.lt C he' h'
        have : a' = a := C.vx_inj hl'.1 hl.1 hxa.symm
        subst this
        exact dlf_nomix C D hfs hff hb hM hL hhalf he h he' h' hBx
          (fun h => by subst h; rw [hc0]; omega) (fun h => by subst h; rw [hcM]; omega)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  obtain ⟨Γ, std, prs, N, φ, ψ, cp, H, ⟨W⟩⟩ := dlf_DVar_all hM S0.1 SM.1 hne
    (fun h => (hmxT 0 (by omega) ((hmx 0).mpr (Or.inl ⟨rfl, h⟩))).1)
    (fun h => (hmxT M (by omega) ((hmx M).mpr (Or.inr ⟨rfl, h⟩))).1)
  refine dlf_place C hfs hff hU hR H W (dtRho C) (fun a ha => dt_no_so4 C D hfs hff hb hM ha)
    hmxT ?_ ?_ ?_
  · -- non-mixed vertices: one role
    intro e he a b h hm
    have hl := Ends.lt C (L he) h
    rw [dt_m] at hl
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM hl.1
    obtain ⟨ρ', r', -⟩ := dt_role C D hfs hff hb hM hfe hb'
    have hd : dtRho C a = ρ' := by unfold dtRho; rw [r']; rfl
    rw [hd, ← r']
    refine dlf_single C D hfs hff hb hM (L he) h hfe hb' (fun hB3 => ?_)
    have hm' : ¬ ((a = 0 ∧ c0 ≠ 0) ∨ (a = M ∧ cM ≠ 0)) := fun h' => by
      rw [(hmx a).mpr h'] at hm; cases hm
    exact dlf_nomix C D hfs hff hb hM hL hhalf (L he) h hfe hb' hB3
      (fun h0 => by rw [hc0]; by_cases hz : c0 = 0
                    · exact hz
                    · exact absurd (Or.inl ⟨h0, hz⟩) hm')
      (fun h0 => by rw [hcM]; by_cases hz : cM = 0
                    · exact hz
                    · exact absurd (Or.inr ⟨h0, hz⟩) hm')
  · -- mixed ends
    intro e he a b h hm
    have hB3 := (hmxT a (by have := Ends.lt C (L he) h; rw [dt_m] at this; omega) hm).2
    rw [dlf_B3_role C D hfs hff hb hM (L he) h hB3]
    congr 1
    rcases (hmx a).mp hm with ⟨rfl, hc⟩ | ⟨haM, hc⟩
    · obtain ⟨-, hpV, s1, -, s2, -⟩ := S0.2.2 hc
      rcases dlf_inc C D hfs hff hb hM (L he) h with ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ |
        ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · have : dsp c0 cM 0 = (c0 == 1 || c0 == 2) := by unfold dsp; simp
        rw [this]
        by_cases h1 : c0 = 1 ∨ c0 = 2
        · rw [if_pos (s1.mpr h1)]; rcases h1 with h1 | h1 <;> simp [h1]
        · rw [if_neg (fun h' => h1 (s1.mp h'))]
          have : (c0 == 1 || c0 == 2) = false := by simp; omega
          rw [this]; rfl
      · have : dsp c0 cM 1 = (c0 == 1 || c0 == 3) := by unfold dsp; simp
        rw [this]
        by_cases h1 : c0 = 1 ∨ c0 = 3
        · rw [if_pos (s2.mpr h1)]; rcases h1 with h1 | h1 <;> simp [h1]
        · rw [if_neg (fun h' => h1 (s2.mp h'))]
          have : (c0 == 1 || c0 == 3) = false := by simp; omega
          rw [this]; rfl
      · rw [hpV, dsp_ge4 (by omega)]; rfl
      · omega
      · omega
      · omega
    · have haM' := haM.symm
      subst haM'
      obtain ⟨-, hpV, s1, -, s2, -⟩ := SM.2.2 hc
      rcases dlf_inc C D hfs hff hb hM (L he) h with ⟨h0, -⟩ | ⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ |
        ⟨-, h0, -⟩ | ⟨h0, -⟩
      · omega
      · have : dsp c0 cM 2 = (cM == 1 || cM == 2) := by unfold dsp; simp
        rw [this]
        by_cases h1 : cM = 1 ∨ cM = 2
        · rw [if_pos (s1.mpr h1)]; rcases h1 with h1 | h1 <;> simp [h1]
        · rw [if_neg (fun h' => h1 (s1.mp h'))]
          have : (cM == 1 || cM == 2) = false := by simp; omega
          rw [this]; rfl
      · have : dsp c0 cM 3 = (cM == 1 || cM == 3) := by unfold dsp; simp
        rw [this]
        by_cases h1 : cM = 1 ∨ cM = 3
        · rw [if_pos (s2.mpr h1)]; rcases h1 with h1 | h1 <;> simp [h1]
        · rw [if_neg (fun h' => h1 (s2.mp h'))]
          have : (cM == 1 || cM == 3) = false := by simp; omega
          rw [this]; rfl
      · rw [hpV, dsp_ge4 (by omega)]; rfl
      · omega
      · omega
  · -- roles, types, dimensions at non-mixed vertices
    intro a ha _
    obtain ⟨hfe, b', hb'⟩ := dt_fe C hM ha
    obtain ⟨ρ', r', s1, d2, d5, d4⟩ := dt_role C D hfs hff hb hM hfe hb'
    have hd : dtRho C a = ρ' := by unfold dtRho; rw [r']; rfl
    refine ⟨by rw [hd]; exact s1, hT a ha, ?_⟩
    rw [hd]
    split
    · rename_i hp
      cases hso : roleSO ρ'
      · exact d4 hso hp
      · have := d5 hso; omega
    · exact d2

end N2.HU
