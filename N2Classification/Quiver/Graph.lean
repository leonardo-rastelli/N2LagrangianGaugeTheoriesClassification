import N2Classification.Quiver.Affine

/-!
# Q2: the graph theory — connected balanced quivers are (affine) ADE

Main result: `classification_balanced'`, i.e. `classification_balanced` of `Pattern.lean`
with the extra (necessary, see `classification_balanced_counterexample`) hypothesis
`A i i ≠ 1` (loops are counted twice).

Strategy. If an affine pattern embeds, `embedded_rigidity` and the label theorems of
`Affine.lean` give the affine alternative. Otherwise (`NoAff`) we grow a spanning
*T-shaped tree* one vertex at a time:

* `TRep n A l G`: the vertices `G i d` (arm `i < 3`, depth `d ≤ l i`, all `G i 0` equal to
  the centre) are distinct and induce exactly the tree `T(l 0, l 1, l 2)` (`TAdj`).
  Paths are T-shapes with an empty arm, so one data structure covers everything.
* Tools: `TRep.transport` (re-labelling positions; `TRep.perm` permutes arms,
  `TRep.shift` moves the centre along a path, `TRep.restrict` shortens arms),
  `TRep.extend` (append a vertex at the end of an arm), `TRep.line` (two arms form an
  induced path), `TRep.std_isoF` / `TRep.path_isoF` (the standard indexing of `tri`/`path`).
* `extend_step`: a vertex `v` outside the tree but adjacent to it is joined by a single
  edge (else `Ã₀`, `Ã₁` or a cycle `Ãₘ` embeds: `cycle1_embF`, `cycle2_embF`,
  `two_attach_false` via `cycle_line_embF`) to a single vertex `x`. If `x` is an arm end,
  extend that arm; if `x` is interior (or the centre) and the other two arms are non-empty,
  `D̃` embeds (`TRep.dtilde_embF`); otherwise re-centre at `x` and grow the empty arm.
* `grow`: by connectivity (`exit_edge`) and pigeonhole (`TRep.size_le`) the tree eventually
  spans all `n` vertices.
* `classify_tree`: a spanning T-shape is a path, or (sorting arms `p ≤ q ≤ r`) `D`/`E`,
  the arm lengths `(≥2,·,·)`, `(1,≥3,·)`, `(1,2,≥5)` being excluded by `Ẽ₆, Ẽ₇, Ẽ₈`.

Closed forms for the adjacency of the catalogue patterns (`tri_adj`, `path_adj`,
`cycle_adj`, `dtilde_adj`) reduce everything to linear arithmetic (`omega`, `grind`).
-/
namespace N2.Quiver
namespace Graph

def eadj (es : List (Nat × Nat)) (a b : Nat) : Nat :=
  lsum (es.map fun e =>
    (if e.1 = a ∧ e.2 = b then 1 else 0) + (if e.2 = a ∧ e.1 = b then 1 else 0))

theorem adj_eq (P : Pattern) (a b : Nat) : P.adj a b = eadj P.edges a b := rfl

@[simp] theorem eadj_nil (a b : Nat) : eadj [] a b = 0 := rfl

@[simp] theorem eadj_cons (e : Nat × Nat) (es : List (Nat × Nat)) (a b : Nat) :
    eadj (e :: es) a b = (if e.1 = a ∧ e.2 = b then 1 else 0) +
      (if e.2 = a ∧ e.1 = b then 1 else 0) + eadj es a b := rfl

@[simp] theorem eadj_append (l₁ l₂ : List (Nat × Nat)) (a b : Nat) :
    eadj (l₁ ++ l₂) a b = eadj l₁ a b + eadj l₂ a b := by
  simp [eadj, List.map_append, lsum_append]

theorem chainEdges_succ (s k : Nat) :
    chainEdges s (k + 2) = chainEdges s (k + 1) ++ [(s + k, s + k + 1)] := by
  simp [chainEdges, List.range_succ]

theorem eadj_chain (s ℓ a b : Nat) : eadj (chainEdges s ℓ) a b =
    if (b = a + 1 ∧ s ≤ a ∧ b < s + ℓ) ∨ (a = b + 1 ∧ s ≤ b ∧ a < s + ℓ) then 1 else 0 := by
  induction ℓ with
  | zero => simp [chainEdges]; omega
  | succ k ih =>
    cases k with
    | zero => simp [chainEdges]; omega
    | succ k =>
      rw [chainEdges_succ, eadj_append, ih]
      simp only [eadj_cons, eadj_nil]
      split <;> split <;> split <;> split <;> omega

macro "ite_omega" : tactic => `(tactic| (repeat' split) <;> omega)

/-- Edges of an arm `0 — s — s+1 — ⋯ — s+ℓ-1` (oriented away from `0`). -/
def ArmE (s ℓ a b : Nat) : Prop := 0 < ℓ ∧ ((a = 0 ∧ b = s) ∨ (s ≤ a ∧ b = a + 1 ∧ b < s + ℓ))

instance (s ℓ a b : Nat) : Decidable (ArmE s ℓ a b) := by unfold ArmE; infer_instance

theorem eadj_arm (s ℓ a b : Nat) (hs : 1 ≤ s) :
    eadj (if ℓ = 0 then [] else (0, s) :: chainEdges s ℓ) a b =
      if ArmE s ℓ a b ∨ ArmE s ℓ b a then 1 else 0 := by
  unfold ArmE
  by_cases h : ℓ = 0
  · simp [h]
  · simp only [h, if_false, eadj_cons, eadj_chain]
    ite_omega

theorem ite_add3 (X Y Z : Prop) [Decidable X] [Decidable Y] [Decidable Z]
    (h1 : ¬ (X ∧ Y)) (h2 : ¬ (X ∧ Z)) (h3 : ¬ (Y ∧ Z)) :
    (if X then 1 else 0) + (if Y then 1 else 0) + (if Z then 1 else 0) =
      (if X ∨ Y ∨ Z then 1 else 0 : Nat) := by
  by_cases hx : X <;> by_cases hy : Y <;> by_cases hz : Z <;> simp_all

/-- Adjacency of `T(p,q,r)` in the standard indexing. -/
def TriAdj (p q r a b : Nat) : Prop :=
  (ArmE 1 p a b ∨ ArmE 1 p b a) ∨ (ArmE (p + 1) q a b ∨ ArmE (p + 1) q b a) ∨
    (ArmE (p + q + 1) r a b ∨ ArmE (p + q + 1) r b a)

instance (p q r a b : Nat) : Decidable (TriAdj p q r a b) := by unfold TriAdj; infer_instance

theorem tri_adj (p q r : Nat) (δ : Nat → Nat) (a b : Nat) :
    (tri p q r δ).adj a b = if TriAdj p q r a b then 1 else 0 := by
  rw [adj_eq]
  simp only [tri, triEdges, eadj_append]
  rw [eadj_arm 1 p a b (by omega), eadj_arm (p + 1) q a b (by omega),
    eadj_arm (p + q + 1) r a b (by omega)]
  unfold TriAdj
  apply ite_add3 <;> (unfold ArmE; omega)
def Same (i d j e : Nat) : Prop := (d = 0 ∧ e = 0) ∨ (i = j ∧ d = e)
def TAdj (i d j e : Nat) : Prop :=
  (i = j ∧ (e = d + 1 ∨ d = e + 1)) ∨ (d = 0 ∧ e = 1) ∨ (d = 1 ∧ e = 0)
def Valid (l : Nat → Nat) (i d : Nat) : Prop := i < 3 ∧ d ≤ l i

instance (i d j e : Nat) : Decidable (Same i d j e) := by unfold Same; infer_instance
instance (i d j e : Nat) : Decidable (TAdj i d j e) := by unfold TAdj; infer_instance

structure TRep (n : Nat) (A : Nat → Nat → Nat) (l : Nat → Nat) (G : Nat → Nat → Nat) :
    Prop where
  lt : ∀ i d, Valid l i d → G i d < n
  centre : ∀ i, i < 3 → G i 0 = G 0 0
  inj : ∀ i d j e, Valid l i d → Valid l j e → G i d = G j e → Same i d j e
  adj : ∀ i d j e, Valid l i d → Valid l j e →
    A (G i d) (G j e) = if TAdj i d j e then 1 else 0

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {α : Type} (x y : α) :
    (if p then x else y) = if q then x else y := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

variable {n : Nat} {A : Nat → Nat → Nat} {l : Nat → Nat} {G : Nat → Nat → Nat}

theorem TRep.eq_of_same (h : TRep n A l G) {i d j e : Nat} (hi : Valid l i d)
    (hj : Valid l j e) (hs : Same i d j e) : G i d = G j e := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h.centre i hi.1).trans (h.centre j hj.1).symm
  · rfl

theorem TRep.transport (h : TRep n A l G) (l' : Nat → Nat) (φa φd : Nat → Nat → Nat)
    (hv : ∀ i d, Valid l' i d → Valid l (φa i d) (φd i d))
    (hs : ∀ i d j e, Valid l' i d → Valid l' j e →
      (Same (φa i d) (φd i d) (φa j e) (φd j e) ↔ Same i d j e))
    (ht : ∀ i d j e, Valid l' i d → Valid l' j e →
      (TAdj (φa i d) (φd i d) (φa j e) (φd j e) ↔ TAdj i d j e)) :
    TRep n A l' (fun i d => G (φa i d) (φd i d)) where
  lt i d hv' := h.lt _ _ (hv i d hv')
  centre i hi := by
    have h1 : Valid l' i 0 := ⟨hi, Nat.zero_le _⟩
    have h0 : Valid l' 0 0 := ⟨by omega, Nat.zero_le _⟩
    exact h.eq_of_same (hv _ _ h1) (hv _ _ h0)
      ((hs i 0 0 0 h1 h0).mpr (Or.inl ⟨rfl, rfl⟩))
  inj i d j e hi hj heq := (hs i d j e hi hj).mp (h.inj _ _ _ _ (hv _ _ hi) (hv _ _ hj) heq)
  adj i d j e hi hj := by
    rw [h.adj _ _ _ _ (hv _ _ hi) (hv _ _ hj)]
    exact ite_iff (ht i d j e hi hj) _ _

def InS (l : Nat → Nat) (G : Nat → Nat → Nat) (v : Nat) : Prop :=
  ∃ i d, Valid l i d ∧ G i d = v

/-- `v` is joined by a single edge to the vertex at position `(i₀,d₀)` and to nothing else. -/
def Att (A : Nat → Nat → Nat) (l : Nat → Nat) (G : Nat → Nat → Nat) (v i₀ d₀ : Nat) :
    Prop :=
  ∀ i d, Valid l i d → A (G i d) v = if Same i d i₀ d₀ then 1 else 0

theorem Att.transport {v i₀ d₀ i₁ d₁ : Nat} (h : Att A l G v i₀ d₀) (l' : Nat → Nat)
    (φa φd : Nat → Nat → Nat)
    (hv : ∀ i d, Valid l' i d → Valid l (φa i d) (φd i d))
    (hs : ∀ i d, Valid l' i d → (Same (φa i d) (φd i d) i₀ d₀ ↔ Same i d i₁ d₁)) :
    Att A l' (fun i d => G (φa i d) (φd i d)) v i₁ d₁ := by
  intro i d hi
  rw [h _ _ (hv _ _ hi)]
  exact ite_iff (hs i d hi) _ _

theorem InS.transport {v : Nat} (l' : Nat → Nat) (φa φd : Nat → Nat → Nat)
    (hv : ∀ i d, Valid l' i d → Valid l (φa i d) (φd i d))
    (h : InS l' (fun i d => G (φa i d) (φd i d)) v) : InS l G v := by
  obtain ⟨i, d, hi, rfl⟩ := h
  exact ⟨_, _, hv i d hi, rfl⟩

/-! ### Permuting the arms -/

/-- The permutation `0 ↦ i, 1 ↦ j, 2 ↦ k`. -/
def perm3 (i j k : Nat) (a : Nat) : Nat := if a = 0 then i else if a = 1 then j else k

theorem perm3_lt {i j k : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3) (a : Nat) :
    perm3 i j k a < 3 := by
  unfold perm3; split
  · exact hi
  · split <;> assumption

theorem perm3_inj {i j k : Nat} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b : Nat}
    (ha : a < 3) (hb : b < 3) : perm3 i j k a = perm3 i j k b ↔ a = b := by
  unfold perm3
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ‹a = 0 ∨ _› with rfl | rfl | rfl <;> rcases ‹b = 0 ∨ _› with rfl | rfl | rfl <;>
    simp <;> omega

theorem TRep.perm (h : TRep n A l G) {i j k : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TRep n A (fun a => l (perm3 i j k a)) (fun a d => G (perm3 i j k a) d) :=
  h.transport _ (fun a _ => perm3 i j k a) (fun _ d => d)
    (fun a d hv => ⟨perm3_lt hi hj hk a, hv.2⟩)
    (fun a d b e ha hb => by
      have := perm3_inj hij hik hjk ha.1 hb.1; unfold Same; rw [this])
    (fun a d b e ha hb => by
      have := perm3_inj hij hik hjk ha.1 hb.1; unfold TAdj; rw [this])

/-! ### Restricting arms -/

theorem TRep.restrict (h : TRep n A l G) (l' : Nat → Nat) (hl : ∀ i < 3, l' i ≤ l i) :
    TRep n A l' G :=
  h.transport l' (fun i _ => i) (fun _ d => d)
    (fun i _ hv => ⟨hv.1, Nat.le_trans hv.2 (hl i hv.1)⟩)
    (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl)

/-! ### Growing an arm by one vertex -/

def ext (l : Nat → Nat) (i : Nat) : Nat → Nat := fun a => if a = i then l i + 1 else l a

def extG (G : Nat → Nat → Nat) (l : Nat → Nat) (i v : Nat) : Nat → Nat → Nat :=
  fun a e => if a = i ∧ e = l i + 1 then v else G a e

theorem valid_ext {i a e : Nat} (h : Valid (ext l i) a e) :
    (a = i ∧ e = l i + 1) ∨ (Valid l a e ∧ ¬ (a = i ∧ e = l i + 1)) := by
  unfold Valid ext at *
  by_cases ha : a = i
  · subst ha; simp at h; omega
  · simp [ha] at h; omega

theorem TRep.extend (h : TRep n A l G) (hsymm : ∀ x y, A x y = A y x) {i v : Nat}
    (hi : i < 3) (hvn : v < n) (hvS : ¬ InS l G v) (hvv : A v v = 0)
    (hatt : Att A l G v i (l i)) : TRep n A (ext l i) (extG G l i v) := by
  have hnew : extG G l i v i (l i + 1) = v := by simp [extG]
  have hold : ∀ a e, ¬ (a = i ∧ e = l i + 1) → extG G l i v a e = G a e :=
    fun a e hne => by simp only [extG]; rw [if_neg hne]
  -- old–new adjacency
  have hon : ∀ a e, Valid l a e →
      (Same a e i (l i) ↔ TAdj a e i (l i + 1)) := by
    intro a e hv
    unfold Same TAdj
    by_cases ha : a = i
    · subst ha; have := hv.2; omega
    · omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a e hv
    rcases valid_ext hv with ⟨rfl, rfl⟩ | ⟨hv', hne⟩
    · rw [hnew]; exact hvn
    · rw [hold _ _ hne]; exact h.lt _ _ hv'
  · intro a ha
    have h0 : ¬ (a = i ∧ 0 = l i + 1) := by omega
    have h0' : ¬ (0 = i ∧ 0 = l i + 1) := by omega
    rw [hold _ _ h0, hold _ _ h0']; exact h.centre a ha
  · intro a d b e hva hvb heq
    rcases valid_ext hva with ⟨rfl, rfl⟩ | ⟨hva', hne⟩ <;>
      rcases valid_ext hvb with ⟨rfl, rfl⟩ | ⟨hvb', hne'⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rw [hnew, hold _ _ hne'] at heq; exact absurd ⟨_, _, hvb', heq.symm⟩ hvS
    · rw [hnew, hold _ _ hne] at heq; exact absurd ⟨_, _, hva', heq⟩ hvS
    · rw [hold _ _ hne, hold _ _ hne'] at heq; exact h.inj _ _ _ _ hva' hvb' heq
  · intro a d b e hva hvb
    rcases valid_ext hva with ⟨rfl, rfl⟩ | ⟨hva', hne⟩ <;>
      rcases valid_ext hvb with ⟨rfl, rfl⟩ | ⟨hvb', hne'⟩
    · rw [hnew, hvv]; unfold TAdj; simp
    · rw [hnew, hold _ _ hne', hsymm, hatt _ _ hvb', ite_iff (hon _ _ hvb')]
      unfold TAdj; apply ite_iff; omega
    · rw [hnew, hold _ _ hne, hatt _ _ hva', ite_iff (hon _ _ hva')]
    · rw [hold _ _ hne, hold _ _ hne']; exact h.adj _ _ _ _ hva' hvb'

theorem InS.of_extend {i v w : Nat} (h : InS l G w) (hi : i < 3) :
    InS (ext l i) (extG G l i v) w := by
  obtain ⟨a, e, hv, rfl⟩ := h
  refine ⟨a, e, ⟨hv.1, ?_⟩, ?_⟩
  · unfold ext; have := hv.2
    by_cases ha : a = i
    · subst ha; simp; omega
    · simp [ha]; omega
  · simp only [extG]; rw [if_neg]; intro ⟨h1, h2⟩; subst h1; have := hv.2; omega

/-! ### Moving the centre along arm 1 (when arm 0 is empty)

The centre moves `d` steps along arm `1`; the old centre and the first `d-1` vertices of
arm `1` are prepended to arm `2`. -/

def shiftL (l : Nat → Nat) (d : Nat) : Nat → Nat :=
  fun a => if a = 1 then l 1 - d else if a = 2 then l 2 + d else l a
def shiftA (d : Nat) : Nat → Nat → Nat := fun a e => if a = 2 ∧ d < e then 2 else 1
def shiftD (d : Nat) : Nat → Nat → Nat :=
  fun a e => if a = 0 then d else if a = 1 then d + e else if e ≤ d then d - e else e - d

theorem arm_cases {a : Nat} (h : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega

theorem shift_valid {d : Nat} (_h0 : l 0 = 0) (hd : d ≤ l 1) {a e : Nat}
    (h : Valid (shiftL l d) a e) : Valid l (shiftA d a e) (shiftD d a e) := by
  obtain ⟨ha, he⟩ := h
  unfold Valid shiftA shiftD
  rcases arm_cases ha with rfl | rfl | rfl <;> simp [shiftL] at he ⊢ <;>
    (repeat' split) <;> omega

theorem shift_same {d : Nat} (h0 : l 0 = 0) (_hd : d ≤ l 1) {a e b f : Nat}
    (ha : Valid (shiftL l d) a e) (hb : Valid (shiftL l d) b f) :
    Same (shiftA d a e) (shiftD d a e) (shiftA d b f) (shiftD d b f) ↔ Same a e b f := by
  obtain ⟨ha, he⟩ := ha
  obtain ⟨hb, hf⟩ := hb
  unfold Same shiftA shiftD
  rcases arm_cases ha with rfl | rfl | rfl <;> rcases arm_cases hb with rfl | rfl | rfl <;>
    simp [shiftL] at he hf ⊢ <;> (repeat' split) <;> omega

theorem shift_tadj {d : Nat} (h0 : l 0 = 0) (_hd : d ≤ l 1) {a e b f : Nat}
    (ha : Valid (shiftL l d) a e) (hb : Valid (shiftL l d) b f) :
    TAdj (shiftA d a e) (shiftD d a e) (shiftA d b f) (shiftD d b f) ↔ TAdj a e b f := by
  obtain ⟨ha, he⟩ := ha
  obtain ⟨hb, hf⟩ := hb
  unfold TAdj shiftA shiftD
  rcases arm_cases ha with rfl | rfl | rfl <;> rcases arm_cases hb with rfl | rfl | rfl <;>
    simp [shiftL] at he hf ⊢ <;> (repeat' split) <;> omega

theorem shift_att_same {d : Nat} (h0 : l 0 = 0) (_hd : d ≤ l 1) {a e : Nat}
    (ha : Valid (shiftL l d) a e) :
    Same (shiftA d a e) (shiftD d a e) 1 d ↔ Same a e 0 0 := by
  obtain ⟨ha, he⟩ := ha
  unfold Same shiftA shiftD
  rcases arm_cases ha with rfl | rfl | rfl <;>
    simp [shiftL] at he ⊢ <;> (repeat' split) <;> omega

theorem TRep.shift (h : TRep n A l G) {d : Nat} (h0 : l 0 = 0) (hd : d ≤ l 1) :
    TRep n A (shiftL l d) (fun a e => G (shiftA d a e) (shiftD d a e)) :=
  h.transport _ _ _ (fun _ _ hv => shift_valid h0 hd hv)
    (fun _ _ _ _ ha hb => shift_same h0 hd ha hb) (fun _ _ _ _ ha hb => shift_tadj h0 hd ha hb)

/-! ### Lines (arms `0` and `1` joined at the centre) and the standard indexing -/

def lineA (l : Nat → Nat) (t : Nat) : Nat := if t ≤ l 0 then 0 else 1
def lineD (l : Nat → Nat) (t : Nat) : Nat := if t ≤ l 0 then l 0 - t else t - l 0

theorem line_arith {s t : Nat} (hs : s ≤ l 0 + l 1) (_ht : t ≤ l 0 + l 1) :
    Valid l (lineA l s) (lineD l s) ∧
    (TAdj (lineA l s) (lineD l s) (lineA l t) (lineD l t) ↔ (t = s + 1 ∨ s = t + 1)) ∧
    (Same (lineA l s) (lineD l s) (lineA l t) (lineD l t) ↔ s = t) := by
  unfold Valid TAdj Same lineA lineD
  (repeat' split) <;> simp <;> omega

/-- Every vertex not on arm `2` (or the centre) lies on the line. -/
theorem line_cover {a e : Nat} (h : Valid l a e) (h2 : a ≠ 2 ∨ e = 0) :
    ∃ t, t ≤ l 0 + l 1 ∧ Same (lineA l t) (lineD l t) a e := by
  obtain ⟨ha, he⟩ := h
  rcases arm_cases ha with rfl | rfl | rfl
  · exact ⟨l 0 - e, by omega, by unfold Same lineA lineD; (repeat' split) <;> omega⟩
  · exact ⟨l 0 + e, by omega, by unfold Same lineA lineD; (repeat' split) <;> omega⟩
  · exact ⟨l 0, by omega, by unfold Same lineA lineD; (repeat' split) <;> omega⟩

def stdA (l : Nat → Nat) (a : Nat) : Nat :=
  if a ≤ l 0 then 0 else if a ≤ l 0 + l 1 then 1 else 2
def stdD (l : Nat → Nat) (a : Nat) : Nat :=
  if a ≤ l 0 then a else if a ≤ l 0 + l 1 then a - l 0 else a - l 0 - l 1

theorem std_pos (a : Nat) :
    (a ≤ l 0 ∧ stdA l a = 0 ∧ stdD l a = a) ∨
    (∃ x, a = l 0 + x ∧ 0 < x ∧ x ≤ l 1 ∧ stdA l a = 1 ∧ stdD l a = x) ∨
    (∃ x, a = l 0 + l 1 + x ∧ 0 < x ∧ stdA l a = 2 ∧ stdD l a = x) := by
  unfold stdA stdD
  by_cases h1 : a ≤ l 0
  · simp [h1]
  · by_cases h2 : a ≤ l 0 + l 1
    · right; left; exact ⟨a - l 0, by omega, by omega, by omega, by simp [h1, h2]⟩
    · right; right; exact ⟨a - l 0 - l 1, by omega, by omega, by simp [h1, h2]⟩

theorem std_arith {a b : Nat} (ha : a < 1 + l 0 + l 1 + l 2) (hb : b < 1 + l 0 + l 1 + l 2) :
    Valid l (stdA l a) (stdD l a) ∧
    (TAdj (stdA l a) (stdD l a) (stdA l b) (stdD l b) ↔ TriAdj (l 0) (l 1) (l 2) a b) ∧
    (Same (stdA l a) (stdD l a) (stdA l b) (stdD l b) ↔ a = b) := by
  unfold Valid TAdj Same TriAdj ArmE
  rcases std_pos (l := l) a with ⟨h0, h1, h2⟩ | ⟨x, rfl, h0, h0', h1, h2⟩ | ⟨x, rfl, h0, h1, h2⟩ <;>
    rw [h1, h2] <;>
    rcases std_pos (l := l) b with ⟨g0, g1, g2⟩ | ⟨y, rfl, g0, g0', g1, g2⟩ | ⟨y, rfl, g0, g1, g2⟩ <;>
    rw [g1, g2] <;> refine ⟨by omega, by grind, by omega⟩

theorem std_cover {a e : Nat} (h : Valid l a e) :
    ∃ c, c < 1 + l 0 + l 1 + l 2 ∧ Same (stdA l c) (stdD l c) a e := by
  obtain ⟨ha, he⟩ := h
  rcases arm_cases ha with rfl | rfl | rfl
  · exact ⟨e, by omega, by unfold Same stdA stdD; (repeat' split) <;> omega⟩
  · exact ⟨if e = 0 then 0 else l 0 + e, by split <;> omega,
      by unfold Same stdA stdD; (repeat' split) <;> omega⟩
  · exact ⟨if e = 0 then 0 else l 0 + l 1 + e, by split <;> omega,
      by unfold Same stdA stdD; (repeat' split) <;> omega⟩
/-! ## Isomorphisms and embeddings given by functions -/

def IsoF (n : Nat) (A : Nat → Nat → Nat) (P : Pattern) (f : Nat → Nat) : Prop :=
  (∀ a < P.m, f a < n) ∧ (∀ a < P.m, ∀ b < P.m, f a = f b → a = b) ∧
    (∀ j < n, ∃ a < P.m, f a = j) ∧ ∀ a < P.m, ∀ b < P.m, A (f a) (f b) = P.adj a b

def EmbF (n : Nat) (A : Nat → Nat → Nat) (P : Pattern) (f : Nat → Nat) : Prop :=
  (∀ a < P.m, f a < n) ∧ (∀ a < P.m, ∀ b < P.m, f a = f b → a = b) ∧
    ∀ a < P.m, ∀ b < P.m, P.adj a b ≤ A (f a) (f b)

theorem getD_range_map (m : Nat) (f : Nat → Nat) {a : Nat} (ha : a < m) :
    ((List.range m).map f).getD a 0 = f a := by
  simp [List.getD, ha]

theorem nodup_range_map (m : Nat) (f : Nat → Nat)
    (h : ∀ a < m, ∀ b < m, f a = f b → a = b) : ((List.range m).map f).Nodup := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih (fun a ha b hb => h a (by omega) b (by omega)), by simp, ?_⟩
    intro x hx y hy
    simp at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    subst hy
    intro he
    have := h a (by omega) k (by omega) he
    omega

theorem IsoF.isoTo {n : Nat} {A : Nat → Nat → Nat} {P : Pattern} {f : Nat → Nat}
    (h : IsoF n A P f) : IsoTo n A P ((List.range P.m).map f) := by
  obtain ⟨hlt, hinj, hcov, hadj⟩ := h
  refine ⟨by simp, nodup_range_map _ _ hinj, ?_, ?_, ?_⟩
  · intro v hv; simp at hv; obtain ⟨a, ha, rfl⟩ := hv; exact hlt a ha
  · intro j hj; obtain ⟨a, ha, rfl⟩ := hcov j hj; simp; exact ⟨a, ha, rfl⟩
  · intro a b ha hb; rw [getD_range_map _ _ ha, getD_range_map _ _ hb]; exact hadj a ha b hb

theorem EmbF.embeds {n : Nat} {A : Nat → Nat → Nat} {P : Pattern} {f : Nat → Nat}
    (h : EmbF n A P f) : Embeds n A P ((List.range P.m).map f) := by
  obtain ⟨hlt, hinj, hadj⟩ := h
  refine ⟨by simp, nodup_range_map _ _ hinj, ?_, ?_⟩
  · intro v hv; simp at hv; obtain ⟨a, ha, rfl⟩ := hv; exact hlt a ha
  · intro a b ha hb; rw [getD_range_map _ _ ha, getD_range_map _ _ hb]; exact hadj a ha b hb

theorem ite_add2 (X Y : Prop) [Decidable X] [Decidable Y] (h : ¬ (X ∧ Y)) :
    (if X then 1 else 0) + (if Y then 1 else 0) = (if X ∨ Y then 1 else 0 : Nat) := by
  by_cases hx : X <;> by_cases hy : Y <;> simp_all

/-! ## Closed forms for the remaining catalogue patterns -/

theorem path_adj (k a b : Nat) :
    (path k).adj a b = if (b = a + 1 ∧ b < k) ∨ (a = b + 1 ∧ a < k) then 1 else 0 := by
  rw [adj_eq]; simp only [path]; rw [eadj_chain]; apply ite_iff; omega

theorem cycle_edges (m : Nat) (hm : 0 < m) :
    (cycle m).edges = chainEdges 0 m ++ [(m - 1, 0)] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [cycle, chainEdges, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, Nat.add_sub_cancel, Nat.mod_self]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp at hi
  simp [Nat.mod_eq_of_lt (show i + 1 < k + 1 by omega)]

def CycAdj (m a b : Nat) : Prop :=
  (b = a + 1 ∧ b < m) ∨ (a = b + 1 ∧ a < m) ∨ (a = m - 1 ∧ b = 0) ∨ (a = 0 ∧ b = m - 1)

instance (m a b : Nat) : Decidable (CycAdj m a b) := by unfold CycAdj; infer_instance

theorem cycle_adj (m a b : Nat) (hm : 3 ≤ m) :
    (cycle m).adj a b = if CycAdj m a b then 1 else 0 := by
  rw [adj_eq, cycle_edges m (by omega)]
  simp only [eadj_append, eadj_chain, eadj_cons, eadj_nil]
  unfold CycAdj
  grind

def DAdj (L a b : Nat) : Prop :=
  (b = a + 1 ∧ b ≤ L) ∨ (a = b + 1 ∧ a ≤ L) ∨ ((a = L + 1 ∨ a = L + 2) ∧ b = 0) ∨
    ((b = L + 1 ∨ b = L + 2) ∧ a = 0) ∨ ((a = L + 3 ∨ a = L + 4) ∧ b = L) ∨
    ((b = L + 3 ∨ b = L + 4) ∧ a = L)

instance (L a b : Nat) : Decidable (DAdj L a b) := by unfold DAdj; infer_instance

theorem dtilde_adj (L a b : Nat) :
    (dtilde L).adj a b = if DAdj L a b then 1 else 0 := by
  rw [adj_eq]
  simp only [dtilde, List.cons_append, eadj_chain, eadj_cons, List.nil_append]
  unfold DAdj
  simp only [Nat.add_assoc]
  repeat rw [ite_add2 _ _ (by omega)]
  apply ite_iff; omega

/-! ## Affine patterns that are excluded -/

/-- No affine ADE pattern embeds in `A`. -/
def NoAff (n : Nat) (A : Nat → Nat → Nat) : Prop :=
  ∀ P vs, IsAffineADE P → ¬ Embeds n A P vs

section
variable {n : Nat} {A : Nat → Nat → Nat}

theorem NoAff.cycle (h : NoAff n A) {m : Nat} (hm : 0 < m) {f : Nat → Nat}
    (hf : EmbF n A (cycle m) f) : False := h _ _ (Or.inl ⟨m, hm, rfl⟩) hf.embeds
theorem NoAff.dtilde (h : NoAff n A) {L : Nat} {f : Nat → Nat}
    (hf : EmbF n A (dtilde L) f) : False := h _ _ (Or.inr (Or.inl ⟨L, rfl⟩)) hf.embeds
theorem NoAff.e6t (h : NoAff n A) {f : Nat → Nat} (hf : EmbF n A e6t f) : False :=
  h _ _ (Or.inr (Or.inr (Or.inl rfl))) hf.embeds
theorem NoAff.e7t (h : NoAff n A) {f : Nat → Nat} (hf : EmbF n A e7t f) : False :=
  h _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hf.embeds
theorem NoAff.e8t (h : NoAff n A) {f : Nat → Nat} (hf : EmbF n A e8t f) : False :=
  h _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hf.embeds

/-- A loop: `A u u ≥ 2`. -/
theorem cycle1_embF {u : Nat} (hu : u < n) (h : 2 ≤ A u u) :
    EmbF n A (cycle 1) (fun _ => u) := by
  refine ⟨fun _ _ => hu, fun a ha b hb _ => by simp [cycle] at ha hb; omega, ?_⟩
  intro a ha b hb
  simp [cycle] at ha hb
  subst ha; subst hb
  have : (cycle 1).adj 0 0 = 2 := by decide
  rw [this]; exact h

/-- A double edge: `A u v ≥ 2`. -/
theorem cycle2_embF (hsymm : ∀ x y, A x y = A y x) {u v : Nat} (hu : u < n) (hv : v < n)
    (huv : u ≠ v) (h : 2 ≤ A u v) :
    EmbF n A (cycle 2) (fun c => if c = 0 then u else v) := by
  have hm : (cycle 2).m = 2 := rfl
  refine ⟨fun a _ => by dsimp only; split <;> assumption, fun a ha b hb he => ?_, ?_⟩
  · rw [hm] at ha hb
    have : a = 0 ∨ a = 1 := by omega
    have : b = 0 ∨ b = 1 := by omega
    rcases ‹a = 0 ∨ _› with rfl | rfl <;> rcases ‹b = 0 ∨ _› with rfl | rfl <;> simp_all
  · intro a ha b hb
    rw [hm] at ha hb
    have h00 : (cycle 2).adj 0 0 = 0 := by decide
    have h01 : (cycle 2).adj 0 1 = 2 := by decide
    have h10 : (cycle 2).adj 1 0 = 2 := by decide
    have h11 : (cycle 2).adj 1 1 = 0 := by decide
    have : a = 0 ∨ a = 1 := by omega
    have : b = 0 ∨ b = 1 := by omega
    rcases ‹a = 0 ∨ _› with rfl | rfl <;> rcases ‹b = 0 ∨ _› with rfl | rfl <;>
      simp [h00, h01, h10, h11] <;> first | exact h | (rw [hsymm]; exact h)

/-- A cycle through an induced path `w 0 — ⋯ — w L` and an extra vertex `v` joined to
`w s` and `w t` (`s < t`). -/
theorem cycle_line_embF (hsymm : ∀ x y, A x y = A y x) (w : Nat → Nat) {L s t v : Nat}
    (hst : s < t) (htL : t ≤ L)
    (hw : ∀ x ≤ L, ∀ y ≤ L, A (w x) (w y) = if y = x + 1 ∨ x = y + 1 then 1 else 0)
    (hinj : ∀ x ≤ L, ∀ y ≤ L, w x = w y → x = y) (hwv : ∀ x ≤ L, w x ≠ v)
    (hwn : ∀ x ≤ L, w x < n) (hvn : v < n) (hs : 1 ≤ A (w s) v) (ht : 1 ≤ A (w t) v) :
    EmbF n A (cycle (t - s + 2)) (fun c => if c ≤ t - s then w (s + c) else v) := by
  have hm : (cycle (t - s + 2)).m = t - s + 2 := rfl
  refine ⟨fun a _ => by dsimp only; split; exact hwn _ (by omega); exact hvn, fun a ha b hb he => ?_, ?_⟩
  · rw [hm] at ha hb
    by_cases h1 : a ≤ t - s <;> by_cases h2 : b ≤ t - s <;> simp only [h1, h2, if_true, if_false] at he
    · have := hinj _ (by omega) _ (by omega) he; omega
    · exact absurd he (hwv _ (by omega))
    · exact absurd he.symm (hwv _ (by omega))
    · omega
  · intro a ha b hb
    rw [hm] at ha hb
    rw [cycle_adj _ _ _ (by omega)]
    split
    · rename_i hc
      unfold CycAdj at hc
      by_cases h1 : a ≤ t - s <;> by_cases h2 : b ≤ t - s <;> simp only [h1, h2, if_true, if_false]
      · rw [hw _ (by omega) _ (by omega), if_pos (by omega)]; exact Nat.le_refl 1
      · rcases (show a = t - s ∨ a = 0 by omega) with rfl | rfl
        · rw [show s + (t - s) = t by omega]; exact ht
        · rw [Nat.add_zero]; exact hs
      · rw [hsymm]
        rcases (show b = t - s ∨ b = 0 by omega) with rfl | rfl
        · rw [show s + (t - s) = t by omega]; exact ht
        · rw [Nat.add_zero]; exact hs
      · omega
    · exact Nat.zero_le _
end
section
variable {n : Nat} {A : Nat → Nat → Nat} {l : Nat → Nat} {G : Nat → Nat → Nat}

/-! ## Patterns read off a T-shaped representation -/

theorem TRep.std_embF (h : TRep n A l G) (δ : Nat → Nat) :
    EmbF n A (tri (l 0) (l 1) (l 2) δ) (fun a => G (stdA l a) (stdD l a)) := by
  have hm : (tri (l 0) (l 1) (l 2) δ).m = 1 + l 0 + l 1 + l 2 := rfl
  refine ⟨fun a ha => h.lt _ _ (std_arith (hm ▸ ha) (hm ▸ ha)).1, fun a ha b hb he => ?_, ?_⟩
  · have ha' := std_arith (l := l) (hm ▸ ha) (hm ▸ hb)
    have hb' := std_arith (l := l) (hm ▸ hb) (hm ▸ hb)
    exact ha'.2.2.mp (h.inj _ _ _ _ ha'.1 hb'.1 he)
  · intro a ha b hb
    have ha' := std_arith (l := l) (hm ▸ ha) (hm ▸ hb)
    have hb' := std_arith (l := l) (hm ▸ hb) (hm ▸ hb)
    rw [tri_adj, h.adj _ _ _ _ ha'.1 hb'.1, ite_iff ha'.2.1]
    exact Nat.le_refl _

theorem TRep.std_isoF (h : TRep n A l G) (hcov : ∀ j < n, InS l G j) :
    IsoF n A (tri (l 0) (l 1) (l 2)) (fun a => G (stdA l a) (stdD l a)) := by
  have hm : (tri (l 0) (l 1) (l 2)).m = 1 + l 0 + l 1 + l 2 := rfl
  obtain ⟨h1, h2, _⟩ := h.std_embF (fun _ => 1)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, d, hv, rfl⟩ := hcov j hj
    obtain ⟨c, hc, hs⟩ := std_cover hv
    have hc' := (std_arith (l := l) hc hc).1
    exact ⟨c, hm ▸ hc, h.eq_of_same hc' hv hs⟩
  · intro a ha b hb
    have ha' := std_arith (l := l) (hm ▸ ha) (hm ▸ hb)
    have hb' := std_arith (l := l) (hm ▸ hb) (hm ▸ hb)
    rw [tri_adj, h.adj _ _ _ _ ha'.1 hb'.1, ite_iff ha'.2.1]

theorem TRep.line (h : TRep n A l G) :
    (∀ x ≤ l 0 + l 1, ∀ y ≤ l 0 + l 1, A (G (lineA l x) (lineD l x)) (G (lineA l y) (lineD l y))
      = if y = x + 1 ∨ x = y + 1 then 1 else 0) ∧
    (∀ x ≤ l 0 + l 1, ∀ y ≤ l 0 + l 1,
      G (lineA l x) (lineD l x) = G (lineA l y) (lineD l y) → x = y) ∧
    (∀ x ≤ l 0 + l 1, Valid l (lineA l x) (lineD l x)) := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy he => ?_, fun x hx => (line_arith hx hx).1⟩
  · have := line_arith (l := l) hx hy
    rw [h.adj _ _ _ _ this.1 (line_arith hy hy).1, ite_iff this.2.1]
  · have := line_arith (l := l) hx hy
    exact this.2.2.mp (h.inj _ _ _ _ this.1 (line_arith hy hy).1 he)

theorem TRep.path_isoF (h : TRep n A l G) (h2 : l 2 = 0) (hcov : ∀ j < n, InS l G j) :
    IsoF n A (path (l 0 + l 1 + 1)) (fun x => G (lineA l x) (lineD l x)) := by
  have hm : (path (l 0 + l 1 + 1)).m = l 0 + l 1 + 1 := rfl
  obtain ⟨hw, hinj, hv⟩ := h.line
  refine ⟨fun a ha => h.lt _ _ (hv a (by omega)), fun a ha b hb he =>
    hinj a (by omega) b (by omega) he, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, d, hvd, rfl⟩ := hcov j hj
    have h2' : i ≠ 2 ∨ d = 0 := by
      by_cases hi : i = 2
      · subst hi; have := hvd.2; omega
      · exact Or.inl hi
    obtain ⟨t, ht, hs⟩ := line_cover hvd h2'
    exact ⟨t, by omega, h.eq_of_same (hv t ht) hvd hs⟩
  · intro a ha b hb
    rw [hw a (by omega) b (by omega), path_adj]
    apply ite_iff; omega

/-- Position map for the embedding of `D̃_{d+4}`. -/
def dpa (d c : Nat) : Nat := if c ≤ d then 0 else if c = d + 1 then 1 else if c = d + 2 then 2 else 0
def dpd (d c : Nat) : Nat := if c ≤ d then c else if c = d + 3 then d + 1 else 1

theorem dpos_arith {d a b : Nat} (hl : d < l 0) (h1 : 1 ≤ l 1) (h2 : 1 ≤ l 2)
    (ha : a ≤ d + 3) (hb : b ≤ d + 3) :
    Valid l (dpa d a) (dpd d a) ∧ (DAdj d a b → TAdj (dpa d a) (dpd d a) (dpa d b) (dpd d b)) ∧
    (Same (dpa d a) (dpd d a) (dpa d b) (dpd d b) → a = b) := by
  unfold Valid DAdj TAdj Same dpa dpd
  (repeat' split) <;> refine ⟨by omega, by omega, by omega⟩

/-- Two branch points (or a vertex of degree 4) give `D̃`: the vertex `v` is joined to the
vertex at depth `d < l 0` of arm `0`, and arms `1`, `2` are non-empty. -/
theorem TRep.dtilde_embF (h : TRep n A l G) (hsymm : ∀ x y, A x y = A y x) {d v : Nat}
    (hl : d < l 0) (h1 : 1 ≤ l 1) (h2 : 1 ≤ l 2) (hvn : v < n) (hvS : ¬ InS l G v)
    (hatt : 1 ≤ A (G 0 d) v) :
    EmbF n A (dtilde d) (fun c => if c ≤ d + 3 then G (dpa d c) (dpd d c) else v) := by
  have hm : (dtilde d).m = d + 5 := rfl
  refine ⟨fun a ha => ?_, fun a ha b hb he => ?_, fun a ha b hb => ?_⟩
  · dsimp only; split
    · exact h.lt _ _ (dpos_arith hl h1 h2 (by omega) (by omega) (b := a)).1
    · exact hvn
  · rw [hm] at ha hb
    dsimp only at he
    by_cases ha' : a ≤ d + 3 <;> by_cases hb' : b ≤ d + 3 <;>
      simp only [ha', hb', if_true, if_false] at he
    · have := dpos_arith hl h1 h2 ha' hb'
      exact this.2.2 (h.inj _ _ _ _ this.1 (dpos_arith hl h1 h2 hb' hb').1 he)
    · exact absurd ⟨_, _, (dpos_arith hl h1 h2 ha' ha').1, he⟩ hvS
    · exact absurd ⟨_, _, (dpos_arith hl h1 h2 hb' hb').1, he.symm⟩ hvS
    · omega
  · rw [hm] at ha hb
    rw [dtilde_adj]
    split
    · rename_i hD
      dsimp only
      by_cases ha' : a ≤ d + 3 <;> by_cases hb' : b ≤ d + 3 <;>
        simp only [ha', hb', if_true, if_false]
      · have := dpos_arith hl h1 h2 ha' hb'
        rw [h.adj _ _ _ _ this.1 (dpos_arith hl h1 h2 hb' hb').1, if_pos (this.2.1 hD)]
        exact Nat.le_refl _
      · have hb4 : b = d + 4 := by omega
        have had : a = d := by unfold DAdj at hD; omega
        subst had
        have e1 : dpa a a = 0 := by simp [dpa]
        have e2 : dpd a a = a := by simp [dpd]
        rw [e1, e2]; exact hatt
      · have ha4 : a = d + 4 := by omega
        have hbd : b = d := by unfold DAdj at hD; omega
        subst hbd
        have e1 : dpa b b = 0 := by simp [dpa]
        have e2 : dpd b b = b := by simp [dpd]
        rw [e1, e2, hsymm]; exact hatt
      · unfold DAdj at hD; omega
    · exact Nat.zero_le _

end
section
variable {n : Nat} {A : Nat → Nat → Nat} {l : Nat → Nat} {G : Nat → Nat → Nat}

/-! ## Arms bookkeeping -/

theorem perm3_0 (i j k : Nat) : perm3 i j k 0 = i := rfl
theorem perm3_1 (i j k : Nat) : perm3 i j k 1 = j := rfl
theorem perm3_2 (i j k : Nat) : perm3 i j k 2 = k := rfl

theorem perm_sum {i j k : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : l i + l j + l k = l 0 + l 1 + l 2 := by
  rcases arm_cases hi with rfl | rfl | rfl <;> rcases arm_cases hj with rfl | rfl | rfl <;>
    rcases arm_cases hk with rfl | rfl | rfl <;> omega

theorem perm_valid {i j k : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3) {a e : Nat}
    (h : Valid (fun a => l (perm3 i j k a)) a e) : Valid l (perm3 i j k a) e :=
  ⟨perm3_lt hi hj hk a, h.2⟩

theorem perm_notInS {i j k v : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (h : ¬ InS l G v) : ¬ InS (fun a => l (perm3 i j k a)) (fun a d => G (perm3 i j k a) d) v :=
  fun h' => h (InS.transport _ (fun a _ => perm3 i j k a) (fun _ d => d)
    (fun _ _ hv => perm_valid hi hj hk hv) h')

theorem perm_cover {i j k : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hcov : ∀ x < n, InS l G x) :
    ∀ x < n, InS (fun a => l (perm3 i j k a)) (fun a d => G (perm3 i j k a) d) x := by
  intro x hx
  obtain ⟨a, e, hv, rfl⟩ := hcov x hx
  have : a = i ∨ a = j ∨ a = k := by have := hv.1; omega
  rcases this with rfl | rfl | rfl
  · exact ⟨0, e, ⟨by omega, hv.2⟩, rfl⟩
  · exact ⟨1, e, ⟨by omega, hv.2⟩, rfl⟩
  · exact ⟨2, e, ⟨by omega, hv.2⟩, rfl⟩

/-- The two arms other than `i`. -/
def oth1 (i : Nat) : Nat := if i = 0 then 1 else 0
def oth2 (i : Nat) : Nat := if i = 2 then 1 else 2

theorem oth_facts {i : Nat} (hi : i < 3) :
    oth1 i < 3 ∧ oth2 i < 3 ∧ i ≠ oth1 i ∧ i ≠ oth2 i ∧ oth1 i ≠ oth2 i := by
  unfold oth1 oth2; rcases arm_cases hi with rfl | rfl | rfl <;> simp

/-! ## A vertex outside a T-shaped tree -/

theorem two_attach_core (hsymm : ∀ x y, A x y = A y x) (hna : NoAff n A)
    (h : TRep n A l G) {v i j k qa d e : Nat} (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hqa : qa < 2) (hvn : v < n)
    (hvS : ¬ InS l G v)
    (hp : Valid l i d) (hq : Valid l (perm3 i j k qa) e)
    (hpq : ¬ Same i d (perm3 i j k qa) e)
    (h1 : 1 ≤ A (G i d) v) (h2 : 1 ≤ A (G (perm3 i j k qa) e) v) : False := by
  have hT := h.perm hi hj hk hij hik hjk
  have hvS' := perm_notInS (G := G) hi hj hk hvS
  have hp' : Valid (fun a => l (perm3 i j k a)) 0 d := ⟨by omega, hp.2⟩
  have hq' : Valid (fun a => l (perm3 i j k a)) qa e := ⟨by omega, hq.2⟩
  obtain ⟨tp, htp, hsp⟩ := line_cover hp' (Or.inl (by omega))
  obtain ⟨tq, htq, hsq⟩ := line_cover hq' (Or.inl (by omega))
  obtain ⟨hw, hinj, hvl⟩ := hT.line
  have hGp := hT.eq_of_same (hvl tp htp) hp' hsp
  have hGq := hT.eq_of_same (hvl tq htq) hq' hsq
  simp only [perm3_0] at hGp hGq
  have hne : tp ≠ tq := by
    intro heq; subst heq
    exact hpq (h.inj _ _ _ _ hp hq (hGp.symm.trans hGq))
  have hwv := fun x (hx : x ≤ _) (he : _ = v) => hvS' ⟨_, _, hvl x hx, he⟩
  have hwn := fun x (hx : x ≤ _) => hT.lt _ _ (hvl x hx)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hna.cycle (by omega) (cycle_line_embF hsymm _ hlt htq hw hinj hwv hwn hvn
      (by rw [hGp]; exact h1) (by rw [hGq]; exact h2))
  · exact hna.cycle (by omega) (cycle_line_embF hsymm _ hlt htp hw hinj hwv hwn hvn
      (by rw [hGq]; exact h2) (by rw [hGp]; exact h1))

/-- `v` outside the tree cannot be joined to two different tree vertices (cycle). -/
theorem two_attach_false (hsymm : ∀ x y, A x y = A y x) (hna : NoAff n A)
    (h : TRep n A l G) {v i d j e : Nat} (hvn : v < n) (hvS : ¬ InS l G v)
    (hp : Valid l i d) (hq : Valid l j e) (hpq : ¬ Same i d j e)
    (h1 : 1 ≤ A (G i d) v) (h2 : 1 ≤ A (G j e) v) : False := by
  have hi := hp.1
  have hj := hq.1
  by_cases hji : j = i
  · subst hji
    have := oth_facts hi
    exact two_attach_core hsymm hna h hi this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2
      (qa := 0) (by omega) hvn hvS hp hq hpq h1 h2
  · exact two_attach_core hsymm hna h hi hj (k := 3 - j - i) (by omega) (Ne.symm hji)
      (by omega) (by omega) (qa := 1) (by omega) hvn hvS hp hq hpq h1 h2

/-- If `v` is attached to the tree, it is attached by a single edge to a single vertex. -/
theorem unique_attach (hsymm : ∀ x y, A x y = A y x) (hloop : ∀ x < n, A x x ≠ 1)
    (hna : NoAff n A) (h : TRep n A l G) {v i d : Nat} (hvn : v < n) (hvS : ¬ InS l G v)
    (hp : Valid l i d) (hpos : 0 < A (G i d) v) : Att A l G v i d ∧ A v v = 0 := by
  have hvv : A v v = 0 := by
    have := hloop v hvn
    by_cases h2 : 2 ≤ A v v
    · exact (hna.cycle (by omega) (cycle1_embF hvn h2)).elim
    · omega
  refine ⟨fun j e hq => ?_, hvv⟩
  have hle : ∀ j e, Valid l j e → A (G j e) v ≤ 1 := by
    intro j e hq
    by_cases h2 : 2 ≤ A (G j e) v
    · have hne : G j e ≠ v := fun he => hvS ⟨_, _, hq, he⟩
      exact (hna.cycle (by omega) (cycle2_embF hsymm (h.lt _ _ hq) hvn hne h2)).elim
    · omega
  by_cases hs : Same j e i d
  · rw [if_pos hs, h.eq_of_same hq hp hs]
    have := hle i d hp; omega
  · rw [if_neg hs]
    by_cases h1 : 1 ≤ A (G j e) v
    · exact (two_attach_false hsymm hna h hvn hvS hq hp hs h1 hpos).elim
    · omega

/-- **Extension step.** A vertex `v` outside a T-shaped tree, adjacent to it, extends it to a
larger T-shaped tree (or an affine pattern embeds). -/
theorem extend_step (hsymm : ∀ x y, A x y = A y x) (hloop : ∀ x < n, A x x ≠ 1)
    (hna : NoAff n A) (h : TRep n A l G) {v i d : Nat} (hvn : v < n) (hvS : ¬ InS l G v)
    (hp : Valid l i d) (hpos : 0 < A (G i d) v) :
    ∃ l' G', TRep n A l' G' ∧ l' 0 + l' 1 + l' 2 = l 0 + l 1 + l 2 + 1 := by
  obtain ⟨hatt, hvv⟩ := unique_attach hsymm hloop hna h hvn hvS hp hpos
  have hi := hp.1
  have ext_sum : ∀ (l : Nat → Nat) (i : Nat), i < 3 →
      ext l i 0 + ext l i 1 + ext l i 2 = l 0 + l 1 + l 2 + 1 := by
    intro l i hi; unfold ext; rcases arm_cases hi with rfl | rfl | rfl <;> simp <;> omega
  by_cases hd : d = l i
  · -- grow arm `i` at its end
    subst hd
    exact ⟨_, _, h.extend hsymm hi hvn hvS hvv hatt, ext_sum l i hi⟩
  have hd' : d < l i := by have := hp.2; omega
  obtain ⟨hj, hk, hij, hik, hjk⟩ := oth_facts hi
  by_cases h12 : 1 ≤ l (oth1 i) ∧ 1 ≤ l (oth2 i)
  · -- two branch points / a vertex of degree four: `D̃`
    exfalso
    have hT := h.perm hi hj hk hij hik hjk
    have hvS' := perm_notInS (G := G) hi hj hk hvS
    have hA : 1 ≤ A (G i d) v := hpos
    exact hna.dtilde (hT.dtilde_embF hsymm hd' h12.1 h12.2 hvn hvS' hA)
  -- an empty arm `k`: move the centre to the attachment vertex and grow arm `k`
  obtain ⟨k, j, hk3, hj3, hki, hkj, hij', hk0⟩ : ∃ k j, k < 3 ∧ j < 3 ∧ k ≠ i ∧ k ≠ j ∧
      i ≠ j ∧ l k = 0 := by
    by_cases h1 : l (oth1 i) = 0
    · exact ⟨oth1 i, oth2 i, hj, hk, Ne.symm hij, hjk, hik, h1⟩
    · exact ⟨oth2 i, oth1 i, hk, hj, Ne.symm hik, Ne.symm hjk, hij, by omega⟩
  have hT := h.perm hk3 hi hj3 hki hkj hij'
  have hvS' := perm_notInS (G := G) hk3 hi hj3 hvS
  have hatt' : Att A (fun a => l (perm3 k i j a)) (fun a e => G (perm3 k i j a) e) v 1 d :=
    hatt.transport _ (fun a _ => perm3 k i j a) (fun _ e => e)
      (fun _ _ hv => perm_valid hk3 hi hj3 hv)
      (fun a e hv => by
        have := perm3_inj hki hkj hij' (a := a) (b := 1) hv.1 (by omega)
        unfold Same; rw [perm3_1] at this; rw [this])
  have h0 : (fun a => l (perm3 k i j a)) 0 = 0 := hk0
  have hd1 : d ≤ (fun a => l (perm3 k i j a)) 1 := Nat.le_of_lt hd'
  have hS := hT.shift h0 hd1
  have hvS'' : ¬ InS (shiftL (fun a => l (perm3 k i j a)) d)
      (fun a e => G (perm3 k i j (shiftA d a e)) (shiftD d a e)) v :=
    fun h' => hvS' (InS.transport _ _ _ (fun _ _ hv => shift_valid h0 hd1 hv) h')
  have hatt'' := hatt'.transport (shiftL (fun a => l (perm3 k i j a)) d) (shiftA d) (shiftD d)
    (fun _ _ hv => shift_valid h0 hd1 hv) (fun _ _ hv => shift_att_same h0 hd1 hv)
  have hl0 : shiftL (fun a => l (perm3 k i j a)) d 0 = 0 := by simp [shiftL]; exact hk0
  have hatt3 : Att A (shiftL (fun a => l (perm3 k i j a)) d)
      (fun a e => G (perm3 k i j (shiftA d a e)) (shiftD d a e)) v 0
      (shiftL (fun a => l (perm3 k i j a)) d 0) := by rw [hl0]; exact hatt''
  refine ⟨_, _, hS.extend hsymm (i := 0) (by omega) hvn hvS'' hvv hatt3, ?_⟩
  rw [ext_sum _ 0 (by omega)]
  have := perm_sum (l := l) hk3 hi hj3 hki hkj hij'
  simp only [shiftL, perm3]
  simp
  omega

end
section
variable {n : Nat} {A : Nat → Nat → Nat} {l : Nat → Nat} {G : Nat → Nat → Nat}

/-! ## Growing a spanning T-shaped tree -/

theorem lsum_map_one (vs : List Nat) : lsum (vs.map fun _ => 1) = vs.length := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [lsum_cons, ih]; omega

theorem fsum_one (n : Nat) : fsum n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, ih]

/-- Pigeonhole: a duplicate-free list of vertices `< n` has length `≤ n`. -/
theorem nodup_length_le (vs : List Nat) (hnd : vs.Nodup) (hlt : ∀ v ∈ vs, v < n) :
    vs.length ≤ n := by
  have := lsum_add_fsum_compl n vs hnd hlt (fun _ => 1)
  rw [lsum_map_one, fsum_one] at this
  omega

theorem TRep.size_le (h : TRep n A l G) : 1 + l 0 + l 1 + l 2 ≤ n := by
  have he := (h.std_embF (fun _ => 1)).embeds
  have := nodup_length_le _ he.2.1 he.2.2.1
  rw [he.1] at this
  exact this

/-- The one-vertex tree. -/
theorem trep_base (hn : 0 < n) (h00 : A 0 0 = 0) : TRep n A (fun _ => 0) (fun _ _ => 0) where
  lt _ _ _ := hn
  centre _ _ := rfl
  inj i d j e hi hj _ := Or.inl ⟨by have := hi.2; simp at this; omega,
    by have := hj.2; simp at this; omega⟩
  adj i d j e hi hj := by
    have h1 := hi.2; have h2 := hj.2; simp at h1 h2
    rw [h00, if_neg]; unfold TAdj; omega

/-- Along a walk from inside to outside a vertex set there is an edge leaving it. -/
theorem exit_edge (S : Nat → Prop) {u w : Nat} (hr : Reach A u w) (hu : S u) (hw : ¬ S w) :
    ∃ x y, S x ∧ ¬ S y ∧ 0 < A x y := by
  induction hr with
  | refl => exact absurd hu hw
  | @step j k _ hjk ih =>
      by_cases hj : S j
      · exact ⟨j, k, hj, hw, hjk⟩
      · exact ih hj

theorem grow (hsymm : ∀ x y, A x y = A y x) (hloop : ∀ x < n, A x x ≠ 1)
    (hsupp : Supported n A) (hconn : Connected n A) (hna : NoAff n A) :
    ∀ k, ∀ (l : Nat → Nat) (G : Nat → Nat → Nat), TRep n A l G →
      n - (1 + l 0 + l 1 + l 2) = k →
      ∃ l' G', TRep n A l' G' ∧ ∀ j < n, InS l' G' j := by
  intro k
  induction k with
  | zero =>
      intro l G h hk
      refine ⟨l, G, h, fun j hj => Classical.byContradiction fun hjS => ?_⟩
      have hv0 : Valid l 0 0 := ⟨by omega, Nat.zero_le _⟩
      obtain ⟨x, y, ⟨a, e, hv, rfl⟩, hy, hxy⟩ :=
        exit_edge (InS l G) (hconn _ j (h.lt 0 0 hv0) hj) ⟨0, 0, hv0, rfl⟩ hjS
      obtain ⟨l', G', h', hs⟩ := extend_step hsymm hloop hna h (hsupp _ _ hxy).2 hy hv hxy
      have := h'.size_le
      omega
  | succ k ih =>
      intro l G h hk
      by_cases hcov : ∀ j < n, InS l G j
      · exact ⟨l, G, h, hcov⟩
      · have : ∃ j, j < n ∧ ¬ InS l G j :=
          Classical.byContradiction fun hne => hcov fun j hj =>
            Classical.byContradiction fun hjS => hne ⟨j, hj, hjS⟩
        obtain ⟨j, hj, hjS⟩ := this
        have hv0 : Valid l 0 0 := ⟨by omega, Nat.zero_le _⟩
        obtain ⟨x, y, ⟨a, e, hv, rfl⟩, hy, hxy⟩ :=
          exit_edge (InS l G) (hconn _ j (h.lt 0 0 hv0) hj) ⟨0, 0, hv0, rfl⟩ hjS
        obtain ⟨l', G', h', hs⟩ := extend_step hsymm hloop hna h (hsupp _ _ hxy).2 hy hv hxy
        have := h'.size_le
        exact ih l' G' h' (by omega)

/-! ## Reading off the Dynkin diagram -/

theorem sorted_arms (l : Nat → Nat) : ∃ i j k, i < 3 ∧ j < 3 ∧ k < 3 ∧ i ≠ j ∧ i ≠ k ∧
    j ≠ k ∧ l i ≤ l j ∧ l j ≤ l k := by
  by_cases h01 : l 0 ≤ l 1 <;> by_cases h12 : l 1 ≤ l 2 <;> by_cases h02 : l 0 ≤ l 2
  all_goals first
    | exact ⟨0, 1, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨0, 2, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨1, 0, 2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨1, 2, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 0, 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨2, 1, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A spanning T-shaped tree with sorted arms `1 ≤ p ≤ q ≤ r` and no affine subgraph is
`D` or `E`. -/
theorem classify_sorted (hna : NoAff n A) (h : TRep n A l G) (hcov : ∀ j < n, InS l G j)
    (h0 : 1 ≤ l 0) (h01 : l 0 ≤ l 1) (h12 : l 1 ≤ l 2) :
    ∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs := by
  have hiso := h.std_isoF hcov
  by_cases h2 : 2 ≤ l 0
  · exfalso
    exact hna.e6t ((h.restrict (fun _ => 2) (fun i hi => by
      rcases arm_cases hi with rfl | rfl | rfl <;> (try simp) <;> omega)).std_embF e6t.δ)
  have hl0 : l 0 = 1 := by omega
  by_cases hq1 : l 1 = 1
  · have : tri 1 1 (l 2 + 3 - 3) = tri (l 0) (l 1) (l 2) := by
      rw [hl0, hq1, Nat.add_sub_cancel]
    have hI := hiso.isoTo
    rw [← this] at hI
    exact ⟨_, _, Or.inr (Or.inl ⟨l 2 + 3, by omega, rfl⟩), hI⟩
  by_cases hq3 : 3 ≤ l 1
  · exfalso
    exact hna.e7t ((h.restrict (fun i => if i = 0 then 1 else 3) (fun i hi => by
      rcases arm_cases hi with rfl | rfl | rfl <;> simp <;> omega)).std_embF e7t.δ)
  have hl1 : l 1 = 2 := by omega
  by_cases hr5 : 5 ≤ l 2
  · exfalso
    exact hna.e8t ((h.restrict (fun i => if i = 0 then 1 else if i = 1 then 2 else 5)
      (fun i hi => by
        rcases arm_cases hi with rfl | rfl | rfl <;> simp <;> omega)).std_embF e8t.δ)
  have hP : tri (l 0) (l 1) (l 2) = tri 1 2 (l 2) := by rw [hl0, hl1]
  refine ⟨_, _, ?_, hiso.isoTo⟩
  rw [hP]
  have : l 2 = 2 ∨ l 2 = 3 ∨ l 2 = 4 := by omega
  rcases this with h | h | h <;> rw [h]
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- **Graph-theoretic core (Q2).** A spanning T-shaped tree in a quiver without affine
subgraphs is a finite ADE diagram. -/
theorem classify_tree (hna : NoAff n A) (h : TRep n A l G) (hcov : ∀ j < n, InS l G j) :
    ∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs := by
  by_cases hempty : ∃ i, i < 3 ∧ l i = 0
  · obtain ⟨i, hi, hi0⟩ := hempty
    obtain ⟨hj, hk, hij, hik, hjk⟩ := oth_facts hi
    have hT := h.perm hj hk hi hjk (Ne.symm hij) (Ne.symm hik)
    have hcov' := perm_cover hj hk hi hjk (Ne.symm hij) (Ne.symm hik) hcov
    exact ⟨_, _, Or.inl ⟨_, by omega, rfl⟩, (hT.path_isoF hi0 hcov').isoTo⟩
  · obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk, hle1, hle2⟩ := sorted_arms l
    have hT := h.perm hi hj hk hij hik hjk
    have hcov' := perm_cover hi hj hk hij hik hjk hcov
    have : 1 ≤ l i := by
      by_cases h' : l i = 0
      · exact absurd ⟨i, hi, h'⟩ hempty
      · omega
    exact classify_sorted hna hT hcov' this hle1 hle2

end
/-! ## The main theorem -/

/-- Exact balance transported to the pattern along an isomorphism. -/
theorem balance_transfer {n : Nat} {A : Nat → Nat → Nat} {N : Nat → Nat} {P : Pattern}
    {vs : List Nat} (hiso : IsoTo n A P vs)
    (hex : ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i) :
    ∀ a < P.m, fsum P.m (fun b => P.adj a b * N (vs.getD b 0)) = 2 * N (vs.getD a 0) := by
  obtain ⟨hlen, hnd, hlt, hall, hadj⟩ := hiso
  intro a ha
  have hi : vs.getD a 0 < n := hlt _ (getD_mem vs a (by omega))
  have hc := lsum_add_fsum_compl n vs hnd hlt (fun j => A (vs.getD a 0) j * N j)
  have hz : fsum n (fun j => if j ∈ vs then 0 else A (vs.getD a 0) j * N j) = 0 := by
    have : fsum n (fun j => if j ∈ vs then 0 else A (vs.getD a 0) j * N j) =
        fsum n (fun _ => 0) := by
      apply fsum_congr; intro j hj; rw [if_pos (hall j hj)]
    rw [this, fsum_zero_fun]
  rw [hz, Nat.add_zero, lsum_map_eq_fsum, hlen, hex _ hi] at hc
  rw [← hc]
  apply fsum_congr; intro b hb; rw [hadj a b ha hb]

end Graph

open Graph in
/-- **Q2/Q3 main theorem.** `classification_balanced` (Pattern.lean) with the extra hypothesis
`hloop : A i i ≠ 1`, i.e. loops are counted with multiplicity two (`A i i = 2·#loops`, as in
the conventions of `Rigidity.lean`). Without it the statement is false: the one-vertex quiver
with `A 0 0 = 1`, `N 0 = 1` is connected and balanced (`1 ≤ 2`) but neither finite (the path
`A₁` has `adj 0 0 = 0`) nor affine (`Ã₀` has `adj 0 0 = 2`); see
`classification_balanced_counterexample`. -/
theorem classification_balanced' (n : Nat) (A : Nat → Nat → Nat) (N : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i)
    (hloop : ∀ i < n, A i i ≠ 1) :
    (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨
    (∃ P vs, IsAffineADE P ∧ IsoTo n A P vs ∧
      (∃ k, 0 < k ∧ ∀ a < P.m, N (vs.getD a 0) = k * P.δ a) ∧
      ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i) := by
  by_cases hex : ∃ P vs, IsAffineADE P ∧ Embeds n A P vs
  · obtain ⟨P, vs, hP, hemb⟩ := hex
    have hPa : P.IsAffine ∧ 0 < P.m := by
      rcases hP with ⟨m, hm, rfl⟩ | ⟨L, rfl⟩ | rfl | rfl | rfl
      · exact ⟨cycle_isAffine m hm, hm⟩
      · exact ⟨dtilde_isAffine L, by simp [dtilde]⟩
      · exact ⟨e6t_isAffine, by decide⟩
      · exact ⟨e7t_isAffine, by decide⟩
      · exact ⟨e8t_isAffine, by decide⟩
    obtain ⟨hiso, hexact⟩ :=
      embedded_rigidity n A N hsupp hconn hN hbal P hPa.1 hPa.2 vs hemb
    refine Or.inr ⟨P, vs, hP, hiso, ?_, hexact⟩
    have hpos : ∀ a < P.m, 0 < N (vs.getD a 0) := fun a ha =>
      hN _ (hiso.2.2.1 _ (getD_mem vs a (by rw [hiso.1]; exact ha)))
    have hb := balance_transfer hiso hexact
    rcases hP with ⟨m, hm, rfl⟩ | ⟨L, rfl⟩ | rfl | rfl | rfl
    · exact labels_cycle m hm _ hpos hb
    · exact labels_dtilde L _ hpos hb
    · exact labels_e6t _ hpos hb
    · exact labels_e7t _ hpos hb
    · exact labels_e8t _ hpos hb
  · left
    have hna : NoAff n A := fun P vs hP he => hex ⟨P, vs, hP, he⟩
    have h00 : A 0 0 = 0 := by
      have := hloop 0 hn
      by_cases h2 : 2 ≤ A 0 0
      · exact (hna.cycle (by omega) (cycle1_embF hn h2)).elim
      · omega
    obtain ⟨l, G, h, hcov⟩ := grow hsymm hloop hsupp hconn hna _ _ _ (trep_base hn h00) rfl
    exact classify_tree hna h hcov

/-- The hypothesis `hloop` of `classification_balanced'` cannot be dropped: the one-vertex
quiver with `A 0 0 = 1` is a counterexample. -/
theorem classification_balanced_counterexample :
    ¬ ∀ (n : Nat) (A : Nat → Nat → Nat) (N : Nat → Nat),
      0 < n → (∀ i j, A i j = A j i) → Supported n A → Connected n A →
      (∀ i < n, 0 < N i) → (∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i) →
      (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨
      (∃ P vs, IsAffineADE P ∧ IsoTo n A P vs) := by
  intro h
  let A : Nat → Nat → Nat := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  have hsupp : Supported 1 A := fun i j hij => by
    simp only [A] at hij; split at hij <;> omega
  have hc : Connected 1 A := fun i j hi hj => by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; exact Reach.refl 0
  -- any isomorphism onto this quiver is from a one-vertex pattern with `adj 0 0 = 1`
  have key : ∀ P vs, IsoTo 1 A P vs → P.m = 1 ∧ P.adj 0 0 = 1 := by
    intro P vs ⟨hlen, hnd, hlt, hall, hadj⟩
    have h1 := Graph.nodup_length_le vs hnd hlt
    have h0 : 0 < vs.length := by
      cases vs with
      | nil => exact absurd (hall 0 (by omega)) (by simp)
      | cons _ _ => simp
    have hm : P.m = 1 := by omega
    have hv : vs.getD 0 0 = 0 := by
      have := hlt _ (getD_mem vs 0 h0); omega
    refine ⟨hm, ?_⟩
    have := hadj 0 0 (by omega) (by omega)
    rw [hv] at this
    simp [A] at this
    exact this.symm
  rcases h 1 A (fun _ => 1) (by decide) (fun i j => by simp only [A]; split <;> split <;> omega)
    hsupp hc (fun _ _ => Nat.one_pos) (fun i hi => by
      have : i = 0 := by omega
      subst this; simp [fsum_succ, A]) with ⟨P, vs, hP, hiso⟩ | ⟨P, vs, hP, hiso⟩
  · obtain ⟨hm, hadj⟩ := key P vs hiso
    rcases hP with ⟨k, _, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · simp [path] at hm; subst hm
      rw [Graph.path_adj] at hadj; simp at hadj
    · simp [tri] at hm; omega
    · simp [tri] at hm
    · simp [tri] at hm
    · simp [tri] at hm
  · obtain ⟨hm, hadj⟩ := key P vs hiso
    rcases hP with ⟨k, _, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl | rfl
    · simp [cycle] at hm; subst hm
      have : (cycle 1).adj 0 0 = 2 := by decide
      omega
    · simp [dtilde] at hm
    · simp [e6t, tri] at hm
    · simp [e7t, tri] at hm
    · simp [e8t, tri] at hm

/-! ## The main theorem -/

/-- **Classification of balanced quivers (rank-free, size-free).**
A connected quiver with symmetric multiplicities `A` (loops counted twice: `A i i` even) and
positive labels `N` satisfying the balance inequality `∑ⱼ A i j N j ≤ 2 N i` is isomorphic to
a finite ADE diagram, or to an affine ADE diagram, in which case `N = k δ` and the balance is
exact (no fundamentals).

Physically: an SU(Nᵢ) quiver with bifundamentals, adjoints and fundamentals is conformal iff
it is of finite ADE shape with `fᵢ = 2Nᵢ - ∑ⱼ Aᵢⱼ Nⱼ` fundamentals, or of affine ADE shape
with `N = kδ` and no fundamentals. -/
theorem classification_balanced (n : Nat) (A : Nat → Nat → Nat) (N : Nat → Nat)
    (hn : 0 < n) (hsymm : ∀ i j, A i j = A j i)
    (hsupp : Supported n A) (hconn : Connected n A)
    (hloop : ∀ i < n, A i i % 2 = 0)
    (hN : ∀ i < n, 0 < N i)
    (hbal : ∀ i < n, fsum n (fun j => A i j * N j) ≤ 2 * N i) :
    (∃ P vs, IsFiniteADE P ∧ IsoTo n A P vs) ∨
    (∃ P vs, IsAffineADE P ∧ IsoTo n A P vs ∧
      (∃ k, 0 < k ∧ ∀ a < P.m, N (vs.getD a 0) = k * P.δ a) ∧
      ∀ i < n, fsum n (fun j => A i j * N j) = 2 * N i) :=
  classification_balanced' n A N hn hsymm hsupp hconn hN hbal
    (fun i hi h => by have := hloop i hi; omega)

end N2.Quiver

