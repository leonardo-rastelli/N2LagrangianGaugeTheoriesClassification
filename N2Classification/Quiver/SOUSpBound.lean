import N2Classification.Quiver.SOUSp

/-!
# Q5 (b): uniform label bound for non-Dynkin SO–USp quivers

Strategy (no rooted-tree infrastructure is needed):

1. **Exit lemma** (local, per affine core): if `D̃`/`Ẽ` embeds and `w` is an outside vertex
   adjacent to the core vertex `φ a`, then `y_w ≤ y_{φ a}`.
2. **Core bound** (local): if the embedding is not an isomorphism, every core label is
   `≤ 42` (`Ẽ₈`: `42`, `Ẽ₇`: `30`, `D̃`: `≤ 18`).
3. **Layers** (global, generic): at every vertex with two distinct neighbours the reduced
   labels are concave (`y_x + y_x' ≤ 2 y_z`), so the outward increments along BFS layers
   around the core can only decrease; by (1) the first one is `≤ 0`, hence labels never
   increase away from the core and are bounded by (2).

The local statements are proved on an abstract *local model* `Loc` (the balance at each
pattern vertex, keeping track of the excess load `X` and the excess degree `Z` coming from
edges not in the pattern), obtained from the quiver by `loc_of`.
-/

namespace N2.Quiver
namespace SOUSpBound

open Shifted SOUSp

/-! ## Sums over neighbour lists -/

theorem lsum_le_fsum {n : Nat} (xs : List Nat) (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < n)
    (g : Nat → Nat) : lsum (xs.map g) ≤ fsum n g := by
  have := lsum_add_fsum_compl n xs hnd hlt g; omega

theorem lsum_map_le {α : Type} (l : List α) {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    lsum (l.map f) ≤ lsum (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      simp only [List.map_cons, lsum_cons]
      have := h x List.mem_cons_self
      have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      omega

/-- One entry with coefficient at least `2`. -/
theorem lsum_map_le_two {α : Type} (l : List α) {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x)
    {x₀ : α} (hx₀ : x₀ ∈ l) (h₀ : 2 * f x₀ ≤ g x₀) :
    lsum (l.map f) + f x₀ ≤ lsum (l.map g) := by
  induction l with
  | nil => simp at hx₀
  | cons x xs ih =>
      simp only [List.map_cons, lsum_cons]
      rcases List.mem_cons.mp hx₀ with rfl | hm
      · have := lsum_map_le xs (fun z hz => h z (List.mem_cons_of_mem _ hz)); omega
      · have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hm
        have := h x List.mem_cons_self; omega

theorem lsum_length {α : Type} (l : List α) : lsum (l.map fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lsum_cons, List.length_cons, ih]; omega

theorem nodup_map_of_inj {l : List Nat} {f : Nat → Nat} (hnd : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2
        (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      have := hinj b (List.mem_cons_of_mem _ hb) x List.mem_cons_self he
      exact hx (this ▸ hb)

variable {n : Nat} {A : Nat → Nat → Nat} {t : Nat → Bool} {d : Nat → Nat}

/-- **Concavity** at a vertex with two distinct neighbours. -/
theorem Q.conc (h : Q n A t d) {z x x' : Nat} (hz : z < n) (hx : x < n) (hx' : x' < n)
    (hne : x ≠ x') (h1 : 0 < A z x) (h2 : 0 < A z x') :
    y t d x + y t d x' ≤ 2 * y t d z := by
  have hnd : [x, x'].Nodup := by simp [hne]
  have hlt : ∀ v ∈ [x, x'], v < n := by
    intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
  have hl := lsum_le_fsum [x, x'] hnd hlt (fun j => A z j * y t d j)
  have hd := lsum_le_fsum [x, x'] hnd hlt (fun j => A z j)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum] at hl hd
  have e1 : y t d x ≤ A z x * y t d x := Nat.le_mul_of_pos_left _ h1
  have e2 : y t d x' ≤ A z x' * y t d x' := Nat.le_mul_of_pos_left _ h2
  have hs := h.shifted_y z hz
  have hdeg : deg n A z = fsum n (fun j => A z j) := rfl
  unfold cpy cmd at hs
  cases ht : t z
  · simp only [ht, Bool.false_eq_true, if_false] at hs; omega
  · simp only [ht, if_true] at hs; omega

/-- Every neighbour `w` of `u` satisfies `y_u ≤ 2 y_w + 2`, and `y_u ≤ 2 y_w` if `w` is SO. -/
theorem Q.nbr_le (h : Q n A t d) (hsymm : ∀ i j, A i j = A j i) {u w : Nat} (hu : u < n)
    (hw : w < n) (h1 : 0 < A u w) :
    y t d u ≤ 2 * y t d w + (if t w then 0 else 2) := by
  have hl := lsum_le_fsum [u] (by simp) (by simpa using hu) (fun j => A w j * y t d j)
  have hd := lsum_le_fsum [u] (by simp) (by simpa using hu) (fun j => A w j)
  simp only [List.map_cons, List.map_nil, lsum_cons, lsum] at hl hd
  rw [hsymm] at h1
  have e1 : y t d u ≤ A w u * y t d u := Nat.le_mul_of_pos_left _ h1
  have hs := h.shifted_y w hw
  have hdeg : deg n A w = fsum n (fun j => A w j) := rfl
  unfold cpy cmd at hs
  cases ht : t w
  · simp only [ht, Bool.false_eq_true, if_false] at hs ⊢; omega
  · simp only [ht, if_true] at hs ⊢; omega

/-! ## Layers around a vertex set -/

/-- `Lay S j x`: `x` is at distance `≤ j` from `S`. -/
def Lay (n : Nat) (A : Nat → Nat → Nat) (S : Nat → Prop) : Nat → Nat → Prop
  | 0, x => S x
  | j + 1, x => Lay n A S j x ∨ ∃ z, z < n ∧ Lay n A S j z ∧ 0 < A z x

theorem lay_step {S : Nat → Prop} (hsymm : ∀ i j, A i j = A j i) (Y : Nat → Nat)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z)
    (hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      Y x + Y x' ≤ 2 * Y z) :
    ∀ j x z, x < n → z < n → ¬ Lay n A S j x → Lay n A S j z → 0 < A z x → Y x ≤ Y z := by
  intro j
  induction j with
  | zero => intro x z hx hz hnx hz' hA; exact hexit z x hz hx hz' hnx hA
  | succ j ih =>
      intro x z hx hz hnx hz' hA
      have hnz : ¬ Lay n A S j z := fun h => hnx (Or.inr ⟨z, hz, h, hA⟩)
      rcases hz' with h0 | ⟨z', hz'n, hz'L, hA'⟩
      · exact absurd h0 hnz
      · have e1 := ih z z' hz hz'n hnz hz'L hA'
        have hne : x ≠ z' := fun he => hnx (Or.inl (he ▸ hz'L))
        have e2 := hconc z x z' hz hx hz'n hne hA (by rw [hsymm]; exact hA')
        omega

theorem lay_bound {S : Nat → Prop} (hsymm : ∀ i j, A i j = A j i) (Y : Nat → Nat) (C : Nat)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z)
    (hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      Y x + Y x' ≤ 2 * Y z)
    (hcore : ∀ z < n, S z → Y z ≤ C) :
    ∀ j x, x < n → Lay n A S j x → Y x ≤ C := by
  intro j
  induction j with
  | zero => intro x hx h; exact hcore x hx h
  | succ j ih =>
      intro x hx h
      by_cases hj : Lay n A S j x
      · exact ih x hx hj
      · rcases h with h | ⟨z, hz, hzL, hA⟩
        · exact absurd h hj
        · have := lay_step hsymm Y hexit hconc j x z hx hz hj hzL hA
          have := ih z hz hzL; omega

theorem lay_reach {S : Nat → Prop} (hsupp : Supported n A) {u x : Nat} (hr : Reach A u x)
    (hu : S u) : ∃ j, Lay n A S j x := by
  induction hr with
  | refl => exact ⟨0, hu⟩
  | @step i k _ hik ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨j + 1, Or.inr ⟨i, (hsupp _ _ hik).1, hj, hik⟩⟩

/-- **Layer bound.** If labels do not increase when leaving `S`, are concave at every vertex
with two distinct neighbours, and are `≤ C` on `S`, they are `≤ C` everywhere. -/
theorem layer_bound {S : Nat → Prop} (hsymm : ∀ i j, A i j = A j i) (hsupp : Supported n A)
    (hconn : Connected n A) {u : Nat} (hu : u < n) (hSu : S u) (Y : Nat → Nat) (C : Nat)
    (hexit : ∀ z x, z < n → x < n → S z → ¬ S x → 0 < A z x → Y x ≤ Y z)
    (hconc : ∀ z x x', z < n → x < n → x' < n → x ≠ x' → 0 < A z x → 0 < A z x' →
      Y x + Y x' ≤ 2 * Y z)
    (hcore : ∀ z < n, S z → Y z ≤ C) : ∀ x < n, Y x ≤ C := by
  intro x hx
  obtain ⟨j, hj⟩ := lay_reach (S := S) hsupp (hconn u x hu hx) hSu
  exact lay_bound hsymm Y C hexit hconc hcore j x hx hj

/-! ## The local model at an embedded pattern -/

/-- Local model on pattern vertices `0, …, m-1` with neighbour lists `nb`, colours `τ`
(`true` = SO), reduced labels `Y`, excess load `X` and excess degree `Z`. -/
structure Loc (m : Nat) (nb : Nat → List Nat) (τ : Nat → Bool) (Y X Z : Nat → Nat) : Prop where
  bal : ∀ b < m, lsum ((nb b).map Y) + X b + (if τ b then 0 else 2 * ((nb b).length + Z b)) ≤
      2 * Y b + (if τ b then 0 else 4)
  lo : ∀ b < m, 1 ≤ Y b
  lo2 : ∀ b < m, τ b = false → 2 ≤ Y b
  bip : ∀ b < m, ∀ c ∈ nb b, τ b ≠ τ c

/-- Correct neighbour lists for a pattern (only soundness is needed). -/
def NbOK (P : Pattern) (nb : Nat → List Nat) : Prop :=
  ∀ b < P.m, (nb b).Nodup ∧ ∀ c ∈ nb b, c < P.m ∧ 1 ≤ P.adj b c

section bridge

variable {P : Pattern} {vs : List Nat} {nb : Nat → List Nat}

def LY (t : Nat → Bool) (d : Nat → Nat) (vs : List Nat) (b : Nat) : Nat := y t d (vs.getD b 0)
def Lτ (t : Nat → Bool) (vs : List Nat) (b : Nat) : Bool := t (vs.getD b 0)
def LX (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool) (d : Nat → Nat) (vs : List Nat)
    (nb : Nat → List Nat) (b : Nat) : Nat :=
  fsum n (fun j => A (vs.getD b 0) j * y t d j) - lsum ((nb b).map (LY t d vs))
def LZ (n : Nat) (A : Nat → Nat → Nat) (vs : List Nat) (nb : Nat → List Nat) (b : Nat) : Nat :=
  deg n A (vs.getD b 0) - (nb b).length

theorem emb_inj (hemb : Embeds n A P vs) {a b : Nat} (ha : a < P.m) (hb : b < P.m)
    (he : vs.getD a 0 = vs.getD b 0) : a = b :=
  getD_inj_of_nodup vs hemb.2.1 (by rw [hemb.1]; exact ha) (by rw [hemb.1]; exact hb) he

theorem emb_mem (hemb : Embeds n A P vs) {a : Nat} (ha : a < P.m) : vs.getD a 0 ∈ vs :=
  getD_mem vs a (by rw [hemb.1]; exact ha)

theorem emb_lt (hemb : Embeds n A P vs) {a : Nat} (ha : a < P.m) : vs.getD a 0 < n :=
  hemb.2.2.1 _ (emb_mem hemb ha)

/-- The images of a neighbour list, with an extra list of further vertices. -/
theorem nb_nodup (hemb : Embeds n A P vs) (hnb : NbOK P nb) {b : Nat} (hb : b < P.m) :
    ((nb b).map (fun c => vs.getD c 0)).Nodup :=
  nodup_map_of_inj (hnb b hb).1 (fun c hc c' hc' he =>
    emb_inj hemb ((hnb b hb).2 c hc).1 ((hnb b hb).2 c' hc').1 he)

theorem nb_lt (hemb : Embeds n A P vs) (hnb : NbOK P nb) {b : Nat} (hb : b < P.m) :
    ∀ x ∈ (nb b).map (fun c => vs.getD c 0), x < n := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact emb_lt hemb ((hnb b hb).2 c hc).1

theorem nb_pos (hemb : Embeds n A P vs) (hnb : NbOK P nb) {b c : Nat} (hb : b < P.m)
    (hc : c ∈ nb b) : 1 ≤ A (vs.getD b 0) (vs.getD c 0) :=
  Nat.le_trans ((hnb b hb).2 c hc).2 (hemb.2.2.2 b c hb ((hnb b hb).2 c hc).1)

/-- The pattern part of the load and degree, with an extra list `ws` of further distinct
neighbours (outside the image of the neighbour list). -/
theorem load_split (hemb : Embeds n A P vs) (hnb : NbOK P nb) {b : Nat} (hb : b < P.m)
    (ws : List Nat) (hnd : ((nb b).map (fun c => vs.getD c 0) ++ ws).Nodup)
    (hwl : ∀ w ∈ ws, w < n) :
    lsum ((nb b).map (LY t d vs)) + lsum (ws.map (fun w => A (vs.getD b 0) w * y t d w)) ≤
        fsum n (fun j => A (vs.getD b 0) j * y t d j) ∧
      (nb b).length + lsum (ws.map (fun w => A (vs.getD b 0) w)) ≤ deg n A (vs.getD b 0) := by
  have hlt : ∀ x ∈ (nb b).map (fun c => vs.getD c 0) ++ ws, x < n := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact nb_lt hemb hnb hb x h
    · exact hwl x h
  have h1 := lsum_le_fsum _ hnd hlt (fun j => A (vs.getD b 0) j * y t d j)
  have h2 := lsum_le_fsum _ hnd hlt (fun j => A (vs.getD b 0) j)
  rw [List.map_append, lsum_append, List.map_map] at h1 h2
  have e1 : lsum ((nb b).map (LY t d vs)) ≤
      lsum ((nb b).map ((fun j => A (vs.getD b 0) j * y t d j) ∘ fun c => vs.getD c 0)) :=
    lsum_map_le _ (fun c hc => Nat.le_mul_of_pos_left _ (nb_pos hemb hnb hb hc))
  have e2 : lsum ((nb b).map (fun _ => 1)) ≤
      lsum ((nb b).map ((fun j => A (vs.getD b 0) j) ∘ fun c => vs.getD c 0)) :=
    lsum_map_le _ (fun c hc => nb_pos hemb hnb hb hc)
  rw [lsum_length] at e2
  exact ⟨by omega, by unfold deg; omega⟩

theorem loc_of (h : Q n A t d) (hemb : Embeds n A P vs) (hnb : NbOK P nb) :
    Loc P.m nb (Lτ t vs) (LY t d vs) (LX n A t d vs nb) (LZ n A vs nb) where
  bal b hb := by
    obtain ⟨h1, h2⟩ := load_split (t := t) (d := d) hemb hnb hb [] (by simpa using nb_nodup hemb hnb hb)
      (by simp)
    simp only [List.map_nil, lsum, Nat.add_zero] at h1 h2
    have hs := h.shifted_y _ (emb_lt hemb hb)
    unfold LX LZ Lτ LY
    unfold LY at h1
    unfold cpy cmd at hs
    cases ht : t (vs.getD b 0)
    · simp only [ht, Bool.false_eq_true, if_false] at hs ⊢; omega
    · simp only [ht, if_true] at hs ⊢; omega
  lo b hb := h.y_pos _ (emb_lt hemb hb)
  lo2 b hb ht := by
    unfold LY y; unfold Lτ at ht; rw [ht]; simpa using h.usp_ge _ (emb_lt hemb hb) ht
  bip b hb c hc := h.bip _ _ (nb_pos hemb hnb hb hc)

/-- An outside neighbour `w` of `φ a` contributes to the excess. -/
theorem outer_excess (hemb : Embeds n A P vs) (hnb : NbOK P nb) {a w : Nat} (ha : a < P.m)
    (hw : w < n) (hwv : w ∉ vs) (hA : 0 < A (vs.getD a 0) w) :
    y t d w ≤ LX n A t d vs nb a ∧ 1 ≤ LZ n A vs nb a := by
  have hnd : ((nb a).map (fun c => vs.getD c 0) ++ [w]).Nodup := by
    rw [List.nodup_append]
    refine ⟨nb_nodup hemb hnb ha, by simp, fun x hx z hz => ?_⟩
    simp at hz; subst hz
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    intro he; exact hwv (he ▸ emb_mem hemb ((hnb a ha).2 c hc).1)
  obtain ⟨h1, h2⟩ := load_split (t := t) (d := d) hemb hnb ha [w] hnd (by simpa using hw)
  simp only [List.map_cons, List.map_nil, lsum, Nat.add_zero] at h1 h2
  have : y t d w ≤ A (vs.getD a 0) w * y t d w := Nat.le_mul_of_pos_left _ hA
  unfold LX LZ; omega

/-- An extra edge inside the image contributes to the excess. -/
theorem inner_excess (hemb : Embeds n A P vs) (hnb : NbOK P nb) {a c : Nat} (ha : a < P.m)
    (hc : c < P.m) (hA : P.adj a c < A (vs.getD a 0) (vs.getD c 0)) :
    LY t d vs c ≤ LX n A t d vs nb a ∧ 1 ≤ LZ n A vs nb a := by
  by_cases hcn : c ∈ nb a
  · -- a double edge
    have hadj := ((hnb a ha).2 c hcn).2
    have hfull : lsum ((nb a).map (fun c' => A (vs.getD a 0) (vs.getD c' 0) * y t d (vs.getD c' 0)))
        ≤ fsum n (fun j => A (vs.getD a 0) j * y t d j) := by
      have := lsum_le_fsum _ (nb_nodup hemb hnb ha) (nb_lt hemb hnb ha)
        (fun j => A (vs.getD a 0) j * y t d j)
      rw [List.map_map] at this; exact this
    have hfulld : lsum ((nb a).map (fun c' => A (vs.getD a 0) (vs.getD c' 0)))
        ≤ fsum n (fun j => A (vs.getD a 0) j) := by
      have := lsum_le_fsum _ (nb_nodup hemb hnb ha) (nb_lt hemb hnb ha)
        (fun j => A (vs.getD a 0) j)
      rw [List.map_map] at this; exact this
    have e1 := lsum_map_le_two (nb a) (f := LY t d vs)
      (g := fun c' => A (vs.getD a 0) (vs.getD c' 0) * y t d (vs.getD c' 0))
      (fun c' hc' => Nat.le_mul_of_pos_left _ (nb_pos hemb hnb ha hc')) hcn
      (by show 2 * y t d (vs.getD c 0) ≤ A (vs.getD a 0) (vs.getD c 0) * y t d (vs.getD c 0)
          exact Nat.mul_le_mul_right _ (by omega))
    have e2 := lsum_map_le_two (nb a) (f := fun _ => 1)
      (g := fun c' => A (vs.getD a 0) (vs.getD c' 0))
      (fun c' hc' => nb_pos hemb hnb ha hc') hcn
      (by show 2 * 1 ≤ A (vs.getD a 0) (vs.getD c 0); omega)
    rw [lsum_length] at e2
    have hY : LY t d vs c = y t d (vs.getD c 0) := rfl
    have hd : deg n A (vs.getD a 0) = fsum n (fun j => A (vs.getD a 0) j) := rfl
    try simp only [] at e2
    unfold LX LZ; rw [hd]; omega
  · have hnd : ((nb a).map (fun c => vs.getD c 0) ++ [vs.getD c 0]).Nodup := by
      rw [List.nodup_append]
      refine ⟨nb_nodup hemb hnb ha, by simp, fun x hx z hz => ?_⟩
      simp at hz; subst hz
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
      intro he
      exact hcn (emb_inj hemb ((hnb a ha).2 c' hc').1 hc he ▸ hc')
    obtain ⟨h1, h2⟩ := load_split (t := t) (d := d) hemb hnb ha [vs.getD c 0] hnd
      (by simpa using emb_lt hemb hc)
    simp only [List.map_cons, List.map_nil, lsum, Nat.add_zero] at h1 h2
    have hpos : 0 < A (vs.getD a 0) (vs.getD c 0) := by omega
    have : y t d (vs.getD c 0) ≤ A (vs.getD a 0) (vs.getD c 0) * y t d (vs.getD c 0) :=
      Nat.le_mul_of_pos_left _ hpos
    unfold LX LZ LY; unfold LY at h1; omega

end bridge

end SOUSpBound
end N2.Quiver
