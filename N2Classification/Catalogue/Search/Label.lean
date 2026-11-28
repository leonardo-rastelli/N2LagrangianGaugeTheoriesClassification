import N2Classification.Catalogue.Search.Summ

/-!
# The ADE test gives a balanced positive labelling

**`adeT_balanced`**: if `adeT f t = true`, there is a tree `t'` of the same shape as `t`
(`SameSh`: same kinds, residuals, edges; only the labels `y` change) whose labels are positive and
**balanced**: at every node, (parent label) `+ ∑` (children labels) `≤ 2 ·` label (`BalT f 0 t'`,
parent label `0` at the root). Since the effective graph of a skeleton does not depend on the
labels, this is the hypothesis `A N ≤ 2 N`, `N > 0` of `Quiver.classification_balanced` for the
effective graph of `toSkel t` (all edges of the search model are simple).

Construction (`labT`): a finite-type subtree `S` gets labels with root value `D'(S)·K` and
"capacity" `2·root − ∑ children = D(S)·K` for some `K > 0`; at a node the children are rescaled
to a common capacity `D'·K` (`labF`, a fold mirroring `ddStep`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-! ## Scaling, balance, shape -/

/-- Multiply all labels by `m`. -/
def scale (m : Nat) : Nat → RT → RT
  | 0, t => t
  | f + 1, .node k y r ch => .node k (m * y) r (ch.map fun c => (c.1, c.2.1, c.2.2.1, scale m f c.2.2.2))

/-- Positive balanced labels, parent label `yp`. -/
def BalT : Nat → Nat → RT → Prop
  | 0, _, _ => False
  | f + 1, yp, .node _ y _ ch => 0 < y ∧ yp + lsum (ch.map fun c => c.2.2.2.y) ≤ 2 * y ∧
      ∀ c ∈ ch, BalT f y c.2.2.2

/-- Same tree up to the labels. -/
def SameSh : Nat → RT → RT → Prop
  | 0, _, _ => False
  | f + 1, .node k _ r ch, .node k' _ r' ch' => k = k' ∧ r = r' ∧
      Rel2 (fun c d => c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ c.2.2.1 = d.2.2.1 ∧ SameSh f c.2.2.2 d.2.2.2) ch ch'

theorem scale_y (m : Nat) : ∀ {f : Nat} {t : RT}, 0 < f → (scale m f t).y = m * t.y
  | _ + 1, .node _ _ _ _, _ => rfl

theorem lsum_map_mul {α : Type} (m : Nat) (g : α → Nat) :
    ∀ l : List α, lsum (l.map fun a => m * g a) = m * lsum (l.map g)
  | [] => by simp [lsum]
  | a :: l => by simp only [List.map_cons, lsum, lsum_map_mul m g l, Nat.mul_add]

theorem balT_scale {m : Nat} (hm : 0 < m) :
    ∀ {f yp : Nat} {t : RT}, BalT f yp t → BalT f (m * yp) (scale m f t)
  | 0, _, _, h => h.elim
  | f + 1, yp, .node k y r ch, ⟨h1, h2, h3⟩ => by
    refine ⟨Nat.mul_pos hm h1, ?_, ?_⟩
    · have e : (ch.map fun c => (c.1, c.2.1, c.2.2.1, scale m f c.2.2.2)).map
          (fun c => c.2.2.2.y) = ch.map fun c => m * c.2.2.2.y := by
        rw [List.map_map]; apply List.map_congr_left; intro c hc
        have := h3 c hc
        cases f with
        | zero => exact this.elim
        | succ f => exact scale_y m (Nat.succ_pos _)
      rw [e, lsum_map_mul]
      have := Nat.mul_le_mul_left m h2
      rw [Nat.mul_add] at this
      rw [Nat.mul_left_comm]; exact this
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact balT_scale hm (h3 d hd)

theorem balT_mono : ∀ {f yp yp' : Nat} {t : RT}, yp' ≤ yp → BalT f yp t → BalT f yp' t
  | 0, _, _, _, _, h => h.elim
  | _ + 1, _, _, .node _ _ _ _, hle, ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩

theorem sameSh_scale (m : Nat) : ∀ {f : Nat} {t t' : RT}, SameSh f t t' → SameSh f t (scale m f t')
  | 0, _, _, h => h.elim
  | f + 1, .node k y r ch, .node k' y' r' ch', ⟨h1, h2, h3⟩ => by
    refine ⟨h1, h2, ?_⟩
    clear h1 h2
    induction ch generalizing ch' with
    | nil => cases ch' <;> simp_all [Rel2]
    | cons c ch ih =>
      cases ch' with
      | nil => exact h3.elim
      | cons d ch' =>
        obtain ⟨⟨e1, e2, e3, e4⟩, h⟩ := h3
        exact ⟨⟨e1, e2, e3, sameSh_scale m e4⟩, ih ch' h⟩

/-- Children related by `SameSh`. -/
def ShR (f : Nat) (c d : CE) : Prop := c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ c.2.2.1 = d.2.2.1 ∧ SameSh f c.2.2.2 d.2.2.2

/-! ## The Nat fold -/

def nStep (acc : Nat × Nat) (c : Nat × Nat) : Nat × Nat := (acc.1 * c.1, acc.2 * c.1 + c.2 * acc.1)

theorem nStep_cast : ∀ (l : List (Nat × Nat)) (a : Nat × Nat),
    (l.map fun c => ((c.1 : Int), (c.2 : Int))).foldl ddStep ((a.1 : Int), (a.2 : Int)) =
      (((l.foldl nStep a).1 : Int), ((l.foldl nStep a).2 : Int))
  | [], _ => rfl
  | c :: l, a => by
    simp only [List.map_cons, List.foldl_cons]
    rw [← nStep_cast l (nStep a c)]
    simp [ddStep, nStep]

/-! ## The labelling -/

/-- Accumulator: rescaled children, `P = ∏ D_c`, `S = ∑ D'_c ∏_{c'≠c} D_{c'}`, `K = ∏ K_c`. -/
structure LAcc where
  ch : List CE
  P : Nat
  S : Nat
  K : Nat

/-- Add a child: edge data `e`, labelled subtree `t` with factor `K`, and `(D, D')` of the
child. -/
def labStep (f : Nat) (a : LAcc) (x : (Rep × Rep × Bool) × RT × Nat × Nat × Nat) : LAcc :=
  let (e, t, K, D, P) := x
  ⟨a.ch.map (fun c => (c.1, c.2.1, c.2.2.1, scale (D * K) f c.2.2.2)) ++
      [(e.1, e.2.1, e.2.2, scale (a.P * a.K) f t)],
    a.P * D, a.S * D + P * a.P, a.K * K⟩

/-- The labelled tree and its factor `K` (fuel `f`). -/
def labT : Nat → RT → RT × Nat
  | 0, t => (t, 1)
  | f + 1, .node k _ r ch =>
    let xs := ch.map fun c =>
      let s := smT false f c.2.2.2
      let l := labT f c.2.2.2
      ((c.1, c.2.1, c.2.2.1), l.1, l.2, s.D.toNat, s.P.toNat)
    let a := xs.foldl (labStep f) ⟨[], 1, 0, 1⟩
    (.node k (a.P * a.K) r a.ch, a.K)

/-- Invariant of the fold. -/
def LInv (f : Nat) (a : LAcc) : Prop :=
  0 < a.P ∧ 0 < a.K ∧ lsum (a.ch.map fun c => c.2.2.2.y) = a.K * a.S ∧
    ∀ c ∈ a.ch, BalT f (a.P * a.K) c.2.2.2

theorem lsum_append (l m : List Nat) : lsum (l ++ m) = lsum l + lsum m := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.cons_append, lsum, ih]; omega

theorem labStep_inv {f : Nat} (hf : 0 < f) {a : LAcc} (ha : LInv f a)
    {e : Rep × Rep × Bool} {t : RT} {K D P : Nat} (hK : 0 < K) (hD : 0 < D) (hP : 0 < P)
    (ht : BalT f (D * K) t) (hy : t.y = P * K) :
    LInv f (labStep f a (e, t, K, D, P)) := by
  obtain ⟨hP0, hK0, hs, hb⟩ := ha
  refine ⟨Nat.mul_pos hP0 hD, Nat.mul_pos hK0 hK, ?_, ?_⟩
  · simp only [labStep, List.map_append, List.map_map, lsum_append, List.map_cons, List.map_nil]
    have e1 : (a.ch.map ((fun c => c.2.2.2.y) ∘ fun c =>
        (c.1, c.2.1, c.2.2.1, scale (D * K) f c.2.2.2))) = a.ch.map fun c => (D * K) * c.2.2.2.y := by
      apply List.map_congr_left; intro c _; exact scale_y _ hf
    rw [e1, lsum_map_mul, hs]
    simp only [lsum, Function.comp, scale_y _ hf, hy]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  · intro c hc
    simp only [labStep, List.mem_append, List.mem_map, List.mem_singleton] at hc
    rcases hc with ⟨d, hd, rfl⟩ | rfl
    · have := balT_scale (Nat.mul_pos hD hK) (hb d hd)
      refine balT_mono (Nat.le_of_eq ?_) this
      simp only [labStep, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · have := balT_scale (Nat.mul_pos hP0 hK0) ht
      refine balT_mono (Nat.le_of_eq ?_) this
      simp only [labStep, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem labFold_inv {f : Nat} (hf : 0 < f) :
    ∀ (xs : List ((Rep × Rep × Bool) × RT × Nat × Nat × Nat)) (a : LAcc), LInv f a →
      (∀ x ∈ xs, 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧
        BalT f (x.2.2.2.1 * x.2.2.1) x.2.1 ∧ x.2.1.y = x.2.2.2.2 * x.2.2.1) →
      LInv f (xs.foldl (labStep f) a) ∧
        ((xs.foldl (labStep f) a).P, (xs.foldl (labStep f) a).S) =
          (xs.map fun x => (x.2.2.2.1, x.2.2.2.2)).foldl nStep (a.P, a.S)
  | [], a, ha, _ => ⟨ha, rfl⟩
  | x :: xs, a, ha, hx => by
    obtain ⟨e, t, K, D, P⟩ := x
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx _ (List.mem_cons_self ..)
    have := labStep_inv hf ha (e := e) h1 h2 h3 h4 h5
    obtain ⟨i1, i2⟩ := labFold_inv hf xs _ this (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine ⟨i1, ?_⟩
    simp only [List.foldl_cons, List.map_cons]
    rw [i2]; rfl

/-- Shape preservation of the fold (children in order). -/
theorem labFold_shape {f : Nat} (ch : List CE)
    (hs : ∀ c ∈ ch, SameSh f c.2.2.2 (labT f c.2.2.2).1) :
    ∀ (pre : List CE) (a : LAcc),
      Rel2 (ShR f) pre a.ch →
      Rel2 (ShR f) (pre ++ ch)
        ((ch.map fun c =>
          ((c.1, c.2.1, c.2.2.1), (labT f c.2.2.2).1, (labT f c.2.2.2).2,
            (smT false f c.2.2.2).D.toNat, (smT false f c.2.2.2).P.toNat)).foldl (labStep f) a).ch := by
  induction ch with
  | nil => intro pre a h; simpa using h
  | cons c ch ih =>
    intro pre a h
    simp only [List.map_cons, List.foldl_cons]
    have := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)) (pre ++ [c])
      (labStep f a ((c.1, c.2.1, c.2.2.1), (labT f c.2.2.2).1, (labT f c.2.2.2).2,
        (smT false f c.2.2.2).D.toNat, (smT false f c.2.2.2).P.toNat)) ?_
    · simpa using this
    · simp only [labStep]
      -- rescale the previous children, append the new one
      have key : ∀ (p : List CE) (q : List CE) (m : Nat),
          Rel2 (ShR f) p q →
          Rel2 (ShR f) p
            (q.map fun c => (c.1, c.2.1, c.2.2.1, scale m f c.2.2.2)) := by
        intro p q m hpq
        induction p generalizing q with
        | nil => cases q <;> simp_all [Rel2]
        | cons x p ihp =>
          cases q with
          | nil => exact hpq.elim
          | cons z q =>
            obtain ⟨⟨e1, e2, e3, e4⟩, hr⟩ := hpq
            exact ⟨⟨e1, e2, e3, sameSh_scale m e4⟩, ihp q hr⟩
      have app : ∀ (p q : List CE) (x z : CE),
          Rel2 (ShR f) p q →
          ShR f x z →
          Rel2 (ShR f)
            (p ++ [x]) (q ++ [z]) := by
        intro p q x z hpq hxz
        induction p generalizing q with
        | nil => cases q with
          | nil => exact ⟨hxz, trivial⟩
          | cons _ _ => exact hpq.elim
        | cons w p ihp =>
          cases q with
          | nil => exact hpq.elim
          | cons v q => exact ⟨hpq.1, ihp q hpq.2⟩
      exact app _ _ _ _ (key _ _ _ h) ⟨rfl, rfl, rfl, sameSh_scale _ (hs c (List.mem_cons_self ..))⟩

/-- **The labelling of a finite-type subtree**: positive factor, root `D'·K`, balanced with
capacity `D·K`, same shape. -/
theorem labT_spec : ∀ {f : Nat} {t : RT}, (smT false f t).ok = true →
    0 < (labT f t).2 ∧ ((labT f t).1.y : Int) = (smT false f t).P * (labT f t).2 ∧
      BalT f ((smT false f t).D.toNat * (labT f t).2) (labT f t).1 ∧ SameSh f t (labT f t).1 ∧
      0 < (smT false f t).D ∧ 0 < (smT false f t).P
  | 0, _, h => by simp [smT, default] at h
  | f + 1, .node k y r ch, h => by
    -- the children's summaries
    have hok : (ch.map fun c => smT false f c.2.2.2).all (·.ok) = true := by
      simp only [smT] at h; unfold smAt at h
      split at h
      · assumption
      · simp at h
    have hdpos := h
    simp only [smT] at hdpos; unfold smAt at hdpos
    rw [if_pos hok] at hdpos
    simp only [Bool.false_eq_true, if_false] at hdpos
    split at hdpos
    case isFalse => simp at hdpos
    rename_i hd0
    have hc : ∀ c ∈ ch, (smT false f c.2.2.2).ok = true := by
      intro c hc'
      exact List.all_eq_true.mp hok _ (List.mem_map.mpr ⟨c, hc', rfl⟩)
    have ihc := fun c (hc' : c ∈ ch) => labT_spec (f := f) (t := c.2.2.2) (hc c hc')
    -- fuel
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · cases ch with
      | nil =>
        simp [labT, smT, smAt, ddOf, BalT, SameSh, Rel2, List.foldl] at hd0 ⊢
        simp [RT.y, lsum]
      | cons c _ => have := hc c (List.mem_cons_self ..); simp [smT, default] at this
    let xs := ch.map fun c =>
      ((c.1, c.2.1, c.2.2.1), (labT f c.2.2.2).1, (labT f c.2.2.2).2,
        (smT false f c.2.2.2).D.toNat, (smT false f c.2.2.2).P.toNat)
    have hxs : ∀ x ∈ xs, 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧
        BalT f (x.2.2.2.1 * x.2.2.1) x.2.1 ∧ x.2.1.y = x.2.2.2.2 * x.2.2.1 := by
      intro x hx
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
      obtain ⟨i1, i2, i3, -, i5, i6⟩ := ihc c hc'
      refine ⟨i1, ?_, ?_, i3, ?_⟩
      · show 0 < (smT false f c.2.2.2).D.toNat; omega
      · show 0 < (smT false f c.2.2.2).P.toNat; omega
      have : ((smT false f c.2.2.2).P.toNat : Int) = (smT false f c.2.2.2).P := Int.toNat_of_nonneg (by omega)
      show (labT f c.2.2.2).1.y = (smT false f c.2.2.2).P.toNat * (labT f c.2.2.2).2
      have e : ((labT f c.2.2.2).1.y : Int) =
          ((smT false f c.2.2.2).P.toNat : Int) * ((labT f c.2.2.2).2 : Int) := by rw [this]; exact i2
      exact_mod_cast e
    obtain ⟨⟨iP, iK, iS, iB⟩, ifold⟩ := labFold_inv hf xs ⟨[], 1, 0, 1⟩ ⟨by decide, by decide, rfl, by simp⟩ hxs
    -- the Int fold
    have hcast : (ch.map fun c => smT false f c.2.2.2).map (fun s => (s.D, s.P)) =
        (xs.map fun x => (x.2.2.2.1, x.2.2.2.2)).map fun c => ((c.1 : Int), (c.2 : Int)) := by
      simp only [xs, List.map_map]
      apply List.map_congr_left; intro c hc'
      obtain ⟨-, -, -, -, i5, i6⟩ := ihc c hc'
      simp only [Function.comp, Prod.mk.injEq]
      exact ⟨(Int.toNat_of_nonneg (by omega)).symm, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hdd : ddOf ((ch.map fun c => smT false f c.2.2.2).map fun s => (s.D, s.P)) =
        (2 * ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int) - (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).S,
          ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int)) := by
      rw [hcast]; unfold ddOf
      have := nStep_cast (xs.map fun x => (x.2.2.2.1, x.2.2.2.2)) (1, 0)
      rw [show ((1 : Int), (0 : Int)) = (((1 : Nat) : Int), ((0 : Nat) : Int)) from rfl, this, ← ifold]
    have hsmT : smT false (f + 1) (.node k y r ch) =
        ⟨y, true, 2 * ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int) - (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).S,
          ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int)⟩ := by
      simp only [smT]; unfold smAt
      rw [if_pos hok]; simp only [hdd]
      rw [hdd] at hd0
      simp only [Bool.false_eq_true, if_false]
      rw [if_pos hd0]
    have hlab : labT (f + 1) (.node k y r ch) =
        (.node k ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P * (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).K) r
          (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).ch, (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).K) := rfl
    rw [hdd] at hd0
    rw [hsmT, hlab]
    have hshape : Rel2 (ShR f) ch (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).ch := by
      have := labFold_shape (f := f) ch (fun c hc' => (ihc c hc').2.2.2.1) [] ⟨[], 1, 0, 1⟩ trivial
      simpa using this
    generalize xs.foldl (labStep f) ⟨[], 1, 0, 1⟩ = a at *
    simp only [decide_eq_true_eq] at hd0
    refine ⟨iK, by push_cast; rfl, ⟨Nat.mul_pos iP iK, ?_, iB⟩, ⟨rfl, rfl, ?_⟩, by simpa using hd0, by simpa using iP⟩
    · simp only [RT.y] at iS ⊢
      rw [iS]
      have hS : a.S ≤ 2 * a.P := by omega
      have e : (2 * (a.P : Int) - a.S).toNat = 2 * a.P - a.S := by omega
      rw [e]
      have : (2 * a.P - a.S) * a.K + a.K * a.S = 2 * (a.P * a.K) := by
        rw [Nat.mul_comm a.K a.S, ← Nat.add_mul, Nat.sub_add_cancel hS, Nat.mul_assoc]
      exact Nat.le_of_eq this
    · exact hshape

/-- **The ADE test gives a balanced positive labelling** of the same shape. -/
theorem adeT_balanced : ∀ {f : Nat} {t : RT}, adeT f t = true →
    SameSh f t (labT f t).1 ∧ BalT f 0 (labT f t).1
  | 0, _, h => by simp [adeT, smT, default] at h
  | f + 1, .node k y r ch, h => by
    unfold adeT at h
    -- the children's summaries
    have hok : (ch.map fun c => smT false f c.2.2.2).all (·.ok) = true := by
      simp only [smT] at h; unfold smAt at h
      split at h
      · assumption
      · simp at h
    have hdpos := h
    simp only [smT] at hdpos; unfold smAt at hdpos
    rw [if_pos hok] at hdpos
    simp only [if_true] at hdpos
    split at hdpos
    case isFalse => simp at hdpos
    rename_i hd0
    have hc : ∀ c ∈ ch, (smT false f c.2.2.2).ok = true := by
      intro c hc'
      exact List.all_eq_true.mp hok _ (List.mem_map.mpr ⟨c, hc', rfl⟩)
    have ihc := fun c (hc' : c ∈ ch) => labT_spec (f := f) (t := c.2.2.2) (hc c hc')
    -- fuel
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · cases ch with
      | nil =>
        simp [labT, smT, smAt, ddOf, BalT, SameSh, Rel2, lsum, RT.y]
      | cons c _ => have := hc c (List.mem_cons_self ..); simp [smT, default] at this
    let xs := ch.map fun c =>
      ((c.1, c.2.1, c.2.2.1), (labT f c.2.2.2).1, (labT f c.2.2.2).2,
        (smT false f c.2.2.2).D.toNat, (smT false f c.2.2.2).P.toNat)
    have hxs : ∀ x ∈ xs, 0 < x.2.2.1 ∧ 0 < x.2.2.2.1 ∧ 0 < x.2.2.2.2 ∧
        BalT f (x.2.2.2.1 * x.2.2.1) x.2.1 ∧ x.2.1.y = x.2.2.2.2 * x.2.2.1 := by
      intro x hx
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
      obtain ⟨i1, i2, i3, -, i5, i6⟩ := ihc c hc'
      refine ⟨i1, ?_, ?_, i3, ?_⟩
      · show 0 < (smT false f c.2.2.2).D.toNat; omega
      · show 0 < (smT false f c.2.2.2).P.toNat; omega
      have : ((smT false f c.2.2.2).P.toNat : Int) = (smT false f c.2.2.2).P := Int.toNat_of_nonneg (by omega)
      show (labT f c.2.2.2).1.y = (smT false f c.2.2.2).P.toNat * (labT f c.2.2.2).2
      have e : ((labT f c.2.2.2).1.y : Int) =
          ((smT false f c.2.2.2).P.toNat : Int) * ((labT f c.2.2.2).2 : Int) := by rw [this]; exact i2
      exact_mod_cast e
    obtain ⟨⟨iP, iK, iS, iB⟩, ifold⟩ := labFold_inv hf xs ⟨[], 1, 0, 1⟩ ⟨by decide, by decide, rfl, by simp⟩ hxs
    -- the Int fold
    have hcast : (ch.map fun c => smT false f c.2.2.2).map (fun s => (s.D, s.P)) =
        (xs.map fun x => (x.2.2.2.1, x.2.2.2.2)).map fun c => ((c.1 : Int), (c.2 : Int)) := by
      simp only [xs, List.map_map]
      apply List.map_congr_left; intro c hc'
      obtain ⟨-, -, -, -, i5, i6⟩ := ihc c hc'
      simp only [Function.comp, Prod.mk.injEq]
      exact ⟨(Int.toNat_of_nonneg (by omega)).symm, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hdd : ddOf ((ch.map fun c => smT false f c.2.2.2).map fun s => (s.D, s.P)) =
        (2 * ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int) - (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).S,
          ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int)) := by
      rw [hcast]; unfold ddOf
      have := nStep_cast (xs.map fun x => (x.2.2.2.1, x.2.2.2.2)) (1, 0)
      rw [show ((1 : Int), (0 : Int)) = (((1 : Nat) : Int), ((0 : Nat) : Int)) from rfl, this, ← ifold]
    have hsmT : smT true (f + 1) (.node k y r ch) =
        ⟨y, true, 2 * ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int) - (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).S,
          ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P : Int)⟩ := by
      simp only [smT]; unfold smAt
      rw [if_pos hok]; simp only [hdd]
      rw [hdd] at hd0
      simp only [if_true]
      rw [if_pos hd0]
    have hlab : labT (f + 1) (.node k y r ch) =
        (.node k ((xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).P * (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).K) r
          (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).ch, (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).K) := rfl
    rw [hdd] at hd0
    rw [hlab]
    have hshape : Rel2 (ShR f) ch (xs.foldl (labStep f) ⟨[], 1, 0, 1⟩).ch := by
      have := labFold_shape (f := f) ch (fun c hc' => (ihc c hc').2.2.2.1) [] ⟨[], 1, 0, 1⟩ trivial
      simpa using this
    generalize xs.foldl (labStep f) ⟨[], 1, 0, 1⟩ = a at *
    simp only [decide_eq_true_eq] at hd0
    refine ⟨⟨rfl, rfl, hshape⟩, Nat.mul_pos iP iK, ?_, iB⟩
    simp only [RT.y] at iS ⊢
    rw [iS]
    have hS : a.S ≤ 2 * a.P := by omega
    have : a.K * a.S ≤ a.K * (2 * a.P) := Nat.mul_le_mul_left _ hS
    rw [Nat.zero_add]
    calc a.K * a.S ≤ a.K * (2 * a.P) := this
      _ = 2 * (a.P * a.K) := by rw [Nat.mul_comm, Nat.mul_assoc]

end Search
end Catalogue
end N2
