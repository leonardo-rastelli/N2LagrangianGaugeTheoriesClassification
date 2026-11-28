import N2Classification.Higgsless.Converse.Path

/-!
# Converse direction, layer 2: certified vanishing of long paths

A `CvCert` for a quiver graph and a node `i` certifies that **every walk of length `L` ending at
`i` has zero path matrix on every F-flat configuration over every commutative ring**.  It is a
left-module computation in the preprojective algebra `Π` of the graph: at level `k` a list of
generator walks of length `k` ending at `i` (each `s :: p_g` with `p_g` a generator of level
`k - 1`) spans all walks of length `k` modulo the relations; every pair `(s, g)` (step followed by a
level-`k` generator) is either a generator of level `k + 1` or is expressed (`der`) through them
by an explicit *integer* combination of relations `Σ_t A_t A_{t̄} · p_h` (`h` of level `k - 1`).
The last level has no generators.  The checker `CvCert.check` is a Boolean function (evaluated by
the kernel); `CvCert.path_zero` is its soundness theorem.
-/

namespace N2.HW

attribute [local instance] Lean.Grind.Ring.intCast

/-- One level of a certificate. -/
structure CvLevel where
  gens : List (Step × Nat)
  der : List (Step × Nat × List (Nat × Int) × List (Nat × Int))

/-- A path-vanishing certificate for target node `i`. -/
structure CvCert where
  i : Nat
  lv : List CvLevel

/-- Index of `(s, g)` in a list. -/
def cvFind (s : Step) (g : Nat) : List (Step × Nat) → Option Nat
  | [] => none
  | x :: l => if x.1 = s ∧ x.2 = g then some 0 else (cvFind s g l).map (· + 1)

/-- Derivation of `(s, g)` in a list. -/
def cvFindD (s : Step) (g : Nat) :
    List (Step × Nat × List (Nat × Int) × List (Nat × Int)) →
      Option (List (Nat × Int) × List (Nat × Int))
  | [] => none
  | x :: l => if x.1 = s ∧ x.2.1 = g then some x.2.2 else cvFindD s g l

theorem cvFind_spec (s : Step) (g : Nat) : ∀ (l : List (Step × Nat)) (j : Nat),
    cvFind s g l = some j → j < l.length ∧ l.getD j (⟨0, true⟩, 0) = (s, g) := by
  intro l; induction l with
  | nil => intro j h; simp [cvFind] at h
  | cons x l ih =>
    intro j h
    simp only [cvFind] at h
    split at h
    · cases h; rename_i hx; simp only [List.length_cons, List.getD_cons_zero]
      exact ⟨by omega, by obtain ⟨h1, h2⟩ := hx; rw [← h1, ← h2]⟩
    · cases hj : cvFind s g l with
      | none => rw [hj] at h; simp at h
      | some j' =>
        rw [hj] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := ih j' hj
        simp only [List.length_cons, List.getD_cons_succ]
        exact ⟨by omega, h2⟩

theorem cvFindD_spec (s : Step) (g : Nat) :
    ∀ (l : List (Step × Nat × List (Nat × Int) × List (Nat × Int))) (cm),
    cvFindD s g l = some cm → (s, g, cm.1, cm.2) ∈ l := by
  intro l; induction l with
  | nil => intro _ h; simp [cvFindD] at h
  | cons x l ih =>
    intro cm h
    simp only [cvFindD] at h
    split at h
    · cases h; rename_i hx
      obtain ⟨h1, h2⟩ := hx
      exact List.mem_cons.2 (Or.inl (by rw [← h1, ← h2]))
    · exact List.mem_cons_of_mem _ (ih cm h)

/-- `Σ_{(y, c) ∈ l, y = x} c`. -/
def cvSum (x : Step × Nat) : List ((Step × Nat) × Int) → Int
  | [] => 0
  | (y, c) :: l => (if y = x then c else 0) + cvSum x l

/-- All coefficient sums vanish. -/
def cvZeroB : Nat → List ((Step × Nat) × Int) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, (x, c) :: l =>
    decide (cvSum x ((x, c) :: l) = 0) &&
      cvZeroB n (((x, c) :: l).filter (fun y => !decide (y.1 = x)))

namespace CvCert

section
variable (q : OSQ) (C : CvCert)

def lvl (k : Nat) : CvLevel := C.lv.getD k ⟨[], []⟩
def gen (k j : Nat) : Step × Nat := (C.lvl k).gens.getD j (⟨0, true⟩, 0)
def ng : Nat → Nat
  | 0 => 1
  | k + 1 => (C.lvl k).gens.length
def st : Nat → Nat → Nat
  | 0, _ => C.i
  | k + 1, j => (C.gen k j).1.src q

def lookup (k : Nat) (s : Step) (g : Nat) : Option (List (Nat × Int)) :=
  match cvFind s g (C.lvl k).gens with
  | some j => some [(j, 1)]
  | none => (cvFindD s g (C.lvl k).der).map (·.1)

/-- Relation terms of edge `e` for the generator `h` of level `m`. -/
def relTerm (m h e : Nat) : List ((Step × Nat) × Int) :=
  (if q.eso e = C.st q m h then
    ((C.lookup m ⟨e, false⟩ h).getD []).map (fun x => ((⟨e, true⟩, x.1), x.2)) else []) ++
  (if q.esp e = C.st q m h then
    ((C.lookup m ⟨e, true⟩ h).getD []).map (fun x => ((⟨e, false⟩, x.1), x.2)) else [])

def relVec (m h : Nat) : Nat → List ((Step × Nat) × Int)
  | 0 => []
  | n + 1 => relVec m h n ++ C.relTerm q m h n

def terms (k : Nat) (d : Step × Nat × List (Nat × Int) × List (Nat × Int)) :
    List ((Step × Nat) × Int) :=
  ((d.1, d.2.1), 1) ::
    (d.2.2.1.map (fun x => (C.gen k x.1, -x.2)) ++
      d.2.2.2.flatMap (fun y => (C.relVec q (k - 1) y.1 q.ne).map (fun z => (z.1, (-y.2) * z.2))))

def derOK (k : Nat) (d : Step × Nat × List (Nat × Int) × List (Nat × Int)) : Bool :=
  decide (d.2.1 < C.ng k) && decide (d.1.e < q.ne) && decide (d.1.tgt q = C.st q k d.2.1) &&
  d.2.2.1.all (fun x => decide (x.1 < (C.lvl k).gens.length) &&
    decide ((C.gen k x.1).1.src q = d.1.src q)) &&
  (decide (k ≠ 0) || d.2.2.2.isEmpty) &&
  d.2.2.2.all (fun y => decide (y.1 < C.ng (k - 1)) && decide (C.st q (k - 1) y.1 = d.1.src q)) &&
  cvZeroB (C.terms q k d).length (C.terms q k d)

def complete (k : Nat) : Bool :=
  (List.range (C.ng k)).all fun g => (List.range q.ne).all fun e => [true, false].all fun b =>
    !decide ((⟨e, b⟩ : Step).tgt q = C.st q k g) || (C.lookup k ⟨e, b⟩ g).isSome

/-- The certificate checker. -/
def check : Bool :=
  (List.range C.lv.length).all (fun k => C.complete q k && (C.lvl k).der.all (C.derOK q k)) &&
    decide (C.ng C.lv.length = 0)

end

section
variable {R : Type} [Lean.Grind.CommRing R] (q : OSQ) (C : CvCert) (Q : Config R)

/-- Generator matrices. -/
def Mg : Nat → Nat → Mat R
  | 0, _ => one
  | k + 1, j => mmul (q.dim ((C.gen k j).1.tgt q)) (cvA q Q (C.gen k j).1) (Mg k (C.gen k j).2)

def pairM (k : Nat) (x : Step × Nat) : Mat R :=
  mmul (q.dim (x.1.tgt q)) (cvA q Q x.1) (C.Mg q Q k x.2)

theorem Mg_succ (k j : Nat) : C.Mg q Q (k + 1) j = C.pairM q Q k (C.gen k j) := rfl

def evalC (k : Nat) : List (Nat × Int) → Mat R
  | [] => zm
  | (j, c) :: l => fun a b => (Int.cast c : R) * C.Mg q Q k j a b + evalC k l a b

def evalT (k : Nat) : List ((Step × Nat) × Int) → Mat R
  | [] => zm
  | (x, c) :: l => fun a b => (Int.cast c : R) * C.pairM q Q k x a b + evalT k l a b

theorem evalT_append (k : Nat) (l₁ l₂ : List ((Step × Nat) × Int)) (a b : Nat) :
    C.evalT q Q k (l₁ ++ l₂) a b = C.evalT q Q k l₁ a b + C.evalT q Q k l₂ a b := by
  induction l₁ with
  | nil => simp only [List.nil_append, evalT, zm]; grind
  | cons x l ih => obtain ⟨x, c⟩ := x; simp only [List.cons_append, evalT, ih]; grind

theorem evalT_scale (k : Nat) (d : Int) (l : List ((Step × Nat) × Int)) (a b : Nat) :
    C.evalT q Q k (l.map (fun z => (z.1, d * z.2))) a b = (Int.cast d : R) * C.evalT q Q k l a b := by
  induction l with
  | nil => simp only [List.map_nil, evalT, zm]; grind
  | cons x l ih => obtain ⟨x, c⟩ := x; simp only [List.map_cons, evalT, ih]; grind

theorem evalT_split (k : Nat) (x : Step × Nat) (l : List ((Step × Nat) × Int)) (a b : Nat) :
    C.evalT q Q k l a b = (Int.cast (cvSum x l) : R) * C.pairM q Q k x a b +
      C.evalT q Q k (l.filter (fun y => !decide (y.1 = x))) a b := by
  induction l with
  | nil => simp only [evalT, cvSum, List.filter_nil, zm]; grind
  | cons y l ih =>
    obtain ⟨y, c⟩ := y
    by_cases hy : y = x
    · subst hy
      simp only [evalT, cvSum, if_true, List.filter_cons, decide_true, Bool.not_true]
      rw [ih]; simp only [Bool.false_eq_true, if_false]; grind
    · simp only [evalT, cvSum, hy, if_false, List.filter_cons, decide_false, Bool.not_false,
        if_true]
      rw [ih]; grind

theorem evalT_zero : ∀ (n : Nat) (k : Nat) (l : List ((Step × Nat) × Int)),
    cvZeroB n l = true → ∀ a b, C.evalT q Q k l a b = 0 := by
  intro n; induction n with
  | zero => intro k l h a b; cases l with
    | nil => rfl
    | cons _ _ => simp [cvZeroB] at h
  | succ n ih =>
    intro k l h a b
    cases l with
    | nil => rfl
    | cons x l =>
      obtain ⟨x, c⟩ := x
      simp only [cvZeroB, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [evalT_split q C Q k x, h.1, ih k _ h.2 a b]; grind

theorem evalT_comb (k : Nat) (comb : List (Nat × Int)) (a b : Nat) :
    C.evalT q Q k (comb.map (fun x => (C.gen k x.1, -x.2))) a b = - C.evalC q Q (k + 1) comb a b := by
  induction comb with
  | nil => simp only [List.map_nil, evalT, evalC, zm]; grind
  | cons x l ih =>
    obtain ⟨j, c⟩ := x
    simp only [List.map_cons, evalT, evalC, ih, Mg_succ]; grind

/-- `A_t · (Σ c M_g) = Σ c (A_t M_g)`. -/
theorem evalT_step (k : Nat) (t : Step) (comb : List (Nat × Int)) (a b : Nat) :
    C.evalT q Q (k + 1) (comb.map (fun x => ((t, x.1), x.2))) a b =
      mmul (q.dim (t.tgt q)) (cvA q Q t) (C.evalC q Q (k + 1) comb) a b := by
  induction comb with
  | nil => simp only [List.map_nil, evalT, evalC, zm, mmul]; rw [fsum_eq_zero _ (fun _ _ => by grind)]
  | cons x l ih =>
    obtain ⟨j, c⟩ := x
    simp only [List.map_cons, evalT, evalC, ih, pairM]
    unfold mmul
    rw [← fsum_mul_left, ← fsum_add]
    exact fsum_congr _ (fun _ _ => by grind)

/-- The induction hypothesis: every successful lookup is a correct expression. -/
def Sound (k : Nat) : Prop :=
  ∀ (s : Step) (g : Nat) (comb : List (Nat × Int)), g < C.ng k → s.e < q.ne →
    s.tgt q = C.st q k g → C.lookup k s g = some comb →
    MEq (q.dim (s.src q)) (q.dim C.i) (C.pairM q Q k (s, g)) (C.evalC q Q (k + 1) comb)

theorem lvl_ge (k : Nat) (hk : C.lv.length ≤ k) : C.lvl k = ⟨[], []⟩ := by
  unfold lvl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]; rfl

theorem check_at (hc : C.check q = true) (k : Nat) (hk : k < C.lv.length) :
    C.complete q k = true ∧ ∀ d ∈ (C.lvl k).der, C.derOK q k d = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have := hc.1 k hk
  exact ⟨this.1, this.2⟩

theorem lookup_some (hc : C.check q = true) (k g : Nat) (s : Step) (hg : g < C.ng k)
    (hs : s.e < q.ne) (ht : s.tgt q = C.st q k g) (hk : k < C.lv.length) :
    ∃ comb, C.lookup k s g = some comb := by
  have h := (C.check_at q hc k hk).1
  simp only [complete, List.all_eq_true, List.mem_range] at h
  have h' := h g hg s.e hs s.fwd (by cases s.fwd <;> simp)
  have : (⟨s.e, s.fwd⟩ : Step) = s := rfl
  rw [this] at h'
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h'
  rcases h' with h' | h'
  · exact absurd ht h'
  · exact Option.isSome_iff_exists.1 h'

/-- The relation vector of a level-`m` generator evaluates to `cvRel · M_h = 0` (in its box). -/
theorem relVec_zero (hq : q.WF) (hQ : FFlat q Q) (hc : C.check q = true) (m h : Nat)
    (hm : m < C.lv.length) (hh : h < C.ng m) (hS : C.Sound q Q m) :
    ∀ a < q.dim (C.st q m h), ∀ b < q.dim C.i, C.evalT q Q (m + 1) (C.relVec q m h q.ne) a b = 0 := by
  generalize hv : C.st q m h = v
  -- the summand of `cvRel`
  let T : Nat → Mat R := fun e a b =>
    (if q.eso e = v then mmul (q.dim (q.esp e)) (cvA q Q ⟨e, true⟩) (cvA q Q ⟨e, false⟩) a b
      else 0) +
    (if q.esp e = v then mmul (q.dim (q.eso e)) (cvA q Q ⟨e, false⟩) (cvA q Q ⟨e, true⟩) a b
      else 0)
  have hterm : ∀ e < q.ne, ∀ a < q.dim v, ∀ b < q.dim C.i,
      C.evalT q Q (m + 1) (C.relTerm q m h e) a b = mmul (q.dim v) (T e) (C.Mg q Q m h) a b := by
    intro e he a ha b hb
    have ht := hq.edge_types e he
    unfold relTerm
    rw [hv, evalT_append]
    by_cases h1 : q.eso e = v
    · subst h1
      have h2 : q.esp e ≠ q.eso e := by
        intro h'; have h3 := ht.2; rw [h', ht.1] at h3; cases h3
      simp only [if_true, h2, if_false]
      obtain ⟨comb, hcomb⟩ := C.lookup_some q hc m h ⟨e, false⟩ hh he (by rw [hv]; rfl) hm
      rw [hcomb]
      simp only [Option.getD_some]
      rw [evalT_step]
      have hsd := hS ⟨e, false⟩ h comb hh he (by rw [hv]; rfl) hcomb
      have e1 := mmul_congr (r := q.dim (q.eso e)) (MEq.refl _ (q.dim (q.esp e)) (cvA q Q ⟨e, true⟩))
        (show MEq (q.dim (q.esp e)) (q.dim C.i) (C.evalC q Q (m + 1) comb) (C.pairM q Q m (⟨e, false⟩, h))
          from hsd.symm)
      have tg : (⟨e, true⟩ : Step).tgt q = q.esp e := rfl
      rw [tg, e1 a ha b hb, evalT, zm]
      unfold pairM
      have tg2 : (⟨e, false⟩ : Step).tgt q = q.eso e := rfl
      rw [tg2, ← mmul_assoc]
      have eT : T e = mmul (q.dim (q.esp e)) (cvA q Q ⟨e, true⟩) (cvA q Q ⟨e, false⟩) := by
        funext x y; simp only [T, if_true, h2, if_false]; grind
      rw [eT]; grind
    · by_cases h2 : q.esp e = v
      · subst h2
        simp only [h1, if_true, if_false]
        obtain ⟨comb, hcomb⟩ := C.lookup_some q hc m h ⟨e, true⟩ hh he (by rw [hv]; rfl) hm
        rw [hcomb]
        simp only [Option.getD_some]
        rw [evalT_step]
        have hsd := hS ⟨e, true⟩ h comb hh he (by rw [hv]; rfl) hcomb
        have e1 := mmul_congr (r := q.dim (q.esp e)) (MEq.refl _ (q.dim (q.eso e)) (cvA q Q ⟨e, false⟩))
          (show MEq (q.dim (q.eso e)) (q.dim C.i) (C.evalC q Q (m + 1) comb) (C.pairM q Q m (⟨e, true⟩, h))
            from hsd.symm)
        have tg : (⟨e, false⟩ : Step).tgt q = q.eso e := rfl
        rw [tg, e1 a ha b hb, evalT, zm]
        unfold pairM
        have tg2 : (⟨e, true⟩ : Step).tgt q = q.esp e := rfl
        rw [tg2, ← mmul_assoc]
        have eT : T e = mmul (q.dim (q.eso e)) (cvA q Q ⟨e, false⟩) (cvA q Q ⟨e, true⟩) := by
          funext x y; simp only [T, if_true, h1, if_false]; grind
        rw [eT]; grind
      · simp only [h1, h2, if_false, evalT, zm]
        have eT : T e = zm := by funext x y; simp only [T, h1, h2, if_false, zm]; grind
        rw [eT, mmul_zm_left]; simp only [zm]; grind
  have hsum : ∀ n ≤ q.ne, ∀ a < q.dim v, ∀ b < q.dim C.i,
      C.evalT q Q (m + 1) (C.relVec q m h n) a b =
        fsum n (fun e => mmul (q.dim v) (T e) (C.Mg q Q m h) a b) := by
    intro n; induction n with
    | zero => intro _ a _ b _; rfl
    | succ n ih =>
      intro hn a ha b hb
      simp only [relVec]
      rw [evalT_append, ih (by omega) a ha b hb, hterm n (by omega) a ha b hb, fsum_succ]
  intro a ha b hb
  rw [hsum q.ne (Nat.le_refl _) a ha b hb]
  have : fsum q.ne (fun e => mmul (q.dim v) (T e) (C.Mg q Q m h) a b) =
      mmul (q.dim v) (cvRel q Q v) (C.Mg q Q m h) a b := by
    unfold cvRel; rw [mmul_fsum_left]
  rw [this]
  have hz := mmul_congr (cv_rel_zero q hq Q hQ v) (MEq.refl (q.dim v) (q.dim C.i) (C.Mg q Q m h))
  rw [hz a ha b hb, mmul_zm_left]; rfl

theorem evalT_mult_zero (k r c : Nat) (mult : List (Nat × Int))
    (h : ∀ y ∈ mult, ∀ a < r, ∀ b < c, C.evalT q Q k (C.relVec q (k - 1) y.1 q.ne) a b = 0) :
    ∀ a < r, ∀ b < c, C.evalT q Q k (mult.flatMap (fun y =>
      (C.relVec q (k - 1) y.1 q.ne).map (fun z => (z.1, (-y.2) * z.2)))) a b = 0 := by
  induction mult with
  | nil => intro a _ b _; rfl
  | cons y l ih =>
    intro a ha b hb
    simp only [List.flatMap_cons]
    rw [evalT_append, evalT_scale, h y (List.mem_cons_self ..) a ha b hb,
      ih (fun y' hy' => h y' (List.mem_cons_of_mem _ hy')) a ha b hb]
    grind

theorem sound_step (hq : q.WF) (hQ : FFlat q Q) (hc : C.check q = true) (k : Nat)
    (hprev : ∀ m, m + 1 = k → C.Sound q Q m) : C.Sound q Q k := by
  intro s g comb hg hs ht hl
  by_cases hk' : C.lv.length ≤ k
  · exfalso
    unfold lookup at hl
    rw [C.lvl_ge k hk'] at hl
    simp [cvFind, cvFindD] at hl
  have hk : k < C.lv.length := by omega
  unfold lookup at hl
  cases hf : cvFind s g (C.lvl k).gens with
  | some j =>
    rw [hf] at hl
    cases hl
    obtain ⟨hj, hgj⟩ := cvFind_spec s g _ j hf
    intro a _ b _
    simp only [evalC, zm, Mg_succ, gen, hgj]; grind
  | none =>
    rw [hf] at hl
    cases hd : cvFindD s g (C.lvl k).der with
    | none => rw [hd] at hl; simp at hl
    | some cm =>
      rw [hd] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      have hmem := cvFindD_spec s g _ cm hd
      have hok := (C.check_at q hc k hk).2 _ hmem
      simp only [derOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hk0⟩, hmult⟩, hz⟩ := hok
      have hz' := C.evalT_zero q Q _ k _ hz
      intro a ha b hb
      have e0 := hz' a b
      simp only [terms, evalT] at e0
      rw [evalT_append, evalT_comb] at e0
      have hrel : ∀ y ∈ cm.2, ∀ a < q.dim (s.src q), ∀ b < q.dim C.i,
          C.evalT q Q k (C.relVec q (k - 1) y.1 q.ne) a b = 0 := by
        intro y hy a ha b hb
        rcases hk0 with hk0 | hk0
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          have hy' := hmult y hy
          have := C.relVec_zero q Q hq hQ hc m y.1 (by omega) hy'.1 (hprev m rfl)
          simp only [Nat.add_sub_cancel] at this ⊢
          rw [← hy'.2] at ha
          exact this a ha b hb
        · rw [hk0] at hy; simp at hy
      rw [C.evalT_mult_zero q Q k _ _ cm.2 hrel a ha b hb] at e0
      grind

theorem sound (hq : q.WF) (hQ : FFlat q Q) (hc : C.check q = true) : ∀ k, C.Sound q Q k := by
  intro k
  induction k with
  | zero => exact C.sound_step q Q hq hQ hc 0 (fun m hm => by omega)
  | succ k ih => exact C.sound_step q Q hq hQ hc (k + 1) (fun m hm => by
      have : m = k := by omega
      subst this; exact ih)

/-- Valid combinations at level `k` for start node `v`. -/
def ValidC (k v : Nat) (comb : List (Nat × Int)) : Prop :=
  ∀ x ∈ comb, x.1 < C.ng k ∧ C.st q k x.1 = v

theorem extend (hq : q.WF) (hQ : FFlat q Q) (hc : C.check q = true) (k : Nat) (hk : k < C.lv.length)
    (s : Step) (hs : s.e < q.ne) :
    ∀ comb : List (Nat × Int), C.ValidC q k (s.tgt q) comb →
      ∃ comb', C.ValidC q (k + 1) (s.src q) comb' ∧
        MEq (q.dim (s.src q)) (q.dim C.i)
          (mmul (q.dim (s.tgt q)) (cvA q Q s) (C.evalC q Q k comb)) (C.evalC q Q (k + 1) comb') := by
  intro comb
  induction comb with
  | nil =>
    intro _
    refine ⟨[], fun _ h => by simp at h, ?_⟩
    intro a _ b _
    simp only [evalC, zm, mmul]; rw [fsum_eq_zero _ (fun _ _ => by grind)]
  | cons x l ih =>
    intro hv
    obtain ⟨g, c⟩ := x
    have hg := hv (g, c) (List.mem_cons_self ..)
    obtain ⟨l', hl'v, hl'⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    obtain ⟨cg, hcg⟩ := C.lookup_some q hc k g s hg.1 hs hg.2.symm hk
    have hS := C.sound q Q hq hQ hc k s g cg hg.1 hs hg.2.symm hcg
    -- validity of `cg`
    have hvg : C.ValidC q (k + 1) (s.src q) cg := by
      unfold lookup at hcg
      cases hf : cvFind s g (C.lvl k).gens with
      | some j =>
        rw [hf] at hcg; cases hcg
        obtain ⟨hj, hgj⟩ := cvFind_spec s g _ j hf
        intro y hy
        simp only [List.mem_singleton] at hy; subst hy
        refine ⟨hj, ?_⟩
        show (C.gen k j).1.src q = s.src q
        simp only [gen, hgj]
      | none =>
        rw [hf] at hcg
        cases hd : cvFindD s g (C.lvl k).der with
        | none => rw [hd] at hcg; simp at hcg
        | some cm =>
          rw [hd] at hcg
          simp only [Option.map_some, Option.some.injEq] at hcg
          subst hcg
          have hok := (C.check_at q hc k hk).2 _ (cvFindD_spec s g _ cm hd)
          simp only [derOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
          intro y hy
          exact ⟨hok.1.1.1.2 y hy |>.1, hok.1.1.1.2 y hy |>.2⟩
    refine ⟨cg.map (fun y => (y.1, c * y.2)) ++ l', ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact hvg z hz
      · exact hl'v y hy
    · intro a ha b hb
      have e1 : ∀ (l₁ l₂ : List (Nat × Int)),
          C.evalC q Q (k + 1) (l₁ ++ l₂) a b = C.evalC q Q (k + 1) l₁ a b + C.evalC q Q (k + 1) l₂ a b := by
        intro l₁ l₂; induction l₁ with
        | nil => simp only [List.nil_append, evalC, zm]; grind
        | cons z l ih => obtain ⟨z, d⟩ := z; simp only [List.cons_append, evalC, ih]; grind
      have e2 : ∀ (l₁ : List (Nat × Int)),
          C.evalC q Q (k + 1) (l₁.map (fun y => (y.1, c * y.2))) a b =
            (Int.cast c : R) * C.evalC q Q (k + 1) l₁ a b := by
        intro l₁; induction l₁ with
        | nil => simp only [List.map_nil, evalC, zm]; grind
        | cons z l ih => obtain ⟨z, d⟩ := z; simp only [List.map_cons, evalC, ih]; grind
      rw [e1, e2, ← hS a ha b hb, ← hl' a ha b hb]
      simp only [evalC, pairM]
      unfold mmul
      rw [← fsum_mul_left, ← fsum_add]
      exact fsum_congr _ (fun _ _ => by grind)

/-- Every walk of length `k ≤ L` ending at `i` is a valid combination of level-`k` generators. -/
theorem path_expr (hq : q.WF) (hQ : FFlat q Q) (hc : C.check q = true) :
    ∀ (p : List Step) (v : Nat), cvWalk q v p → cvEnd q v p = C.i → p.length ≤ C.lv.length →
      ∃ comb, C.ValidC q p.length v comb ∧
        MEq (q.dim v) (q.dim C.i) (cvP q Q p) (C.evalC q Q p.length comb) := by
  intro p
  induction p with
  | nil =>
    intro v _ hend _
    refine ⟨[(0, 1)], ?_, ?_⟩
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy
      exact ⟨by simp [ng], hend.symm⟩
    · intro a _ b _; simp only [List.length_nil, evalC, Mg, cvP, zm]; grind
  | cons s p ih =>
    intro v hw hend hlen
    obtain ⟨hs, hsv, hw'⟩ := hw
    obtain ⟨comb, hvc, hc'⟩ := ih (s.tgt q) hw' hend (by simp at hlen; omega)
    obtain ⟨comb', hv', he⟩ := C.extend q Q hq hQ hc p.length (by simp at hlen; omega) s hs comb hvc
    refine ⟨comb', ?_, ?_⟩
    · rw [hsv] at hv'; exact hv'
    · rw [← hsv]
      exact MEq.trans (mmul_congr (MEq.refl _ _ _) hc') he

/-- **Soundness**: if the checker accepts, every walk of length `≥ L` ending at `i` has zero path
matrix on every F-flat configuration over every commutative ring. -/
theorem path_zero (hq : q.WF) (hQ : FFlat q Q) (hc : C.check q = true) :
    ∀ (p : List Step) (v : Nat), cvWalk q v p → cvEnd q v p = C.i → C.lv.length ≤ p.length →
      MEq (q.dim v) (q.dim C.i) (cvP q Q p) zm := by
  intro p v hw hend hlen
  have hsplit : p = p.take (p.length - C.lv.length) ++ p.drop (p.length - C.lv.length) :=
    (List.take_append_drop _ _).symm
  generalize hp1 : p.take (p.length - C.lv.length) = p1 at hsplit
  generalize hp2 : p.drop (p.length - C.lv.length) = p2 at hsplit
  have hl2 : p2.length = C.lv.length := by rw [← hp2]; simp; omega
  subst hsplit
  have hw12 := (cvWalk_append q v p1 p2).1 hw
  rw [cvEnd_append] at hend
  obtain ⟨comb, hvc, hce⟩ := C.path_expr q Q hq hQ hc p2 _ hw12.2 hend (by omega)
  have hcomb : comb = [] := by
    cases comb with
    | nil => rfl
    | cons x l =>
      have := (hvc x (List.mem_cons_self ..)).1
      rw [hl2, (show C.ng C.lv.length = 0 by
        simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2)] at this
      omega
  subst hcomb
  have h1 := cvP_append q Q v p1 p2 hw12.1
  rw [hend] at h1
  intro a ha b hb
  rw [h1 a ha b hb]
  have := mmul_congr (MEq.refl (q.dim v) (q.dim (cvEnd q v p1)) (cvP q Q p1)) hce
  rw [this a ha b hb]
  simp only [evalC, List.length_nil]
  rw [mmul_zm_right]

end

end CvCert

theorem cvEnd_mem (q : OSQ) : ∀ (p : List Step) (v : Nat), cvWalk q v p → p ≠ [] →
    ∃ e < q.ne, cvEnd q v p = q.eso e ∨ cvEnd q v p = q.esp e := by
  intro p; induction p with
  | nil => intro _ _ h; exact absurd rfl h
  | cons s p ih =>
    intro v hw _
    obtain ⟨hs, _, hw'⟩ := hw
    cases p with
    | nil =>
      refine ⟨s.e, hs, ?_⟩
      show s.tgt q = _ ∨ s.tgt q = _
      unfold Step.tgt; cases s.fwd <;> simp
    | cons t p => exact ih (s.tgt q) hw' (by simp)

/-- **Path vanishing from a family of certificates** covering all nodes of the graph: every walk
of length `≥ L` has zero path matrix, on every F-flat configuration over every commutative ring. -/
theorem cv_paths_vanish {R : Type} [Lean.Grind.CommRing R] (q : OSQ) (hq : q.WF) (Q : Config R)
    (hQ : FFlat q Q) (L : Nat) (hL : 0 < L) (certs : List CvCert)
    (hc : ∀ C ∈ certs, C.check q = true ∧ C.lv.length ≤ L)
    (hcov : ∀ e < q.ne, (∃ C ∈ certs, C.i = q.eso e) ∧ (∃ C ∈ certs, C.i = q.esp e)) :
    ∀ (p : List Step) (v : Nat), cvWalk q v p → L ≤ p.length →
      MEq (q.dim v) (q.dim (cvEnd q v p)) (cvP q Q p) zm := by
  intro p v hw hlen
  obtain ⟨e, he, hend⟩ := cvEnd_mem q p v hw (by intro h; subst h; simp at hlen; omega)
  obtain ⟨C, hC, hCi⟩ : ∃ C ∈ certs, C.i = cvEnd q v p := by
    rcases hend with h | h
    · obtain ⟨C, hC, hi⟩ := (hcov e he).1; exact ⟨C, hC, hi.trans h.symm⟩
    · obtain ⟨C, hC, hi⟩ := (hcov e he).2; exact ⟨C, hC, hi.trans h.symm⟩
  have := C.path_zero q Q hq hQ (hc C hC).1 p v hw hCi.symm (by have := (hc C hC).2; omega)
  rw [hCi] at this
  exact this

end N2.HW
