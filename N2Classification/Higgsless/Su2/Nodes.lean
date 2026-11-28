import N2Classification.Higgsless.Su2.Types

/-!
# Nodes of a flavor-free `SU(2)`-world content (`su2_`)

`su2_load_split`: the load of a hyper at a node is `iD + 4 iT + 3 iMd + 8 iMt` (`½(2)` at the
node, a trifundamental leg, the doublet resp. the triplet of a `½(2,3)`).
`su2_node`: at every node the counts are `(n_D, n_Md, n_T, n_Mt) = (0,0,0,1)`, `(0,0,2,0)` or
`(1,1,1,0)` — the three node types (the `SO(3)` end of a handle, two trifundamentals, one
trifundamental and a handle `½(2,3) ⊕ ½(2)`).  Two `½(2)` at one node would be the same irrep,
which flavor-freeness excludes.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

section
variable {n : Nat} {h : SHyper}

theorem su2_zero_of (hw : su2W n h) {x : Nat} (hx : x < n) (hd : x ∉ su2Dl n h)
    (ht : x ∉ su2Tl n h) : wAt h x = [0] := by
  have := hw x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e
  · exact e
  · exact absurd (su2_mem_Dl.mpr ⟨hx, e⟩) hd
  · exact absurd (su2_mem_Tl.mpr ⟨hx, e⟩) ht

theorem su2_Dl_pairwise : (su2Dl n h).Pairwise (· < ·) := (List.pairwise_lt_range (n := n)).filter _

theorem su2_fprod_ones {n : Nat} {F : Nat → Nat} (h1 : ∀ b < n, F b = 1) : fprod n F = 1 :=
  fprod_one h1

/-- Load of a trifundamental. -/
theorem su2_load_T (hw : su2W n h) (hh : h.half = true) {p q r : Nat} (hT : su2Tl n h = [])
    (hD : su2Dl n h = [p, q, r]) {a : Nat} (ha : a < n) :
    su2Load n h a = if a = p ∨ a = q ∨ a = r then 4 else 0 := by
  have hs := (su2_Dl_pairwise (n := n) (h := h))
  rw [hD] at hs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hs
  have hm : ∀ y, y ∈ su2Dl n h ↔ y = p ∨ y = q ∨ y = r := fun y => by rw [hD]; simp
  have wp := (su2_mem_Dl.mp ((hm p).mpr (Or.inl rfl)))
  have wq := (su2_mem_Dl.mp ((hm q).mpr (Or.inr (Or.inl rfl))))
  have wr := (su2_mem_Dl.mp ((hm r).mpr (Or.inr (Or.inr rfl))))
  have hz : ∀ x < n, x ≠ p → x ≠ q → x ≠ r → wAt h x = [0] := fun x hx h1 h2 h3 =>
    su2_zero_of hw hx (fun hm' => by rcases (hm x).mp hm' with e | e | e <;> contradiction)
      (by rw [hT]; simp)
  unfold su2Load mulH; rw [hh]; simp only [if_true, Nat.one_mul]
  have two : ∀ u v, u < n → v < n → u ≠ v → wAt h u = [1] → wAt h v = [1] →
      (∀ x < n, x ≠ a → x ≠ u → x ≠ v → wAt h x = [0]) → a ≠ u → a ≠ v →
      fprod n (fun b => if b = a then 1 else dimS (wAt h b)) = 4 := by
    intro u v hu hv huv h1 h2 hzz hau hav
    rw [fprod_two hu hv huv (fun b hb h1' h2' => by
      by_cases hba : b = a
      · rw [if_pos hba]
      · rw [if_neg hba, hzz b hb hba h1' h2']; rfl)]
    rw [if_neg (Ne.symm hau), if_neg (Ne.symm hav), h1, h2]; rfl
  by_cases hp : a = p
  · subst hp
    rw [if_pos (Or.inl rfl), wp.2,
      two q r wq.1 wr.1 (by omega) wq.2 wr.2 (fun x hx h1 h2 h3 => hz x hx h1 h2 h3) (by omega) (by omega)]
    rfl
  by_cases hq : a = q
  · subst hq
    rw [if_pos (Or.inr (Or.inl rfl)), wq.2,
      two p r wp.1 wr.1 (by omega) wp.2 wr.2 (fun x hx h1 h2 h3 => hz x hx h2 h1 h3) (by omega) (by omega)]
    rfl
  by_cases hr : a = r
  · subst hr
    rw [if_pos (Or.inr (Or.inr rfl)), wr.2,
      two p q wp.1 wq.1 (by omega) wp.2 wq.2 (fun x hx h1 h2 h3 => hz x hx h2 h3 h1) (by omega) (by omega)]
    rfl
  rw [if_neg (by omega), hz a ha hp hq hr]; simp [ellS]

/-- Load of a `½(2,3)` (doublet `b`, triplet `t`). -/
theorem su2_load_M (hw : su2W n h) (hh : h.half = true) {t b : Nat} (hT : su2Tl n h = [t])
    (hD : su2Dl n h = [b]) {a : Nat} (ha : a < n) :
    su2Load n h a = if a = b then 3 else if a = t then 8 else 0 := by
  have wb := su2_mem_Dl.mp (by rw [hD]; simp : b ∈ su2Dl n h)
  have wt := su2_mem_Tl.mp (by rw [hT]; simp : t ∈ su2Tl n h)
  have hbt : b ≠ t := fun e => by rw [e, wt.2] at wb; exact absurd wb.2 (by decide)
  have hz : ∀ x < n, x ≠ b → x ≠ t → wAt h x = [0] := fun x hx h1 h2 =>
    su2_zero_of hw hx (by rw [hD]; simpa using h1) (by rw [hT]; simpa using h2)
  unfold su2Load mulH; rw [hh]; simp only [if_true, Nat.one_mul]
  have one : ∀ u, u < n → u ≠ a → (∀ x < n, x ≠ a → x ≠ u → wAt h x = [0]) →
      fprod n (fun x => if x = a then 1 else dimS (wAt h x)) = dimS (wAt h u) := by
    intro u hu hua hzz
    rw [fprod_single hu (fun x hx hxu => by
      by_cases hxa : x = a
      · rw [if_pos hxa]
      · rw [if_neg hxa, hzz x hx hxa hxu]; rfl), if_neg hua]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, wb.2, one t wt.1 (Ne.symm hbt) (fun x hx h1 h2 => hz x hx h1 h2), wt.2]; rfl
  by_cases hat : a = t
  · subst hat
    rw [if_neg hab, if_pos rfl, wt.2, one b wb.1 hbt (fun x hx h1 h2 => hz x hx h2 h1), wb.2]; rfl
  rw [if_neg hab, if_neg hat, hz a ha hab hat]; simp [ellS]

/-- Load of a `½(2)`. -/
theorem su2_load_D (hw : su2W n h) (hh : h.half = true) {b : Nat} (hT : su2Tl n h = [])
    (hD : su2Dl n h = [b]) {a : Nat} (ha : a < n) :
    su2Load n h a = if a = b then 1 else 0 := by
  have wb := su2_mem_Dl.mp (by rw [hD]; simp : b ∈ su2Dl n h)
  have hz : ∀ x < n, x ≠ b → wAt h x = [0] := fun x hx h1 =>
    su2_zero_of hw hx (by rw [hD]; simpa using h1) (by rw [hT]; simp)
  unfold su2Load mulH; rw [hh]; simp only [if_true, Nat.one_mul]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, wb.2, fprod_one (fun x hx => by
      by_cases hxa : x = a
      · rw [if_pos hxa]
      · rw [if_neg hxa, hz x hx hxa]; rfl)]; rfl
  rw [if_neg hab, hz a ha hab]; simp [ellS]

/-! ## Indicators -/

/-- `½(2)` at `a`. -/
def su2iD (n : Nat) (h : SHyper) (a : Nat) : Nat :=
  if su2Tl n h = [] ∧ su2Dl n h = [a] then 1 else 0
/-- A trifundamental leg at `a`. -/
def su2iT (n : Nat) (h : SHyper) (a : Nat) : Nat :=
  if su2Tl n h = [] ∧ (su2Dl n h).length = 3 ∧ a ∈ su2Dl n h then 1 else 0
/-- The doublet of a `½(2,3)` at `a`. -/
def su2iMd (n : Nat) (h : SHyper) (a : Nat) : Nat :=
  if (su2Tl n h).length = 1 ∧ su2Dl n h = [a] then 1 else 0
/-- The triplet of a `½(2,3)` at `a`. -/
def su2iMt (n : Nat) (h : SHyper) (a : Nat) : Nat :=
  if su2Tl n h = [a] ∧ (su2Dl n h).length = 1 then 1 else 0

/-- The type data of a hyper (`su2_hyper_types`). -/
def su2Typed (n : Nat) (h : SHyper) : Prop :=
  (su2Tl n h = [] ∧ ∃ a, su2Dl n h = [a]) ∨ (su2Tl n h = [] ∧ ∃ a b d, su2Dl n h = [a, b, d]) ∨
    (∃ t a, su2Tl n h = [t] ∧ su2Dl n h = [a])

theorem su2_load_split (hw : su2W n h) (hh : h.half = true) (hty : su2Typed n h) {a : Nat}
    (ha : a < n) :
    su2Load n h a = su2iD n h a + 4 * su2iT n h a + 3 * su2iMd n h a + 8 * su2iMt n h a := by
  unfold su2iD su2iT su2iMd su2iMt
  rcases hty with ⟨hT, b, hD⟩ | ⟨hT, p, q, r, hD⟩ | ⟨t, b, hT, hD⟩
  · rw [su2_load_D hw hh hT hD ha, hT, hD]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · rw [su2_load_T hw hh hT hD ha, hT, hD]
    by_cases hx : a = p ∨ a = q ∨ a = r
    · rw [if_pos hx]; simp [hx]
    · rw [if_neg hx]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      simp [hx]
  · rw [su2_load_M hw hh hT hD ha, hT, hD]
    have wb := su2_mem_Dl.mp (by rw [hD]; simp : b ∈ su2Dl n h)
    have wt := su2_mem_Tl.mp (by rw [hT]; simp : t ∈ su2Tl n h)
    have hbt : b ≠ t := fun e => by rw [e, wt.2] at wb; exact absurd wb.2 (by decide)
    by_cases hab : a = b
    · subst hab; simp [hbt, Ne.symm hbt]
    by_cases hat : a = t
    · subst hat; simp [hab, Ne.symm hab, hbt, Ne.symm hbt]
    simp [hab, hat, Ne.symm hab, Ne.symm hat]

end

/-! ## Two `½(2)` at one node are equal -/

theorem su2_ws_eq {n : Nat} {h h' : SHyper} (hl : h.ws.length = n) (hl' : h'.ws.length = n)
    (hw : ∀ x < n, wAt h x = wAt h' x) : h.ws = h'.ws := by
  apply List.ext_getElem (by rw [hl, hl'])
  intro i h1 h2
  have := hw i (by omega)
  simp only [wAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this

theorem su2_len_le_one {α : Type} : ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x = y) →
    l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | x :: y :: _, hnd, h => by
    have := h x (by simp) y (by simp)
    subst this
    simp at hnd

theorem su2_lsum_ind {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    lsum (l.map fun x => if p x then 1 else 0) = (l.filter fun x => decide (p x)).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, lsum, List.filter_cons]
    by_cases hx : p x <;> simp [hx, ih] <;> omega

/-! ## The node equation -/

section
variable {fs : List Factor} {c : List SHyper}

/-- The hypotheses on a flavor-free `SU(2)`-world content. -/
structure Su2Ctx (fs : List Factor) (c : List SHyper) : Prop where
  hA : ∀ f ∈ fs, f = .A 1
  valid : ∀ h ∈ c, Valid (gaugeOf fs) h
  hw : ∀ h ∈ c, su2W fs.length h
  half : ∀ h ∈ c, h.half = true
  nd : c.Nodup
  load : ∀ a < fs.length, lsum (c.map fun h => su2Load fs.length h a) = 8

theorem Su2Ctx.of (hs : InSU2World fs c) (hff : FlavorFree fs c) : Su2Ctx fs c where
  hA := hs.1
  valid h hm := (hs.2.1 h hm).1
  hw h hm a ha := (hs.2.1 h hm).2 a ha
  half := hff.1
  nd := hff.2
  load := hs.2.2

theorem Su2Ctx.load_le (C : Su2Ctx fs c) {h : SHyper} (hm : h ∈ c) {a : Nat} (ha : a < fs.length) :
    su2Load fs.length h a ≤ 8 := by
  rw [← C.load a ha]
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hm
  simp only [List.map_append, List.map_cons, lsum_append, lsum]
  omega

theorem Su2Ctx.typed (C : Su2Ctx fs c) {h : SHyper} (hm : h ∈ c) : su2Typed fs.length h :=
  su2_hyper_types C.hA (C.valid h hm) (C.half h hm) (C.hw h hm) (fun a ha => C.load_le hm ha)

theorem Su2Ctx.nD_le (C : Su2Ctx fs c) {a : Nat} :
    lsum (c.map fun h => su2iD fs.length h a) ≤ 1 := by
  unfold su2iD
  rw [su2_lsum_ind]
  apply su2_len_le_one (C.nd.sublist List.filter_sublist)
  intro x hx y hy
  obtain ⟨hxm, hxp⟩ := List.mem_filter.mp hx
  obtain ⟨hym, hyp⟩ := List.mem_filter.mp hy
  simp only [decide_eq_true_eq] at hxp hyp
  have hlx : x.ws.length = fs.length := by simpa [gaugeOf] using (C.valid x hxm).1
  have hly : y.ws.length = fs.length := by simpa [gaugeOf] using (C.valid y hym).1
  have wx : ∀ z < fs.length, wAt x z = if z = a then [1] else [0] := fun z hz => by
    by_cases hza : z = a
    · subst hza; rw [if_pos rfl]; exact (su2_mem_Dl.mp (by rw [hxp.2]; simp)).2
    · rw [if_neg hza]
      exact su2_zero_of (C.hw x hxm) hz (by rw [hxp.2]; simpa using hza) (by rw [hxp.1]; simp)
  have wy : ∀ z < fs.length, wAt y z = if z = a then [1] else [0] := fun z hz => by
    by_cases hza : z = a
    · subst hza; rw [if_pos rfl]; exact (su2_mem_Dl.mp (by rw [hyp.2]; simp)).2
    · rw [if_neg hza]
      exact su2_zero_of (C.hw y hym) hz (by rw [hyp.2]; simpa using hza) (by rw [hyp.1]; simp)
  have hws := su2_ws_eq hlx hly (fun z hz => by rw [wx z hz, wy z hz])
  have hhalf : x.half = y.half := by rw [C.half x hxm, C.half y hym]
  cases x; cases y; simp only at hws hhalf; subst hws; subst hhalf; rfl

/-- Node counts. -/
def su2N1 (fs : List Factor) (c : List SHyper) (a : Nat) : Nat := lsum (c.map fun h => su2iD fs.length h a)
def su2N3 (fs : List Factor) (c : List SHyper) (a : Nat) : Nat := lsum (c.map fun h => su2iMd fs.length h a)
def su2N4 (fs : List Factor) (c : List SHyper) (a : Nat) : Nat := lsum (c.map fun h => su2iT fs.length h a)
def su2N8 (fs : List Factor) (c : List SHyper) (a : Nat) : Nat := lsum (c.map fun h => su2iMt fs.length h a)

/-- **The node types.** -/
theorem Su2Ctx.node (C : Su2Ctx fs c) {a : Nat} (ha : a < fs.length) :
    (su2N1 fs c a = 0 ∧ su2N3 fs c a = 0 ∧ su2N4 fs c a = 0 ∧ su2N8 fs c a = 1) ∨
    (su2N1 fs c a = 0 ∧ su2N3 fs c a = 0 ∧ su2N4 fs c a = 2 ∧ su2N8 fs c a = 0) ∨
    (su2N1 fs c a = 1 ∧ su2N3 fs c a = 1 ∧ su2N4 fs c a = 1 ∧ su2N8 fs c a = 0) := by
  have hle : su2N1 fs c a ≤ 1 := C.nD_le
  have h8 := C.load a ha
  have e : lsum (c.map fun h => su2Load fs.length h a) =
      su2N1 fs c a + 4 * su2N4 fs c a + 3 * su2N3 fs c a + 8 * su2N8 fs c a := by
    rw [lsum_map_congr (g := fun h => su2iD fs.length h a + 4 * su2iT fs.length h a +
      3 * su2iMd fs.length h a + 8 * su2iMt fs.length h a) (fun h hm =>
        su2_load_split (C.hw h hm) (C.half h hm) (C.typed hm) ha)]
    simp only [lsum_map_add, lsum_map_mul, su2N1, su2N3, su2N4, su2N8]
  rw [e] at h8
  generalize su2N1 fs c a = n1 at hle h8 ⊢
  generalize su2N3 fs c a = n3 at h8 ⊢
  generalize su2N4 fs c a = n4 at h8 ⊢
  generalize su2N8 fs c a = n8 at h8 ⊢
  have h3 : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 := by omega
  have h4 : n4 = 0 ∨ n4 = 1 ∨ n4 = 2 := by omega
  have h1 : n1 = 0 ∨ n1 = 1 := by omega
  rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;>
    rcases h1 with rfl | rfl <;> omega

end

end Higgsless
end N2
