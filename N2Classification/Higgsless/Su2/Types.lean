import N2Classification.Catalogue.SU2
import N2Classification.Higgsless.Defs

/-!
# The hypers of a flavor-free `SU(2)`-world content (`su2_`)

For a content in `InSU2World` (all factors `SU(2)`, spins `≤ 1`, load `8` at every node), a
flavor-free hyper (a half-hyper, so an odd number of doublet slots) is one of
* `½(2)` (`su2_isD`): one doublet slot;
* `½(2,2,2)` (`su2_isT`): three doublet slots (the trifundamental);
* `½(2,3)` (`su2_isM`): one doublet and one triplet slot;
(`su2_hyper_types`).  Proof: a triplet slot has load `≥ 4 · 2 · ∏(others)`, a doublet slot of a
pure-doublet hyper has load `≥ 2^{#other doublets}`, and the load is at most `8`.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-! ## Products over sub-lists -/

theorem su2_lprod_erase {F : Nat → Nat} : ∀ {S : List Nat} {x : Nat}, x ∈ S →
    lprod (S.map F) = lprod ((S.erase x).map F) * F x
  | [], _, h => absurd h (by simp)
  | y :: S, x, h => by
    by_cases hxy : y = x
    · subst hxy; simp [lprod, Nat.mul_comm]
    · have hx : x ∈ S := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hxy
        · exact h
      rw [List.erase_cons_tail (by simpa using hxy)]
      simp only [List.map_cons, lprod]
      rw [su2_lprod_erase hx, Nat.mul_assoc]

/-- A product over a sub-list of `range n` is at most the full product (factors `≥ 1`). -/
theorem su2_lprod_le_fprod {F : Nat → Nat} (h1 : ∀ b, 1 ≤ F b) :
    ∀ (n : Nat) (S : List Nat), S.Nodup → (∀ b ∈ S, b < n) → lprod (S.map F) ≤ fprod n F
  | 0, S, _, hS => by
    cases S with
    | nil => simp [lprod, fprod_zero]
    | cons b _ => exact absurd (hS b (by simp)) (by omega)
  | n + 1, S, hnd, hS => by
    rw [fprod_succ]
    by_cases hn : n ∈ S
    · rw [su2_lprod_erase hn]
      have ih := su2_lprod_le_fprod h1 n (S.erase n) (hnd.erase n) (fun b hb => by
        have hb' := (List.Nodup.mem_erase_iff hnd).mp hb
        have := hS b hb'.2; omega)
      exact Nat.mul_le_mul_right _ ih
    · have ih := su2_lprod_le_fprod h1 n S hnd (fun b hb => by
        have := hS b hb
        have : b ≠ n := fun h => hn (h ▸ hb)
        omega)
      have := h1 n
      calc lprod (S.map F) ≤ fprod n F := ih
        _ = fprod n F * 1 := (Nat.mul_one _).symm
        _ ≤ fprod n F * F n := Nat.mul_le_mul_left _ this

/-! ## Hypers -/

/-- Spin `≤ 1` at every slot. -/
def su2W (n : Nat) (h : SHyper) : Prop := ∀ a < n, wAt h a ∈ [[0], [1], [2]]

/-- The doublet slots. -/
def su2Dl (n : Nat) (h : SHyper) : List Nat := (List.range n).filter fun a => wAt h a == [1]
/-- The triplet slots. -/
def su2Tl (n : Nat) (h : SHyper) : List Nat := (List.range n).filter fun a => wAt h a == [2]

/-- `½(2)` at `a`. -/
def su2_isD (n : Nat) (h : SHyper) (a : Nat) : Prop :=
  a < n ∧ wAt h a = [1] ∧ ∀ x < n, x ≠ a → wAt h x = [0]
/-- `½(2,2,2)` at `a < b < d`. -/
def su2_isT (n : Nat) (h : SHyper) (a b d : Nat) : Prop :=
  a < b ∧ b < d ∧ d < n ∧ wAt h a = [1] ∧ wAt h b = [1] ∧ wAt h d = [1] ∧
    ∀ x < n, x ≠ a → x ≠ b → x ≠ d → wAt h x = [0]
/-- `½(2,3)`: doublet at `b`, triplet at `a`. -/
def su2_isM (n : Nat) (h : SHyper) (b a : Nat) : Prop :=
  b < n ∧ a < n ∧ b ≠ a ∧ wAt h b = [1] ∧ wAt h a = [2] ∧ ∀ x < n, x ≠ a → x ≠ b → wAt h x = [0]

theorem su2_dimS_pos (w : List Nat) : 1 ≤ dimS w := by
  unfold dimS; split <;> omega

theorem su2_mem_Dl {n : Nat} {h : SHyper} {a : Nat} : a ∈ su2Dl n h ↔ a < n ∧ wAt h a = [1] := by
  simp [su2Dl]

theorem su2_mem_Tl {n : Nat} {h : SHyper} {a : Nat} : a ∈ su2Tl n h ↔ a < n ∧ wAt h a = [2] := by
  simp [su2Tl]

/-- **Lower bound for the load**: other slots in a list `S` multiply. -/
theorem su2_load_ge {n : Nat} {h : SHyper} (hh : h.half = true) {a : Nat} {S : List Nat}
    (hnd : S.Nodup) (hS : ∀ b ∈ S, b < n) (ha : a ∉ S) :
    ellS (wAt h a) * lprod (S.map fun b => dimS (wAt h b)) ≤ su2Load n h a := by
  unfold su2Load mulH; rw [hh]; simp only [if_true, Nat.one_mul]
  apply Nat.mul_le_mul_left
  have e : S.map (fun b => dimS (wAt h b)) =
      S.map (fun b => if b = a then 1 else dimS (wAt h b)) :=
    List.map_congr_left fun b hb => by rw [if_neg (fun e => ha (by rw [← e]; exact hb))]
  rw [e]
  exact su2_lprod_le_fprod (fun b => by split <;> first | omega | exact su2_dimS_pos _) n S hnd hS

theorem su2_ssum_count (n : Nat) (p : Nat → Bool) :
    ssum n (fun a => if p a = true then 1 else 0) = ((List.range n).filter p).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ssum_succ, ih, List.range_succ, List.filter_append]
    cases hp : p n <;> simp [hp]

/-- The number of doublet slots of a valid half-hyper is odd. -/
theorem su2_Dl_odd {fs : List Factor} (hA : ∀ f ∈ fs, f = .A 1) {h : SHyper}
    (hv : Valid (gaugeOf fs) h) (hh : h.half = true) (hw : su2W fs.length h) :
    (su2Dl fs.length h).length % 2 = 1 := by
  obtain ⟨_, hodd⟩ := hv.2.2.2 hh
  unfold numPseudo at hodd
  rw [len_gaugeOf] at hodd
  have e : ssum fs.length (fun a => if (fac (gaugeOf fs) a).pseudoreal (wAt h a) then 1 else 0) =
      ssum fs.length (fun a => if (wAt h a == [1]) = true then 1 else 0) := by
    unfold ssum; congr 1
    apply List.map_congr_left
    intro a ha
    have ha := List.mem_range.mp ha
    rw [fac_gaugeOf fs ha, getD_A1 hA ha]
    have := hw a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h0 | h0 | h0 <;> rw [h0] <;> decide
  rw [e, su2_ssum_count] at hodd
  exact hodd

theorem su2_lprod_two (x y : Nat) : lprod [x, y] = x * y := by simp [lprod]

/-- **The three hyper types.** -/
theorem su2_hyper_types {fs : List Factor} (hA : ∀ f ∈ fs, f = .A 1) {h : SHyper}
    (hv : Valid (gaugeOf fs) h) (hh : h.half = true) (hw : su2W fs.length h)
    (hl : ∀ a < fs.length, su2Load fs.length h a ≤ 8) :
    (su2Tl fs.length h = [] ∧ ∃ a, su2Dl fs.length h = [a]) ∨
      (su2Tl fs.length h = [] ∧ ∃ a b d, su2Dl fs.length h = [a, b, d]) ∨
      (∃ t a, su2Tl fs.length h = [t] ∧ su2Dl fs.length h = [a]) := by
  generalize hn : fs.length = n at hw hl
  have hodd := su2_Dl_odd hA hv hh (hn ▸ hw)
  rw [hn] at hodd
  have hDnd : (su2Dl n h).Nodup := List.nodup_range.sublist List.filter_sublist
  have hDs : (su2Dl n h).Pairwise (· < ·) := (List.pairwise_lt_range (n := n)).filter _
  have hDlt : ∀ b ∈ su2Dl n h, b < n := fun b hb => (su2_mem_Dl.mp hb).1
  have hw' : ∀ x < n, wAt h x = [0] ∨ wAt h x = [1] ∨ wAt h x = [2] := fun x hx => by
    have := hw x hx; simpa using this
  cases hT : su2Tl n h with
  | cons t T' =>
    -- a triplet slot: the hyper is `½(2,3)`
    right; right
    have ht := su2_mem_Tl.mp (hT ▸ List.mem_cons_self : t ∈ su2Tl n h)
    have hTnd : (su2Tl n h).Nodup := List.nodup_range.sublist List.filter_sublist
    cases hD : su2Dl n h with
    | nil => rw [hD] at hodd; simp at hodd
    | cons a D' =>
      have ha := su2_mem_Dl.mp (hD ▸ List.mem_cons_self : a ∈ su2Dl n h)
      have hat : a ≠ t := fun e => by rw [e, ht.2] at ha; exact absurd ha.2 (by decide)
      have hz : ∀ x < n, x ≠ t → x ≠ a → wAt h x = [0] := fun x hx h1 h2 => by
        rcases hw' x hx with h0 | h0 | h0
        · exact h0
        all_goals
          exfalso
          have hb := su2_load_ge (n := n) (h := h) hh (a := t) (S := [a, x])
            (by simp [hat, Ne.symm h2]) (by simp [ha.1, hx]) (by simp [Ne.symm hat, Ne.symm h1])
          have := hl t ht.1
          simp only [List.map_cons, List.map_nil, su2_lprod_two] at hb
          rw [ht.2, ha.2, h0] at hb
          simp [ellS, dimS] at hb
          omega
      refine ⟨t, a, ?_, ?_⟩
      · cases T' with
        | nil => rfl
        | cons x _ =>
          exfalso
          have hx : x ∈ su2Tl n h := by rw [hT]; simp
          have hxm := su2_mem_Tl.mp hx
          have hxt : x ≠ t := by
            intro e; rw [hT] at hTnd; subst e; simp at hTnd
          have hxa : x ≠ a := fun e => by rw [e, ha.2] at hxm; exact absurd hxm.2 (by decide)
          rw [hz x hxm.1 hxt hxa] at hxm; exact absurd hxm.2 (by decide)
      · cases D' with
        | nil => rfl
        | cons x _ =>
          exfalso
          have hx : x ∈ su2Dl n h := by rw [hD]; simp
          have hxm := su2_mem_Dl.mp hx
          have hxa : x ≠ a := by
            intro e; rw [hD] at hDnd; subst e; simp at hDnd
          have hxt : x ≠ t := fun e => by rw [e, ht.2] at hxm; exact absurd hxm.2 (by decide)
          rw [hz x hxm.1 hxt hxa] at hxm; exact absurd hxm.2 (by decide)
  | nil =>
    have hno2 : ∀ x < n, wAt h x ≠ [2] := fun x hx e => by
      have : x ∈ su2Tl n h := su2_mem_Tl.mpr ⟨hx, e⟩
      rw [hT] at this; simp at this
    have hother : ∀ x < n, x ∉ su2Dl n h → wAt h x = [0] := fun x hx hn' => by
      rcases hw' x hx with h0 | h0 | h0
      · exact h0
      · exact absurd (su2_mem_Dl.mpr ⟨hx, h0⟩) hn'
      · exact absurd h0 (hno2 x hx)
    match hD : su2Dl n h with
    | [] => rw [hD] at hodd; simp at hodd
    | [a] => exact Or.inl ⟨rfl, a, rfl⟩
    | [a, b] => rw [hD] at hodd; simp at hodd
    | [a, b, d] => exact Or.inr (Or.inl ⟨rfl, a, b, d, rfl⟩)
    | a :: b :: d :: e :: rest =>
      exfalso
      rw [hD] at hDnd hDlt hodd
      cases rest with
      | nil => simp at hodd
      | cons f rest' =>
        have ha := su2_mem_Dl.mp (by rw [hD]; simp : a ∈ su2Dl n h)
        have hb := su2_mem_Dl.mp (by rw [hD]; simp : b ∈ su2Dl n h)
        have hd := su2_mem_Dl.mp (by rw [hD]; simp : d ∈ su2Dl n h)
        have he := su2_mem_Dl.mp (by rw [hD]; simp : e ∈ su2Dl n h)
        have hf := su2_mem_Dl.mp (by rw [hD]; simp : f ∈ su2Dl n h)
        have hsub : [b, d, e, f].Sublist (a :: b :: d :: e :: f :: rest') :=
          .cons _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _)))))
        have hnd4 := hDnd.sublist hsub
        have hsub2 : [b, d, e, f].Sublist (b :: d :: e :: f :: rest') :=
          .cons₂ _ (.cons₂ _ (.cons₂ _ (.cons₂ _ (List.nil_sublist _))))
        have hna : a ∉ [b, d, e, f] := fun hm => (List.nodup_cons.mp hDnd).1 (hsub2.subset hm)
        have hbnd := su2_load_ge (n := n) (h := h) hh (a := a) (S := [b, d, e, f]) hnd4
          (by simp [hb.1, hd.1, he.1, hf.1]) hna
        have := hl a ha.1
        simp only [List.map_cons, List.map_nil, lprod, ha.2, hb.2, hd.2, he.2, hf.2] at hbnd
        simp [ellS, dimS] at hbnd
        omega

end Higgsless
end N2
