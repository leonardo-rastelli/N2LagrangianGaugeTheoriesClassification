import Targets.HiggslessFinB
import N2Classification.Higgsless.Cover.ChAll
import N2Classification.Higgsless.Cover.ChJ20

/-!
# Branch `ub-chains` (`ch_`): the `c = 6` chains of `fb_hCrest`

`fb_hCrest` (`Targets/HiggslessFinB.lean`) is reduced to `ch_hCrest` (`chOpen`): an end gadget
`16` or `17` (catalogue ends `#37`, `#34`, the rank-6 absorbers) against `5, 7, 8` (`L = 0`) or
`5, 7, 8, 14` (`L ≥ 1`).  Proved:

* `L = 0` (`ch0_all`): two spinor ends `5, 7, 8`; a spinor end against `9–13, 15, 18` (the
  `TkEnd` witness with the `Spin(7)` root in place of the trunk `SO(8)`); a spinor end against `14`
  (`B43_1` with its `SO(4)`);
* `L ≥ 1` (`chT_all`): both ends in `5, 7, 8, 14` (`#20, #14, #11, #43`, block `mxY`) or both in
  `16, 17` (`#37, #34`, the rank-6 block `r6_Y` of `ub-rank6`), through the embedding
  `trunk (tkX eA) eB (2K) → fa_skC (K + 1) a b` and uniform trunk insertion.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue HU

/-- The open pairs: `L = 0` with an end `16` or `17`; `L ≥ 1` with exactly one end in `16, 17`. -/
def chOpen (L a b : Nat) : Bool :=
  if L = 0 then [16, 17].contains a || [16, 17].contains b
  else [16, 17].contains a != [16, 17].contains b

/-- **Remaining `c = 6` chains** (`chOpen`): concretely `L = 0` with `{a, b} = {s, r}`,
`s ∈ {5, 7, 8}`, `r ∈ {16, 17}`, and `L ≥ 1` with `{a, b} = {s, r}`, `s ∈ {5, 7, 8, 14}`,
`r ∈ {16, 17}` (the hard ends `#20, #14, #11, #43` against the rank-6 ends `#37, #34`). -/
def ch_hCrest : Prop :=
  HLCover (fun fs c => D4Uniform fs c ∧ ∃ L a b, fa_cOK L a b ∧ chOpen L a b = true ∧
    a ∉ fbEasy0 ∧ b ∉ fbEasy0 ∧ (L = 0 ∨ (a ∉ fbEasy ∧ b ∉ fbEasy)) ∧ Realizes (fa_skC L a b) fs c)

theorem ch_cEnd_len : fa_cEnd.length = 19 := by decide

def ch_k0 (a b : Nat) : Bool :=
  fbEasy0.contains a || fbEasy0.contains b || ((faCE a).2.2 && (faCE b).2.2) ||
    [16, 17].contains a || [16, 17].contains b || ch0List.contains (a, b)
def ch_kT (a b : Nat) : Bool :=
  fbEasy.contains a || fbEasy.contains b || ([16, 17].contains a != [16, 17].contains b) ||
    chTList.contains (a, b)

theorem ch_k0_all : ∀ a < 19, ∀ b < 19, ch_k0 a b = true := by decide
theorem ch_kT_all : ∀ a < 19, ∀ b < 19, ch_kT a b = true := by decide

theorem ch_key0 (a : Nat) (ha : a < 19) (b : Nat) (hb : b < 19) (ha0 : a ∉ fbEasy0)
    (hb0 : b ∉ fbEasy0) (hf : ¬ ((faCE a).2.2 = true ∧ (faCE b).2.2 = true))
    (h67 : ¬ (a ∈ [16, 17] ∨ b ∈ [16, 17])) : (a, b) ∈ ch0List := by
  have := ch_k0_all a ha b hb
  simp only [ch_k0, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true] at this
  rcases this with ((((h | h) | h) | h) | h) | h
  · exact absurd h ha0
  · exact absurd h hb0
  · exact absurd h hf
  · exact absurd (Or.inl h) h67
  · exact absurd (Or.inr h) h67
  · exact h

theorem ch_keyT (a : Nat) (ha : a < 19) (b : Nat) (hb : b < 19) (ha' : a ∉ fbEasy)
    (hb' : b ∉ fbEasy) (h67 : ([16, 17].contains a != [16, 17].contains b) = false) :
    (a, b) ∈ chTList := by
  have := ch_kT_all a ha b hb
  simp only [ch_kT, Bool.or_eq_true] at this
  rcases this with ((h | h) | h) | h
  · exact absurd (List.contains_iff_mem.mp h) ha'
  · exact absurd (List.contains_iff_mem.mp h) hb'
  · rw [h67] at h; exact absurd h (by decide)
  · exact List.contains_iff_mem.mp h

/-- **`fb_hCrest` from the chains with an end `16` or `17`.** -/
theorem ch_hCrest_of (h : ch_hCrest) : fb_hCrest := by
  intro fs c hfs hconn hpos hv hcf hff hn ⟨hU, L, a, b, hok, ha0, hb0, hLe, hR⟩
  by_cases ho : chOpen L a b = true
  · exact h fs c hfs hconn hpos hv hcf hff hn ⟨hU, L, a, b, hok, ho, ha0, hb0, hLe, hR⟩
  right
  have ha : a < 19 := ch_cEnd_len ▸ hok.1
  have hb : b < 19 := ch_cEnd_len ▸ hok.2.1
  by_cases hL : L = 0
  · subst hL
    have h67 : ¬ (a ∈ [16, 17] ∨ b ∈ [16, 17]) := by
      intro h'; apply ho; simp only [chOpen, if_true, Bool.or_eq_true, List.contains_iff_mem]
      exact h'
    exact ch0_all (ch_key0 a ha b hb ha0 hb0 (hok.2.2 rfl) h67) hfs hff hU hR
  · rcases hLe with h0 | ⟨ha', hb'⟩
    · exact absurd h0 hL
    · have h67 : ([16, 17].contains a != [16, 17].contains b) = false := by
        simpa [chOpen, hL] using ho
      exact chT_all (by omega) (ch_keyT a ha b hb ha' hb' h67) hfs hff hU hR

/-- **`fa_hC` from `ch_hCrest`.** -/
theorem ch_hC (h : ch_hCrest) : fa_hC := fb_hC_of (ch_hCrest_of h)

/-! ## `ch_hCrest` holds (`Cover/ChJ2.lean`, `Cover/ChJ20.lean`: the `J₂` flow) -/

def chJ0List : List (Nat × Nat) := [(5, 16), (16, 5), (5, 17), (17, 5), (7, 16), (16, 7), (7, 17), (17, 7), (8, 16), (16, 8), (8, 17), (17, 8)]
def chJTList : List (Nat × Nat) := [(16, 5), (16, 7), (16, 8), (16, 14), (17, 5), (17, 7), (17, 8), (17, 14), (5, 16), (7, 16), (8, 16), (14, 16), (5, 17), (7, 17), (8, 17), (14, 17)]

theorem chJ0_all {a b : Nat} (h : (a, b) ∈ chJ0List) : ChWit 0 a b := by
  simp only [chJ0List, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact chJ0_5_16_wit
  · exact chJ0_16_5_wit
  · exact chJ0_5_17_wit
  · exact chJ0_17_5_wit
  · exact chJ0_7_16_wit
  · exact chJ0_16_7_wit
  · exact chJ0_7_17_wit
  · exact chJ0_17_7_wit
  · exact chJ0_8_16_wit
  · exact chJ0_16_8_wit
  · exact chJ0_8_17_wit
  · exact chJ0_17_8_wit

theorem chJT_all {L a b : Nat} (hL : 1 ≤ L) (h : (a, b) ∈ chJTList) : ChWit L a b := by
  simp only [chJTList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact chJ_16_5_wit hL
  · exact chJ_16_7_wit hL
  · exact chJ_16_8_wit hL
  · exact chJ_16_14_wit hL
  · exact chJ_17_5_wit hL
  · exact chJ_17_7_wit hL
  · exact chJ_17_8_wit hL
  · exact chJ_17_14_wit hL
  · exact chJ_5_16_wit hL
  · exact chJ_7_16_wit hL
  · exact chJ_8_16_wit hL
  · exact chJ_14_16_wit hL
  · exact chJ_5_17_wit hL
  · exact chJ_7_17_wit hL
  · exact chJ_8_17_wit hL
  · exact chJ_14_17_wit hL

def chJ_k0 (a b : Nat) : Bool :=
  fbEasy0.contains a || fbEasy0.contains b || ((faCE a).2.2 && (faCE b).2.2) ||
    !([16, 17].contains a || [16, 17].contains b) || chJ0List.contains (a, b)
def chJ_kT (a b : Nat) : Bool :=
  fbEasy.contains a || fbEasy.contains b || !([16, 17].contains a != [16, 17].contains b) ||
    chJTList.contains (a, b)

theorem chJ_k0_all : ∀ a < 19, ∀ b < 19, chJ_k0 a b = true := by decide
theorem chJ_kT_all : ∀ a < 19, ∀ b < 19, chJ_kT a b = true := by decide

/-- **`ch_hCrest` holds**: the chains with exactly one end in `16, 17` (`L ≥ 1`), or an end
`16, 17` against `5, 7, 8` (`L = 0`), carry the `J₂` flow. -/
theorem ch_hCrest_ok : ch_hCrest := by
  intro fs c hfs _ _ _ _ hff _ ⟨hU, L, a, b, hok, ho, ha0, hb0, hLe, hR⟩
  right
  have ha : a < 19 := ch_cEnd_len ▸ hok.1
  have hb : b < 19 := ch_cEnd_len ▸ hok.2.1
  by_cases hL : L = 0
  · subst hL
    have hk := chJ_k0_all a ha b hb
    simp only [chOpen, if_true] at ho
    simp only [chJ_k0, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      Bool.not_eq_true'] at hk
    rcases hk with (((h | h) | h) | h) | h
    · exact absurd h ha0
    · exact absurd h hb0
    · exact absurd h (hok.2.2 rfl)
    · rw [h] at ho; exact absurd ho (by decide)
    · exact chJ0_all h hfs hff hU hR
  · have hk := chJ_kT_all a ha b hb
    simp only [chOpen, hL, if_false] at ho
    simp only [chJ_kT, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hk
    rcases hLe with h0 | ⟨ha', hb'⟩
    · exact absurd h0 hL
    rcases hk with ((h | h) | h) | h
    · exact absurd h ha'
    · exact absurd h hb'
    · rw [h] at ho; exact absurd ho (by decide)
    · exact chJT_all (by omega) h hfs hff hU hR

/-- **`fa_hC` holds**: every `c = 6` chain. -/
theorem ch_hC_ok : fa_hC := ch_hC ch_hCrest_ok

end Higgsless
end N2
