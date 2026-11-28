import N2Classification.Catalogue.Search.Memo

/-!
# Memo tables for the kernel

A table is a binary search tree `Tb` of entries `(state, summaries)` keyed by `stKey` (any key
works for soundness: `find` compares the state itself). `T tb st` is the tabulated list, the
domain is the set of tabulated states. **`memoOK_of_check`**: if every entry passes `chkE` (child
states tabulated, `stepS` contained in the entry), the table satisfies `MemoOK`; the check can be
split into ranges of the entry list `nodes tb` (`chkRange`), one kernel file each.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

def kcode : Kind → Nat
  | .fac (.A n) => 9 * n
  | .fac (.B n) => 9 * n + 1
  | .fac (.C n) => 9 * n + 2
  | .fac (.D n) => 9 * n + 3
  | .fac .G2 => 4
  | .fac .F4 => 5
  | .fac .E6 => 6
  | .fac .E7 => 7
  | .fac .E8 => 8
  | .so4 => 9000

def rcode : Rep → Nat
  | .F => 0 | .V => 1 | .adj => 2 | .L2 => 3 | .S => 4 | .seven => 5

def upcode : List (Rep × Kind × Rep) → Nat
  | [] => 0
  | (a, k, b) :: _ => 1 + rcode a + 6 * (rcode b + 6 * kcode k)

/-- The search key of a state. -/
def stKey (st : St) : Nat :=
  (((kcode st.k * 64 + st.pc) * 1048576 + upcode st.up) * 256 + st.yp) * 4 +
    (if st.root then 2 else 0) + (if st.strict then 1 else 0)

/-- A search tree of table entries. -/
inductive Tb where
  | nil
  | node (l : Tb) (key : Nat) (st : St) (L : List Sm) (r : Tb)

/-- Lookup (`none` if the state is not tabulated). -/
def Tb.find : Tb → Nat → St → Option (List Sm)
  | .nil, _, _ => none
  | .node l k s L r, key, st =>
    if key < k then l.find key st else if k < key then r.find key st
    else if s = st then some L else none

/-- All entries. -/
def Tb.nodes : Tb → List (St × List Sm)
  | .nil => []
  | .node l _ s L r => l.nodes ++ (s, L) :: r.nodes

def Tb.T (tb : Tb) (st : St) : List Sm := (tb.find (stKey st) st).getD []
def Tb.dom (tb : Tb) (st : St) : Bool := (tb.find (stKey st) st).isSome

theorem Tb.find_mem : ∀ {tb : Tb} {key : Nat} {st : St} {L : List Sm},
    tb.find key st = some L → (st, L) ∈ tb.nodes
  | .nil, _, _, _, h => by simp [Tb.find] at h
  | .node l k s L' r, key, st, L, h => by
    unfold Tb.find at h
    simp only [Tb.nodes, List.mem_append, List.mem_cons]
    split at h
    · exact .inl (Tb.find_mem h)
    · split at h
      · exact .inr (.inr (Tb.find_mem h))
      · split at h
        · rename_i e; cases h; subst e; exact .inr (.inl rfl)
        · simp at h

/-- The check of one entry. -/
def chkE (tb : Tb) (e : St × List Sm) : Bool :=
  closedAt tb.dom e.1 && (stepS tb.T e.1).all fun s => e.2.contains s

/-- The check of a range of entries. -/
def chkRange (tb : Tb) (i n : Nat) : Bool := ((tb.nodes.drop i).take n).all (chkE tb)

theorem memoOK_of_check {tb : Tb} (h : tb.nodes.all (chkE tb) = true) : MemoOK tb.T tb.dom := by
  have key : ∀ st, tb.dom st = true → chkE tb (st, tb.T st) = true := by
    intro st hd
    unfold Tb.dom at hd
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hd
    have hm := Tb.find_mem hL
    have := List.all_eq_true.mp h _ hm
    unfold Tb.T; rw [hL]; exact this
  constructor
  · intro st hd
    have := key st hd
    unfold chkE at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  · intro st hd s hs
    have := key st hd
    unfold chkE at this
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    simpa using this.2 s hs

/-- Splitting the check into consecutive ranges. -/
theorem all_of_ranges {α : Type} (p : α → Bool) (l : List α) (n : Nat) :
    ∀ (k i : Nat), (∀ j < k, ((l.drop (i + j * n)).take n).all p = true) →
      l.length ≤ i + k * n → (l.drop i).all p = true
  | 0, i, _, hl => by simp [List.drop_eq_nil_of_le (by omega : l.length ≤ i)]
  | k + 1, i, h, hl => by
    have h0 := h 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    have hr := all_of_ranges p l n k (i + n) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show i + (j + 1) * n = i + n + j * n by rw [Nat.add_mul]; omega] at this) (by
        rw [Nat.add_mul] at hl; omega)
    rw [← List.take_append_drop n (l.drop i), List.all_append, h0, List.drop_drop]
    simpa [Nat.add_comm] using hr

end Search
end Catalogue
end N2
