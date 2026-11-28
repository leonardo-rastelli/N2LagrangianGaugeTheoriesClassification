import N2Classification.Catalogue.Search.Shape
import N2Classification.Catalogue.Search.AdeT
import N2Classification.Catalogue.Search.Branch
import N2Classification.Catalogue.Complete

/-!
# P6 reduced to the bridge and a finite statement about `enum`

**`p6_reduce`**: `BridgeStmt → (∀ M ≤ 100, P6FinAt M) → P6Stmt`.

* `BridgeStmt` (the content → search-model bridge, CENSUS §7.2): a `Generic` content without
  plateau and not in `InADE` is in `InCycle`, or realises the skeleton `toSkel t` of a rooted
  tree `t` with `Br f (rootSt k M) t` for some root kind `k` and root label `M ≤ 100`.
* `P6FinAt M` (the finite statement, for the large/small-label work): every rooted tree
  `t` with `Br f (rootSt k M) t` passes the ADE test `adeT g t` (`Search/Summ.lean`) for some
  fuel `g`, or is, up to the order of children (`SimF`), a tree `t'` with `goodB t' = true`,
  i.e. its skeleton
  - is ADE (`adeB`: `budgetOK` and a kernel-checked isomorphism of `effAdj` to a tree ADE
    pattern), or
  - is isomorphic (`isoB`, kernel-checked node bijection) to a member of `sporadic`, or
  - is isomorphic to `trunk ea eb 0` with `ea ∈ so8Ends.take 5`, `eb ∈ usp6Ends`.
  The `adeT` case gives `InADE` by `adeT_inADE` (`Search/AdeT.lean`).
* `P6CheckAt M : Bool`: the kernel form of `P6FinAt M`:
  `(rootKinds M).all fun k => (enum (2M+3) (rootSt k M)).all fun t => adeT (2M+3) t || goodB t`;
  **`finAt_of_check`**: `P6CheckAt M = true → P6FinAt M` (by `br_fuel`, `enum_complete`,
  `smT_simF`). `#eval`: true for `M = 0 … 8`; kernel `P6CheckAt 4` ≈ 25 s.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- The root state of root kind `k` and root label `M`. -/
def rootSt (k : Kind) (M : Nat) : St := ⟨k, 0, [], M, true, false⟩

/-- The root kinds with label `M`. -/
def rootKinds (M : Nat) : List Kind := (kindsUpTo M).filter fun k => (labsOf k).contains M

/-- The skeleton is a degenerate trunk `trunk ea eb 0` with an exotic `SO(8)` end. -/
def trunk0B (s : Skeleton) : Bool :=
  (so8Ends.take 5).any fun ea => usp6Ends.any fun eb => isoB s (trunk ea eb 0)

/-- The skeleton is one of the sporadic ones. -/
def sporB (s : Skeleton) : Bool := sporadic.any fun s' => isoB s s'

/-- **A good tree**: ADE, sporadic, or a degenerate trunk. -/
def goodS (s : Skeleton) : Bool := adeB s || sporB s || trunk0B s

/-- A good tree. -/
def goodB (t : RT) : Bool := goodS (toSkel t)

/-- **The finite statement at root label `M`** (to be supplied by the large/small-label work). -/
def P6FinAt (M : Nat) : Prop :=
  ∀ (k : Kind) (f : Nat) (t : RT), Br f (rootSt k M) t →
    (∃ g, adeT g t = true) ∨ ∃ (g : Nat) (t' : RT), SimF g t t' ∧ goodB t' = true

/-- **The kernel check at root label `M`.** -/
def P6CheckAt (M : Nat) : Bool :=
  (rootKinds M).all fun k =>
    (enum (2 * M + 3) (rootSt k M)).all fun t => adeT (2 * M + 3) t || goodB t

theorem root_kind {f : Nat} {k : Kind} {M : Nat} {t : RT} (h : Br f (rootSt k M) t) :
    k ∈ rootKinds M := by
  match f, t, h with
  | f + 1, .node k' y res ch, h =>
    obtain ⟨hk, hadm, hy, hlab, -⟩ := h
    simp only [rootSt] at hk hlab
    subst hk
    simp only [labOK, if_true, beq_iff_eq] at hlab
    subst hlab
    have hm := labelOf_mem hadm ((rootSt k' y).up ++ ch.map (use k'))
    rw [← hy] at hm
    unfold rootKinds
    rw [List.mem_filter]
    exact ⟨mem_kindsUpTo hadm hm.2, List.contains_iff_mem.mpr hm.1⟩

theorem rel2_map_eq {α β : Type} {R : α → α → Prop} {F : α → β}
    (hF : ∀ a b, R a b → F a = F b) : ∀ {l m : List α}, Rel2 R l m → l.map F = m.map F
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | a :: l, b :: m, h => by
    simp only [List.map_cons, hF a b h.1, rel2_map_eq hF h.2]

/-- The ADE summary is invariant under reordering children. -/
theorem smT_simF : ∀ {g : Nat} {t t' : RT} (r : Bool), SimF g t t' → smT r g t = smT r g t'
  | 0, _, _, _, h => h.elim
  | g + 1, .node k y res ch, .node k' y' res' ch', r, h => by
    obtain ⟨-, rfl, -, m, hp, hr⟩ := h
    simp only [smT]
    rw [rel2_map_eq (F := fun c : CE => smT false g c.2.2.2)
      (fun a b hab => smT_simF false hab.2.2.2) hr]
    exact smAt_perm r y (hp.map _)

theorem finAt_of_check {M : Nat} (h : P6CheckAt M = true) : P6FinAt M := by
  intro k f t hb
  have hk := root_kind hb
  have hb' : Br (2 * M + 3) (rootSt k M) t :=
    br_fuel f _ t _ hb (by simp [fuelB, rootSt])
  obtain ⟨t', ht', hs⟩ := enum_complete _ _ t hb'
  unfold P6CheckAt at h
  rw [List.all_eq_true] at h
  have := List.all_eq_true.mp (h k hk) t' ht'
  rw [Bool.or_eq_true] at this
  rcases this with h1 | h1
  · left; refine ⟨2 * M + 3, ?_⟩
    unfold adeT at h1 ⊢; rw [smT_simF true hs]; exact h1
  · exact .inr ⟨_, t', hs, h1⟩

/-- **The bridge** (content → search model; CENSUS §7.2 "what remains", item (bridge)). -/
def BridgeStmt : Prop :=
  ∀ fs c, Generic fs c → ¬ InADE fs c → ¬ HasPlateau fs c →
    InCycle fs c ∨
      ∃ (k : Kind) (M f : Nat) (t : RT), M ≤ 100 ∧ Br f (rootSt k M) t ∧
        Realizes (toSkel t) fs c

/-- **P6 from the bridge and the finite statement.** -/
theorem p6_reduce (hB : BridgeStmt) (hF : ∀ M, M ≤ 100 → P6FinAt M) : P6Stmt := by
  intro fs c G hA hP
  rcases hB fs c G hA hP with h | ⟨k, M, f, t, hM, hb, hR⟩
  · exact .inl h
  rcases hF M hM k f t hb with ⟨g, ha⟩ | ⟨g, t', hs, hgood⟩
  · exact absurd (adeT_inADE hb rfl ha hR) hA
  have hR' := realizes_of_simF hs hR
  unfold goodB goodS at hgood
  simp only [Bool.or_eq_true] at hgood
  rcases hgood with (h | h) | h
  · exact absurd (adeB_inADE h hR') hA
  · unfold sporB at h
    obtain ⟨s, hs, hi⟩ := List.any_eq_true.mp h
    exact .inr (.inr ⟨s, hs, isoB_realizes hi hR'⟩)
  · unfold trunk0B at h
    obtain ⟨ea, hea, h⟩ := List.any_eq_true.mp h
    obtain ⟨eb, heb, hi⟩ := List.any_eq_true.mp h
    exact .inr (.inl ⟨ea, hea, 0, .inr ⟨eb, heb, rfl, isoB_realizes hi hR'⟩⟩)

/-- The same with the kernel checks. -/
theorem p6_reduce_check (hB : BridgeStmt) (hC : ∀ M, M ≤ 100 → P6CheckAt M = true) : P6Stmt :=
  p6_reduce hB fun M hM => finAt_of_check (hC M hM)

end Search
end Catalogue
end N2
