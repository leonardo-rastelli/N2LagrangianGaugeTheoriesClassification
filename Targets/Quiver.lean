import N2Classification.Quiver.DecBound
import N2Classification.Quiver.SOUSp
import N2Classification.Quiver.SOUSpNonDynkin

/-!
# Q5 targets

See `BLUEPRINT.md` §3, Q5. Proved so far: `Quiver/Shifted.lean` (shifted rigidity),
`Quiver/HalfLoop.lean`, `Quiver/Decorated.lean` (`classification_sym`: `S²` only),
`Quiver/SOUSp.lean` (`classification_sousp`, `Q.cycle_rigid`, `Q.e6t_rigid`,
`Q.dtilde_odd_rigid`, `Q.e7t_centre`, `Q.e8t_centre`, `Q.outer_bound_uniform`).
-/

namespace N2.Quiver

open Decorated SOUSp

/-- **Decorated SU quivers (BT §4.4 "SU trunks")** — proved:
`Quiver/DecBound.lean: decorated_dichotomy` (explicit bound `192`; `DecDynkin` now also lists
the symmetric leaves of `D₄ = T(1,1,1)`). -/
theorem decorated_bounded : ∃ C, ∀ (n : Nat) (A : Nat → Nat → Nat) (N a s : Nat → Nat),
    0 < n → (∀ i j, A i j = A j i) → Supported n A → Connected n A →
    (∀ i < n, A i i % 2 = 0) → (∀ i < n, 2 ≤ N i) → (∀ i < n, 0 < a i → 4 ≤ N i) →
    DecBal n A N a s → (∃ i < n, 0 < a i + s i) →
    DecDynkin n A (fun i => a i + s i) ∨ ∀ i < n, N i ≤ C :=
  ⟨192, decorated_dichotomy⟩

/-- **SO–USp, BT: "only Dynkin-type graphs allow unbounded labels"** — proved
(`Quiver/SOUSpNonDynkin.lean: Q.nondynkin_bound`, reduced labels `≤ 42`, sharp at
`E₁₀ = T(1,2,6)`; hence `d ≤ 44`). A connected
SO–USp quiver that contains a non-cycle affine diagram but is not isomorphic to it has
uniformly bounded labels. (Numerically, exhaustively on trees with `≤ 15` nodes, the reduced
labels are `≤ 42`, the maximum being attained at `E₁₀ = T(1,2,6)`; see `BLUEPRINT.md` Q5;
note that the number of nodes is *not* bounded: e.g. `USp(2)³ — SO(8) — USp(6) — SO(8) — ⋯`,
BT's `SO(8)–USp(6)` trunk.) -/
theorem sousp_nondynkin_bounded : ∃ C, ∀ (n : Nat) (A : Nat → Nat → Nat) (t : Nat → Bool)
    (d : Nat → Nat), (∀ i j, A i j = A j i) → Supported n A → Connected n A →
    SOUSp.Q n A t d →
    ∀ P vs, ((∃ L, P = dtilde L) ∨ P = e6t ∨ P = e7t ∨ P = e8t) → Embeds n A P vs →
      ¬ IsoTo n A P vs → ∀ i < n, d i ≤ C :=
  ⟨44, fun _ _ _ _ hsymm hsupp hconn h _ _ hP hemb hni =>
    SOUSpBound.Q.nondynkin_bound_d h hsymm hsupp hconn hP hemb hni⟩

end N2.Quiver
