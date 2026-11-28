import N2Classification.Semisimple.FinalClean

/-!
# Formerly open: the full 2-gon component of a large factor (now proved)

This file used to state `bt_full_component_open` with `sorry`. It is now proved with `C = 100`
(`Semisimple/FinalClean.lean: full_component`; item 5'' of `bt_classification`,
`Targets/Final.lean: bt_full_component`): for a factor of rank `> 100`, its component in the
full 2-gon graph is a finite or affine ADE diagram, whether the large component `L` is affine,
of type `E`, or of type `A_k`/`D_k` with small factors attached (e.g. `SU(2)² – SO(8) – ⋯`
closing `D` to `D̃`, or `SO(3) – SU(2) – USp(4) – SO(8) – ⋯` extending `A`).

3-gons are not edges here: the factors of a 3-gon have rank `≤ 2`, so they never reach rank
`> 100`; e.g. in `SU(2)² –½(2,2,4)– USp(4) – SO(8) – USp(8) – SO(12) – ⋯` the 2-gon component of
the large nodes is the `A`-type chain from `USp(4)` on, and the two `SU(2)` are separate
(single-node) components of the 2-gon graph.
-/

namespace N2
namespace Semisimple

/-- **Proved** (formerly the open target). For a factor of rank `> C`, its component in the full
2-gon graph is a finite or affine ADE diagram. -/
theorem bt_full_component_open : ∃ C, ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    ∀ a₀ < fs.length, C < (fs.getD a₀ .G2).data.rank →
      ∃ (P : Quiver.Pattern) (vs : List Nat), (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧
        vs.length = P.m ∧ vs.Nodup ∧ (∀ v, v ∈ vs ↔ Quiver.Reach (edgeW fs c) a₀ v) ∧
        ∀ i j, i < P.m → j < P.m → edgeW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j :=
  ⟨100, fun fs c hfs hv hc a₀ ha₀ hr => full_component fs c hfs hv hc a₀ ha₀ hr⟩

end Semisimple
end N2
