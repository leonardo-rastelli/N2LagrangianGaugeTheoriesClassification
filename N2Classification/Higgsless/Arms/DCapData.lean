import N2Classification.Higgsless.Arms.DCapSk

/-!
# The tails below the cap (`armD_`)

The accepting walks of the path automaton from the two states below the regular cap of (v)
(`capSt0`: one walk; `capSt1`: six walks) are the tails of `fa_skW`; `fa_skV1`, `fa_skV2`,
`fa_skV4` (both), the regular `skDn` and the dual frame `skDnDual` (kernel checks `capAll0`,
`capAll1`).  The tail `… USp(8)+½□ – G₂` of `fa_skV3` is a detected `D̃`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- `j` even: `SO(22) – USp(18) – ⋯ – SO(10) – USp(6)+½□+½Λ³` (`fa_skW`). -/
def capTlW : List Node × List Edge :=
  ([faSo 22 0, faSp 18 0, faSo 18 0, faSp 14 0, faSo 14 0, faSp 10 0, faSo 10 0, faSp 6 6],
   [⟨3, 4, .V, .F, true⟩, ⟨5, 4, .V, .F, true⟩, ⟨5, 6, .V, .F, true⟩, ⟨7, 6, .V, .F, true⟩,
    ⟨7, 8, .V, .F, true⟩, ⟨9, 8, .V, .F, true⟩, ⟨9, 10, .V, .F, true⟩])

/-- The chain `USp(20) – SO(20) – USp(16) – SO(16) – USp(12)` (`j` odd). -/
def capCh5N : List Node := [faSp 20 0, faSo 20 0, faSp 16 0, faSo 16 0, faSp 12 0]
def capCh5E : List Edge :=
  [⟨4, 3, .V, .F, true⟩, ⟨4, 5, .V, .F, true⟩, ⟨6, 5, .V, .F, true⟩, ⟨6, 7, .V, .F, true⟩]

/-- `… USp(12) – SO(12)+½S+½C` (`fa_skV1`). -/
def capTlV1 : List Node × List Edge :=
  (capCh5N ++ [faSo 12 16], capCh5E ++ [⟨8, 7, .V, .F, true⟩])
/-- `… USp(12) – SO(12)+½S – USp(4)` (`fa_skV2`). -/
def capTlV2 : List Node × List Edge :=
  (capCh5N ++ [faSo 12 8, faSp 4 0], capCh5E ++ [⟨8, 7, .V, .F, true⟩, ⟨8, 9, .V, .F, true⟩])
/-- `… SO(12) – USp(8) – SO(7)_S – SU(2)` (`fa_skV4 k b`). -/
def capTlV4 (b : Bool) : List Node × List Edge :=
  (capCh5N ++ [faSo 12 0, faSp 8 0, faSo7, faSu2 (if b then 0 else 1)],
   capCh5E ++ [⟨8, 7, .V, .F, true⟩, ⟨8, 9, .V, .F, true⟩, ⟨10, 9, .S, .F, true⟩,
     ⟨10, 11, if b then .S else .V, .F, true⟩])
/-- `… SO(12) – USp(8) – SO(8) – USp(4) – SO(4)` (regular, `skDn`). -/
def capTlDn : List Node × List Edge :=
  (capCh5N ++ [faSo 12 0, faSp 8 0, faSo 8 0, faSp 4 0, faSo 4 0],
   capCh5E ++ [⟨8, 7, .V, .F, true⟩, ⟨8, 9, .V, .F, true⟩, ⟨10, 9, .V, .F, true⟩,
     ⟨10, 11, .V, .F, true⟩, ⟨11, 12, .F, .V, true⟩])
/-- `… SO(8) – USp(4)_{Λ²} – SU(2) – SU(2)_{adj}` (dual frame, `skDnDual`). -/
def capTlDual : List Node × List Edge :=
  (capCh5N ++ [faSo 12 0, faSp 8 0, faSo 8 0, faSp 4 0, faSu2 0, faSu2 0],
   capCh5E ++ [⟨8, 7, .V, .F, true⟩, ⟨8, 9, .V, .F, true⟩, ⟨10, 9, .V, .F, true⟩,
     ⟨10, 11, .V, .F, true⟩, ⟨11, 12, .L2, .F, true⟩, ⟨12, 13, .F, .adj, true⟩])

def capTl1 : List (List Node × List Edge) :=
  [capTlV1, capTlV2, capTlV4 true, capTlV4 false, capTlDn, capTlDual]

theorem capAll0 : (armTWalks 12 [] capSt0).all (fun w => capChk w capTlW.1 capTlW.2) = true := by
  decide +kernel

theorem capAll1 : (armTWalks 12 [] capSt1).all (fun w =>
    capTl1.any fun t => capChk w t.1 t.2) = true := by
  decide +kernel

end N2.HU
