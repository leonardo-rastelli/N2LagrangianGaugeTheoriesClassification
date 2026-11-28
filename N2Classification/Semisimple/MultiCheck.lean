import N2Classification.Semisimple.FixedTriples
import N2Classification.Semisimple.MultiLarge

/-!
# Kernel checks on the fixed-rank tables used at arbitrary rank

* `tabFacts_ok`: for every entry `e` of every fixed-rank table (`fixedTabs`):
  `0 < T`, `T ≤ 4·dim·ind` (the "`ℓ·dim ≥ h^∨`" inequality behind the 3- and 4-gon bounds),
  `T < 53·ind`, `dim = 2 → pseudoreal`, and `T < 14·(1|2)·ind` whenever
  `(1|2)·dim ≤ 4` (and `e` self-dual for a half-hyper).
* `fundChecks_ok`: for every large defining representation `L` with `dim ≤ 52`
  (`SU(14…52)`, `USp(22…52)`, `SO(22…52)`), every fixed-rank entry `e` and every `half`, if the
  basic inequality holds at both ends (in reduced form: `(1|2)·dim e ≤ κ_L`,
  `(1|2)·ind e·d_L ≤ T`) and the reality condition for a half-hyper holds, then the pair is a
  2-gon of [BT] Table 3 (`pr2`).
-/

namespace N2
namespace Semisimple

/-- One ordered pair of roles in [BT] Table 3. -/
def pr2 (ra rb : Role) (half : Bool) : Bool :=
  btHalf ra rb || btHalf rb ra || (!half && (btFull ra rb || btFull rb ra))

theorem btPairOK_eq (fa : Factor) (wa : List Nat) (fb : Factor) (wb : List Nat) (half : Bool) :
    btPairOK fa wa fb wb half = (roles fa wa).any fun ra => (roles fb wb).any fun rb => pr2 ra rb half :=
  rfl

def entryFacts (T : Nat) (e : Entry) : Bool :=
  decide (T ≤ 4 * e.dim * e.ind) && decide (T < 53 * e.ind) && (e.dim != 2 || e.pr) &&
    [false, true].all fun hf =>
      !decide (mulB hf * e.dim ≤ 4) || (hf && !e.sd) || decide (T < 14 * mulB hf * e.ind)

def tabFacts : Bool :=
  fixedTabs.all fun p => decide (0 < p.2.T) && p.2.ents.all (entryFacts p.2.T)

set_option maxRecDepth 100000 in
theorem tabFacts_ok : tabFacts = true := by decide +kernel

def fundCheck (L : LData) : Bool :=
  fixedTabs.all fun p => p.2.ents.all fun eb => [false, true].all fun hf =>
    !(decide (mulB hf * eb.dim ≤ L.κ) && decide (mulB hf * eb.ind * L.d ≤ p.2.T) &&
        (!hf || (L.sd && eb.sd && (L.pr != eb.pr)))) ||
      (roles p.1 eb.w).any fun rb => pr2 L.role rb hf

def fundLs : List LData :=
  (List.range 39).map (fun i => ⟨.su, i + 14⟩) ++ (List.range 16).map (fun i => ⟨.usp, i + 11⟩) ++
    (List.range 31).map (fun i => ⟨.so, i + 22⟩)

set_option maxRecDepth 100000 in
theorem fundChecks_ok : fundLs.all fundCheck = true := by decide +kernel

end Semisimple
end N2
