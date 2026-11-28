import N2Classification.Catalogue.Search.Bound.Main
import N2Classification.Catalogue.Search.Mat

/-!
# Root labels `15 … 42`: the summary oracle

Below a generic vertex of label `≥ 11` the summaries are known (`bnd_main`), so instead of a memo
table for labels `≤ 42` we use the oracle `bnd_T`:
* on the domain of `tab14`: `tab14.T`;
* at a child state of a generic parent (`bnd_genE`), child label `≤ 10`: one search step over
  `tab14` at the canonical entry state;
* child label `≥ 11`: all summaries allowed by the invariant (`bnd_pred`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

/-- All summaries allowed by the invariant at a child of label `y` of a generic parent. -/
def bnd_pred (kp : Kind) (yp y : Nat) : List Sm :=
  ((List.range (yp + 3)).filterMap fun (n : Nat) =>
    if bnd_inv kp yp ⟨y, true, (n : Int) + 1, n⟩ then some ⟨y, true, (n : Int) + 1, n⟩ else none) ++
  (if bnd_inv kp yp ⟨y, true, 4, 4⟩ then [⟨y, true, 4, 4⟩] else [])

/-- A child state of a generic parent of label `≥ 11`: the parent edge data. -/
def bnd_genE (st : St) : Option (Kind × Rep × Rep) :=
  match st.up with
  | [(rb, kp, ra)] =>
    if !st.root && KAdm kp && decide (11 ≤ minLabel kp) && st.yp == minLabel kp &&
        ((edgeOK kp st.k ra rb true && st.pc == cost st.k rb kp ra true) ||
         (edgeOK kp st.k ra rb false && st.pc == cost st.k rb kp ra false)) then
      some (kp, ra, rb)
    else none
  | _ => none

/-- **The oracle.** -/
def bnd_T (st : St) : List Sm :=
  if tab14.dom st then tab14.T st else
  match bnd_genE st with
  | some (kp, ra, rb) =>
    if minLabel st.k ≤ 10 then stepS tab14.T (bnd_cst st.k st.pc rb (uspGe2 kp ra))
    else bnd_pred kp st.yp (minLabel st.k)
  | none => []

/-- Its domain. -/
def bnd_dom (st : St) : Bool := tab14.dom st || (bnd_genE st).isSome

end Search
end Catalogue
end N2
