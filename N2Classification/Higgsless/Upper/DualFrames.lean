import N2Classification.Higgsless.Cover.ADEDualV

/-!
# `IsDualFrameV ⊆ InPaperList` (via `InPaperListDual`)

`IsDualFrameV` (`Cover/ADEDualV.lean`, from branch `hl-ade2`) and `InPaperListDual`
(`Upper/Paper.lean`) use the same skeleta.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

theorem isDualFrameV_dual {fs : List Factor} {c : List SHyper} (h : IsDualFrameV fs c) :
    InPaperListDual fs c := h

theorem isDualFrameV_paper {fs : List Factor} {c : List SHyper} (h : IsDualFrameV fs c) :
    InPaperList fs c :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (isDualFrameV_dual h)))))

end Higgsless
end N2
