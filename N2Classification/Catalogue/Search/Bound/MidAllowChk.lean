import N2Classification.Catalogue.Search.Bound.MidAllow

/-! Kernel check of the allowed classes `allowTab` (root labels `15 … 42`, root types `0, 1, 2`). -/

namespace N2.Catalogue.Search

set_option maxRecDepth 100000 in
theorem bnd_allow_ok : (List.range 28).all (fun i => [0, 1, 2].all fun t => allowChk (i + 15) t) = true := by
  decide +kernel

theorem bnd_allow_of {M t : Nat} (h1 : 15 ≤ M) (h2 : M ≤ 42) (ht : t < 3) : allowChk M t = true := by
  have := List.all_eq_true.mp bnd_allow_ok (M - 15) (List.mem_range.mpr (by omega))
  rw [show M - 15 + 15 = M by omega] at this
  exact List.all_eq_true.mp this t (by simp; omega)

end N2.Catalogue.Search
