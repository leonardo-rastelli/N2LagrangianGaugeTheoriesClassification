import N2Classification.Catalogue.Search.Mat

/-! A Bool check on a segment from checks on its single entries. -/

namespace N2.Catalogue.Search

theorem take_all_of_ones {α : Type} {p : α → Bool} {l : List α} :
    ∀ (n a : Nat), (∀ i < n, ((l.drop (a + i)).take 1).all p = true) →
      ((l.drop a).take n).all p = true
  | 0, _, _ => by simp
  | n + 1, a, h => by
    have h0 := h 0 (by omega)
    have hr := take_all_of_ones n (a + 1) (fun i hi => by
      have := h (i + 1) (by omega); rwa [show a + (i + 1) = a + 1 + i by omega] at this)
    rw [show n + 1 = 1 + n by omega, List.take_add, List.all_append]
    simp only [Nat.add_zero] at h0
    rw [h0, List.drop_drop]
    simpa [Nat.add_comm] using hr

end N2.Catalogue.Search
