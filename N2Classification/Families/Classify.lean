import N2Classification.Matter

/-!
# A rank-free classification principle

The soundness argument of `Certificate.classify` with the finite checks replaced by
hypotheses, so that it applies to families of algebras:

* every non-trivial weight outside `irreps` has `ind > target` (forbidden);
* every weight in `irreps` fits, and its canonical representative lies in `adm` with the
  same index and the same Frobenius–Schur type;
* the knapsack `∑ mᵤ wt(u) = target` has exactly the solutions `sols`.
-/

namespace N2

section
variable {g : SimpleData}

theorem lsum_le_of_mem' : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ lsum l
  | _ :: _, _, .head _ => Nat.le_add_right _ _
  | y :: _, _, .tail _ h => Nat.le_trans (lsum_le_of_mem' h) (Nat.le_add_left _ y)

theorem wt_le_contrib' (h : Hyper) (hv : g.HyperValid h) : g.wt h.w ≤ g.contrib h := by
  obtain ⟨_, _, hh⟩ := hv
  unfold SimpleData.contrib SimpleData.wt
  cases hp : g.pseudoreal h.w <;> cases hhalf : h.half <;> simp_all <;> omega

theorem ind_le_wt (w : List Nat) : g.ind w ≤ g.wt w := by
  unfold SimpleData.wt; split <;> omega

theorem contrib_eq' (w : List Nat) (half : Bool)
    (hv : half = true → g.pseudoreal w = true)
    (h2 : g.ind (g.canon w) = g.ind w) (h3 : g.pseudoreal (g.canon w) = g.pseudoreal w) :
    g.contrib ⟨w, half⟩ = g.units ⟨w, half⟩ * g.wt (g.canon w) := by
  unfold SimpleData.contrib SimpleData.units SimpleData.wt
  rw [h2, h3]
  cases half <;> cases hp : g.pseudoreal w <;> simp_all

/-- `∑_{u ∈ adm} f u · wt u`. -/
def Swt (g : SimpleData) (adm : List (List Nat)) (f : List Nat → Nat) : Nat :=
  lsum (adm.map fun u => f u * g.wt u)

theorem Swt_add (adm : List (List Nat)) (f f' : List Nat → Nat) :
    Swt g adm (fun u => f u + f' u) = Swt g adm f + Swt g adm f' := by
  induction adm with
  | nil => rfl
  | cons u us ih =>
      simp only [Swt, List.map, lsum] at ih ⊢
      rw [ih, Nat.add_mul]; omega

theorem Swt_zero_of_not_mem (v : List Nat) (k : Nat) :
    ∀ l : List (List Nat), v ∉ l → Swt g l (fun u => if v = u then k else 0) = 0
  | [], _ => rfl
  | x :: xs, hl => by
      have hvx : v ≠ x := fun h => hl (h ▸ List.mem_cons_self)
      have := Swt_zero_of_not_mem v k xs (fun h => hl (List.mem_cons_of_mem _ h))
      simp only [Swt, List.map, lsum] at this ⊢
      rw [if_neg hvx, this]; simp

theorem Swt_single (v : List Nat) (k : Nat) :
    ∀ adm : List (List Nat), adm.Nodup → v ∈ adm →
      Swt g adm (fun u => if v = u then k else 0) = k * g.wt v
  | [], _, h => by simp at h
  | u :: us, hnd, hmem => by
      rw [List.nodup_cons] at hnd
      by_cases hvu : v = u
      · subst hvu
        have := Swt_zero_of_not_mem (g := g) v k us hnd.1
        simp only [Swt, List.map, lsum] at this ⊢
        simp [this]
      · have hm : v ∈ us := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h hvu
          · exact h
        have := Swt_single v k us hnd.2 hm
        simp only [Swt] at this
        simp only [Swt, List.map, lsum]
        simp [hvu, this]

theorem Swt_zero (adm : List (List Nat)) : Swt g adm (fun _ => 0) = 0 := by
  induction adm with
  | nil => rfl
  | cons u us ih => simp only [Swt, List.map, lsum, Nat.zero_mul] at ih ⊢; simpa using ih

theorem Swt_eq_dot (f : List Nat → Nat) :
    ∀ adm : List (List Nat), Swt g adm f = dot (adm.map f) (adm.map g.wt)
  | [] => rfl
  | u :: us => by
      have := Swt_eq_dot f us
      simp only [Swt, List.map, lsum, dot] at this ⊢
      rw [this]

/-- Bookkeeping: total contribution = `∑_u mult(u) · wt(u)`. -/
theorem lsum_contrib_of (adm : List (List Nat)) (hnd : adm.Nodup) :
    ∀ c : List Hyper, (∀ h ∈ c, g.HyperValid h) →
      (∀ h ∈ c, g.canon h.w ∈ adm ∧ g.ind (g.canon h.w) = g.ind h.w ∧
        g.pseudoreal (g.canon h.w) = g.pseudoreal h.w) →
      lsum (c.map g.contrib) = Swt g adm (g.mult c)
  | [], _, _ => by
      simp only [List.map, lsum]
      have : (g.mult []) = fun _ => 0 := by funext u; rfl
      rw [this, Swt_zero]
  | h :: c, hv, hb => by
      obtain ⟨_, _, hhalf⟩ := hv h List.mem_cons_self
      obtain ⟨h1, h2, h3⟩ := hb h List.mem_cons_self
      have hm : g.mult (h :: c) =
          fun u => (if g.canon h.w = u then g.units h else 0) + g.mult c u := by
        funext u; rfl
      simp only [List.map, lsum]
      rw [hm, Swt_add, Swt_single _ _ _ hnd h1,
        lsum_contrib_of adm hnd c (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
      have := contrib_eq' (g := g) h.w h.half hhalf h2 h3
      cases h; simp_all

/-- **Rank-free classification principle.** -/
theorem classify_of (irreps adm sols : List (List Nat)) (hnd : adm.Nodup)
    (hforb : ∀ w, w.length = g.rank → w ≠ g.zeroW → w ∉ irreps → g.target < g.ind w)
    (hirr : ∀ w ∈ irreps, g.canon w ∈ adm ∧
      g.ind (g.canon w) = g.ind w ∧ g.pseudoreal (g.canon w) = g.pseudoreal w)
    (hknap : ∀ m : List Nat, m.length = adm.length →
      (dot m (adm.map g.wt) = g.target ↔ m ∈ sols))
    (c : List Hyper) (hv : ∀ h ∈ c, g.HyperValid h) :
    g.Conformal c ↔ (∀ h ∈ c, h.w ∈ irreps) ∧ adm.map (g.mult c) ∈ sols := by
  constructor
  · intro hconf
    have hb : ∀ h ∈ c, g.wt h.w ≤ g.target := by
      intro h hh
      have := lsum_le_of_mem' (List.mem_map_of_mem (f := g.contrib) hh)
      unfold SimpleData.Conformal at hconf
      exact Nat.le_trans (wt_le_contrib' h (hv h hh)) (hconf ▸ this)
    have hadm : ∀ h ∈ c, h.w ∈ irreps := by
      intro h hh
      by_cases hm : h.w ∈ irreps
      · exact hm
      · have := hforb h.w (hv h hh).1 (hv h hh).2.1 hm
        have := ind_le_wt (g := g) h.w
        have := hb h hh
        omega
    refine ⟨hadm, ?_⟩
    have hS := lsum_contrib_of adm hnd c hv (fun h hh => hirr h.w (hadm h hh))
    unfold SimpleData.Conformal at hconf
    rw [hconf, Swt_eq_dot] at hS
    exact (hknap _ (by simp)).mp hS.symm
  · rintro ⟨hadm, hm⟩
    have hS := lsum_contrib_of adm hnd c hv (fun h hh => hirr h.w (hadm h hh))
    unfold SimpleData.Conformal
    rw [hS, Swt_eq_dot]
    exact (hknap _ (by simp)).mpr hm

end

end N2
