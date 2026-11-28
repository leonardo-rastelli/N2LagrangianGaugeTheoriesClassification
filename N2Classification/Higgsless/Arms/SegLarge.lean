import N2Classification.Higgsless.Arms.SegDt

/-!
# Large labels along a segment (`seg_`)

* `ArmSeg.wit_of_two`: two interior vertices `x < y` of a segment with residual `1`, all labels
  on `[x, y]` being `≥ 22`, give a placed `D̃` (Higgs witness);
* `ArmSeg.wit_of_slopes`: a slope drop `≥ 2` along a large stretch gives a Higgs witness;
* `ArmSeg.right_slope`: the right boundary of a large interval;
* `ArmSeg.large_wit`: a segment starting at a vertex of label `≤ 21`, ending at a vertex of degree
  one, with a label `≥ 22`, has a Higgs witness (the path argument `arm_large`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

namespace ArmSeg
variable {s : Skeleton} {P : Pattern} {C : TreeCtx s P} {n : Nat} (T : ArmSeg C n)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hb : budgetOK s = true) (hR : Realizes s fs c)
include D hfs hff hb hR

/-- **A large stretch `[x, y]` with a `½□` at `y` and two leaves at `x`** (a real one `pA`, and
a second one that is real, `pB`, or a `½□`) gives a Higgs witness. -/
theorem wit_of_end (hD : D.ResEq) {x y : Nat} (hxy : x < y)
    (hy : y < n) (hall : ∀ a, x ≤ a → a ≤ y → 22 ≤ aff_lab (C.K (T.av a)))
    (hspx : aff_sp (C.K (T.av x)) = true) (hy1 : C.gres (T.av y) = 1)
    (pA eA pB eB : Nat) (vB : Bool) (hvB : vB = true → pB = T.av x)
    (hA : eA < P.edges.length ∧ C.Ends eA pA (T.av x) ∧ C.K pA ≠ .so4)
    (hB : vB = false → eB < P.edges.length ∧ C.Ends eB pB (T.av x) ∧ C.K pB ≠ .so4 ∧ pA ≠ pB)
    (hBv : vB = true → C.gres (T.av x) = 1)
    (hAout : ∀ i, x ≤ i → i ≤ y + 1 → T.av i ≠ pA)
    (hBout : vB = false → ∀ i, x ≤ i → i ≤ y + 1 → T.av i ≠ pB) : HasHiggsWitness fs c := by
  have hstd : ∀ a, x ≤ a → a ≤ y → ∀ e b, e < P.edges.length → C.Ends e (T.av a) b →
      C.grl e (T.av a) = roleOf (C.K (T.av a)) (if aff_sp (C.K (T.av a)) then .F else .V) :=
    fun a h1 h2 e b he hE => (C.gen_edge_large D hfs hff he hE (hall a h1 h2)).2.2.2.2.1
  have leafx : ∀ a, x ≤ a → a ≤ y → aff_sp (C.K (T.av a)) = true →
      leafRole (C.K (T.av a)) = C.grl (T.ae a) (T.av a) ∧
      (C.gres (T.av a) = 1 → clLeafOK (C.K (T.av a)) (C.gres (T.av a)) = true) := by
    intro a h1 h2 hsp
    obtain ⟨-, -, -, -, -, bx⟩ := C.gen_edge_large D hfs hff (T.he a (by omega))
      (T.ends a (by omega)) (hall a h1 h2)
    rcases bx with ⟨s1, -, -, l1, o1⟩ | ⟨s1, -, -⟩
    · refine ⟨l1, fun hres => ?_⟩
      rcases o1 (C.gres (T.av a)) (by omega) with h | h
      · exact h
      · omega
    · rw [hsp] at s1; cases s1
  obtain ⟨lx, okx⟩ := leafx x (Nat.le_refl _) (by omega) hspx
  have hspy := (T.res_le D hfs hff hb hR (i := y) hy (hall y (by omega) (Nat.le_refl _))).2 hy1
  obtain ⟨ly, oky⟩ := leafx y (by omega) (Nat.le_refl _) hspy
  refine (T.dt D hfs hff hxy hy pA eA pB eB vB hvB
    ⟨hA.1, hA.2.1, hA.2.2, ?_⟩ (fun h => ⟨(hB h).1, (hB h).2.1, (hB h).2.2.1, ?_, (hB h).2.2.2⟩)
    (fun h => ⟨lx, okx (hBv h)⟩) hAout hBout ?_ ?_ ?_ ly (oky hy1)).witness' D hfs hff hD
    (fun v hv => ?_)
  · rw [hstd x (Nat.le_refl _) (by omega) _ _ hA.1 (C.gen_ends_symm hA.2.1),
      hstd x (Nat.le_refl _) (by omega) _ _ (T.he x (by omega)) (T.ends x (by omega))]
  · rw [hstd x (Nat.le_refl _) (by omega) _ _ (hB h).1 (C.gen_ends_symm (hB h).2.1),
      hstd x (Nat.le_refl _) (by omega) _ _ (T.he x (by omega)) (T.ends x (by omega))]
  · intro i h1 h2
    by_cases hi : i ≤ y
    · intro h4; have := hall i h1 hi; rw [h4] at this; simp [aff_lab] at this
    · rw [show i = y + 1 by omega]
      exact (C.gen_edge_large D hfs hff (T.he y hy) (T.ends y hy)
        (hall y (by omega) (Nat.le_refl _))).1
  · intro i h1 h2
    rw [hstd i (by omega) h2 _ _ (T.he (i - 1) (by omega)) (T.endsL (by omega) (by omega)),
      hstd i (by omega) h2 _ _ (T.he i (by omega)) (T.ends i (by omega))]
  · intro ρ hρ; exact seg_leafRole_usp (by rw [lx, hρ])
  · show C.K (segDtP T.av x y pA pB v) ≠ _
    rw [segDtP_path hv]
    intro h4; have := hall (x + v) (by omega) (by omega); rw [h4] at this; simp [aff_lab] at this

/-- **Two interior large `½□` vertices give a Higgs witness.** -/
theorem wit_of_two (hD : D.ResEq) {x y : Nat} (hx : 0 < x) (hxy : x < y)
    (hy : y < n) (hall : ∀ a, x ≤ a → a ≤ y → 22 ≤ aff_lab (C.K (T.av a)))
    (hx1 : C.gres (T.av x) = 1) (hy1 : C.gres (T.av y) = 1) : HasHiggsWitness fs c := by
  have hspx := (T.res_le D hfs hff hb hR (i := x) (by omega) (hall x (Nat.le_refl _) (by omega))).2 hx1
  have Ex := T.endsL hx (by omega : x ≤ n)
  have hA4 : C.K (T.av (x - 1)) ≠ .so4 :=
    (C.gen_edge_large D hfs hff (T.he (x - 1) (by omega)) Ex (hall x (Nat.le_refl _) (by omega))).1
  exact T.wit_of_end D hfs hff hb hR hD hxy hy hall hspx hy1 (T.av (x - 1)) (T.ae (x - 1))
    (T.av x) 0 true (fun _ => rfl) ⟨T.he (x - 1) (by omega), C.gen_ends_symm Ex, hA4⟩
    (fun h => by cases h) (fun _ => hx1)
    (fun i h1 h2 heq => by have := T.inj i (by omega) (x - 1) (by omega) heq; omega)
    (fun h => by cases h)

/-- **A slope drop `≥ 2` along a large stretch gives a Higgs witness.** -/
theorem wit_of_slopes (hD : D.ResEq) {lo hi : Nat} (hlo : 0 < lo)
    (hhi : hi < n) (hlohi : lo ≤ hi + 1)
    (hall : ∀ a, lo ≤ a → a ≤ hi → 22 ≤ aff_lab (C.K (T.av a)))
    (hd : 2 ≤ T.dd (lo - 1) - T.dd hi) : HasHiggsWitness fs c := by
  obtain ⟨x, y, h1, h2, h3, hx1, hy1⟩ := T.two_of_slopes D hfs hff hb hR hlo hhi hlohi hall hd
  exact T.wit_of_two D hfs hff hb hR hD (by omega) h2 (by omega)
    (fun a ha1 ha2 => hall a (by omega) (by omega)) hx1 hy1

/-- **The right boundary of a large interval**: it reaches the end `n` (slope `≤ −22`) or stops
at `j < n` before a vertex of label `≤ 21` (slope `≤ −1`). -/
theorem right_slope (hn : 0 < n)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n)))
    {a0 : Nat} (ha0 : a0 ≤ n) (hl0 : 22 ≤ aff_lab (C.K (T.av a0))) :
    ∃ j hi, a0 ≤ j ∧ j ≤ n ∧ (∀ b, a0 ≤ b → b ≤ j → 22 ≤ aff_lab (C.K (T.av b))) ∧
      ((j = n ∧ hi = n - 1 ∧ T.dd hi ≤ -22) ∨
       (j < n ∧ hi = j ∧ aff_lab (C.K (T.av (j + 1))) ≤ 21 ∧ T.dd hi ≤ -1)) := by
  obtain ⟨j, hj1, hj2, hall, hend⟩ :=
    arm_extR (fun b => 22 ≤ aff_lab (C.K (T.av b))) (n + 1) (n - a0) a0 (by omega) hl0
  by_cases hjn : j = n
  · refine ⟨j, n - 1, hj1, by omega, hall, Or.inl ⟨hjn, rfl, ?_⟩⟩
    have hjl := hall j hj1 (Nat.le_refl _)
    rw [hjn] at hjl
    exact T.endN D hfs hff hb hR hn hjl hN
  · have hsm : aff_lab (C.K (T.av (j + 1))) ≤ 21 := by
      rcases hend with h | h
      · omega
      · exact Nat.le_of_lt_succ (Nat.lt_of_not_le h)
    refine ⟨j, j, hj1, by omega, hall, Or.inr ⟨by omega, rfl, hsm, ?_⟩⟩
    exact T.bdyR D hfs hff (by omega) (hall j hj1 (Nat.le_refl _)) hsm

/-- **A large label on a segment after a small vertex, the segment ending at a vertex of degree
one**, gives a Higgs witness. -/
theorem large_wit (hD : D.ResEq) (hn : 0 < n)
    (hN : C.gres (T.av n) + C.Cn (T.ae (n - 1)) (T.av n) = budget (C.K (T.av n)))
    {p a0 : Nat} (hp : p ≤ a0) (h0 : aff_lab (C.K (T.av p)) ≤ 21) (ha0 : a0 ≤ n)
    (hl0 : 22 ≤ aff_lab (C.K (T.av a0))) : HasHiggsWitness fs c := by
  obtain ⟨i1, hi1a, hli, hleft⟩ := arm_extL (fun b => 22 ≤ aff_lab (C.K (T.av b))) a0 hl0
  have hpi : p < i1 := by
    apply Nat.lt_of_not_le
    intro h; have := hli p h hp; omega
  have hi1 : 0 < i1 := by omega
  have hsm : aff_lab (C.K (T.av (i1 - 1))) ≤ 21 := by
    rcases hleft with h | h
    · omega
    · exact Nat.le_of_lt_succ (Nat.lt_of_not_le h)
  have dL := T.bdyL D hfs hff hi1 (by omega) (hli i1 (Nat.le_refl _) hi1a) hsm
  obtain ⟨j, hi, hj1, hj2, hall, hcase⟩ := T.right_slope D hfs hff hb hR hn hN ha0 hl0
  have hlarge : ∀ b, i1 ≤ b → b ≤ j → 22 ≤ aff_lab (C.K (T.av b)) := fun b h1 h2 =>
    if hb' : b ≤ a0 then hli b h1 hb' else hall b (by omega) h2
  rcases hcase with ⟨e1, e2, d⟩ | ⟨e1, e2, -, d⟩
  · exact T.wit_of_slopes D hfs hff hb hR hD (lo := i1) (hi := hi) hi1 (by omega) (by omega)
      (fun a h1 h2 => hlarge a h1 (by omega)) (by omega)
  · exact T.wit_of_slopes D hfs hff hb hR hD (lo := i1) (hi := hi) hi1 (by omega) (by omega)
      (fun a h1 h2 => hlarge a h1 (by omega)) (by omega)

end ArmSeg

end N2.HU
