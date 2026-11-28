import N2Classification.Higgsless.Classify.Res
import N2Classification.Higgsless.Affine.Labels

/-!
# The reverse vertex inequality at large labels (`cl_`)

At a pattern vertex `a` of clean label `Y_a ≥ 22` (a `USp(2n)`, `n ≥ 11`, or an `SO(N)`,
`N ≥ 24`), the local matter is `0` or one `½□` (`cl_res_large`), so the node equation
`residual + load = budget` is almost the balance:
```
2 Y_a ≤ ∑_{b ∼ a} (Y_b + [Y_b ≤ 21]) + (2 deg a − 3)          (`cl_vertex_up`)
```
(`USp`: costs `dim ≤ Y_b + 2 + [Y_b ≤ 21]`; `SO`: costs `2 Y_b`).  With `aff_vertex_lab`
(`∑ (Y_b + 1) ≤ 2 Y_a + 4`) this bounds every label of a finite-shape member.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **Upper role table.** -/
theorem cl_role_up {K : Kind} {r : Rep} {σ : Role} (h : roleOf K r = some σ)
    (hs : (ade_SD σ).isSome) (hadm : ∀ g, K = .fac g → g.Adm) :
    (roleSO σ = true → roleDim σ ≤ aff_lab K + 3 ∧ (22 ≤ aff_lab K → roleDim σ ≤ aff_lab K + 2)) ∧
    (roleSO σ = false → roleDim σ ≤ aff_lab K) := by
  rcases ade_roleOf_inv h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · decide
  · decide
  · by_cases h2 : n = 1
    · subst h2; decide
    · have : ade_SD (.suF (n + 1)) = none := by
        unfold ade_SD; split
        · rename_i h; simp at h; omega
        · rfl
      rw [this] at hs; simp at hs
  · decide
  · simp [roleSO, roleDim, ade_SD, cov_roleSD, aff_lab]
  · decide
  · have := hadm _ rfl; simp [Factor.Adm] at this
    simp [roleSO, roleDim, ade_SD, cov_roleSD, aff_lab]; omega
  · have := hadm _ rfl; simp [Factor.Adm] at this
    simp [roleSO, roleDim, ade_SD, cov_roleSD, aff_lab]; omega
  · decide

/-- The kinds of label `≥ 22`. -/
theorem cl_large_kind {K : Kind} (hK : AffValid K) (h : 22 ≤ aff_lab K) :
    (∃ n, 11 ≤ n ∧ K = .fac (.C n)) ∨ (∃ n, 11 ≤ n ∧ (K = .fac (.B n) ∨ K = .fac (.D n))) := by
  rcases hK with rfl | rfl | rfl | rfl | ⟨n, hn, rfl | rfl⟩ | ⟨n, hn, rfl⟩
  all_goals simp [aff_lab] at h
  · exact Or.inr ⟨n, by omega, Or.inl rfl⟩
  · exact Or.inl ⟨n, by omega, rfl⟩
  · exact Or.inr ⟨n, by omega, Or.inr rfl⟩

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)
  {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
  (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
include D hfs hff

/-- The cost of a pattern edge at a large end. -/
theorem cl_edge_up {e a b : Nat} (he : e < P.edges.length) (h : C.Ends e a b)
    (hY : 22 ≤ aff_lab (C.K a)) :
    (aff_sp (C.K a) = true → ell (C.K a) (C.Rp e a) = 1 ∧
      C.Cn e a ≤ aff_lab (C.K b) + 2 + (if aff_lab (C.K b) ≤ 21 then 1 else 0)) ∧
    (aff_sp (C.K a) = false → C.Cn e a = 2 * aff_lab (C.K b)) := by
  have hl := Ends.lt C he h
  have adm : ∀ x, x < P.m → ∀ g, C.K x = .fac g → g.Adm :=
    fun x hx g hg => ade_kind_adm D hfs (C.vx_lt hx) hg
  obtain ⟨hval, hrep, -, -⟩ := C.aff_edge_lab D hfs hff he h
  obtain ⟨F1, F2, F3⟩ := C.view D hfs hff he h
  have ha4 : C.K a ≠ .so4 := fun h4 => by rw [h4] at hY; simp [aff_lab] at hY
  have hb4 : C.K b ≠ .so4 := by
    intro h4
    obtain ⟨hk, -, -⟩ := F2 ha4 h4
    rw [hk] at hY; simp [aff_lab] at hY
  obtain ⟨ρ, σ, r1, r2, s1, s2, so, ct, -⟩ := F3 ha4 hb4
  have up := cl_role_up r2 s2 (adm b hl.2)
  rcases cl_large_kind hval hY with ⟨n, hn, hk⟩ | ⟨n, hn, hk⟩
  · -- `USp(2n)`
    have hr : C.Rp e a = .F := by
      rw [hk] at hrep
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simpa [aff_reps] using hrep
    have hρ : ρ = .uspF n := by
      rw [hk, hr] at r1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp [roleOf] at r1; exact r1.symm
    have hso : roleSO σ = true := by rw [so, hρ]; rfl
    have he1 : ell (C.K a) (C.Rp e a) = 1 := by rw [hk, hr]; rfl
    refine ⟨fun _ => ⟨he1, ?_⟩, fun hsp => by rw [hk] at hsp; simp [aff_sp] at hsp⟩
    rw [ct, he1, Nat.one_mul]
    obtain ⟨u1, u2⟩ := up.1 hso
    split
    · omega
    · exact u2 (by omega)
  · -- `SO(N)`
    have hr : C.Rp e a = .V := by
      rcases hk with hk | hk <;> rw [hk] at hrep
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        simpa [aff_reps] using hrep
      · simpa [aff_reps] using hrep
    have hso : roleSO ρ = true := by
      rcases hk with hk | hk <;> rw [hk, hr] at r1
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        simp [roleOf] at r1; rw [← r1]; rfl
      · simp [roleOf] at r1; rw [← r1]; rfl
    have he2 : ell (C.K a) (C.Rp e a) = 2 := by rcases hk with hk | hk <;> rw [hk, hr] <;> rfl
    have hsp : aff_sp (C.K a) = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
    refine ⟨fun h => by simp [hsp] at h, fun _ => ?_⟩
    rw [ct, he2]
    have hσ : roleSO σ = false := by rw [so, hso]; rfl
    have u := up.2 hσ
    -- lower bound: `Y_b ≤ dim σ` from the role table
    have tb := (aff_role_tab r2 s2 (adm b hl.2)).1
    rw [hσ] at tb; simp at tb
    omega

omit D hfs hff in
theorem cl_lsum_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) ≤ lsum (l.map g) := aff_lsum_le f g

omit D hfs hff in
theorem cl_lsum_add2 {α : Type} (f : α → Nat) : ∀ l : List α,
    lsum (l.map fun x => f x + 2) = lsum (l.map f) + 2 * l.length
  | [] => rfl
  | x :: l => by simp only [List.map_cons, lsum, List.length_cons, cl_lsum_add2 f l]; omega

/-- **The reverse vertex inequality.** -/
theorem cl_vertex_up (hb : budgetOK s = true) (hR : Realizes s fs c) (sp : AffSpec)
    (hE : sp.E = P.edges) (hm : sp.m = P.m) (h1 : sp.okB = true) (h2 : sp.ok2 = true)
    (hP : affPatOK P = true) {a : Nat} (ha : a < P.m) (hne : sp.adj.getD a [] ≠ [])
    (hY : 22 ≤ aff_lab (C.K a)) :
    2 * aff_lab (C.K a) ≤
      lsum ((sp.adj.getD a []).map fun e => aff_lab (C.K (aff_oth sp e a)) +
        (if aff_lab (C.K (aff_oth sp e a)) ≤ 21 then 1 else 0)) +
      (2 * (sp.adj.getD a []).length - 3) := by
  obtain ⟨-, -, -, -, -, hnd, hinc⟩ := sp.ok_of h1
  obtain ⟨-, hlt, -, -, -⟩ := AffSpec.ok2_of h2
  have hee : ∀ e, sp.eE e = pE P e := fun e => by unfold AffSpec.eE pE; rw [hE]
  have hlen : sp.E.length = P.edges.length := by rw [hE]
  have ha' : a < sp.m := by rw [hm]; exact ha
  have hends' : ∀ k < s.edges.length,
      (s.edges.getD k dE).a < s.nodes.length ∧ (s.edges.getD k dE).b < s.nodes.length := by
    intro k hk; apply D.ends
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  have hEnds : ∀ e ∈ sp.adj.getD a [], e < P.edges.length ∧ C.Ends e a (aff_oth sp e a) := by
    intro e he
    refine ⟨hlen ▸ hlt a ha' e he, ?_⟩
    unfold aff_oth Ends; rw [hee]
    rcases hinc a ha' e he with h | h <;> rw [hee] at h
    · rw [if_pos h]; exact Or.inl ⟨h.symm, rfl⟩
    · by_cases h' : (pE P e).1 = a
      · rw [if_pos h']; exact Or.inl ⟨h'.symm, rfl⟩
      · rw [if_neg h']; exact Or.inr ⟨h.symm, rfl⟩
  -- exact load
  have hload : load s (C.vx a) = lsum ((sp.adj.getD a []).map fun e => C.Cn e a) := by
    rw [C.aff_load_exact sp hE hm h1 h2 hP hends' ha]
    unfold aff_fl
    apply lsum_map_congr
    intro e he
    have hi := hinc a ha' e he
    rw [hee] at hi
    exact C.aff_fc_eq sp hE (hEnds e he).1 hi
  have hbud := ade_budget_eq hb (C.vx_lt ha)
  obtain ⟨e0, he0⟩ : ∃ e, e ∈ sp.adj.getD a [] := by
    cases h : sp.adj.getD a [] with
    | nil => exact absurd h hne
    | cons x _ => exact ⟨x, by simp⟩
  have hdeg : 1 ≤ (sp.adj.getD a []).length := by
    cases h : sp.adj.getD a [] with
    | nil => exact absurd h hne
    | cons x l => simp
  have hval := (C.aff_edge_lab D hfs hff (hEnds e0 he0).1 (hEnds e0 he0).2).1
  have F := fun e (he : e ∈ sp.adj.getD a []) => C.cl_edge_up D hfs hff (hEnds e he).1 (hEnds e he).2 hY
  have hKa : kindAt s (C.vx a) = C.K a := rfl
  have hres := cl_res_large hfs hR hff hb (C.vx_lt ha)
  rw [hKa] at hres hbud
  rcases cl_large_kind hval hY with ⟨n, hn, hk⟩ | ⟨n, hn, hk⟩
  · have hr := hres.1 n hn hk
    have hsp : aff_sp (C.K a) = true := by rw [hk]; rfl
    have hle := cl_lsum_le (fun e => C.Cn e a) (fun e => (aff_lab (C.K (aff_oth sp e a)) +
      (if aff_lab (C.K (aff_oth sp e a)) ≤ 21 then 1 else 0)) + 2) _ (fun e he => by
      have := ((F e he).1 hsp).2; (try dsimp only); omega)
    rw [cl_lsum_add2] at hle
    have hlab : aff_lab (C.K a) = 2 * n := by rw [hk]; rfl
    have hB : budget (C.K a) = 4 * n + 4 := by rw [hk]; rfl
    omega
  · have hr := hres.2 n hn hk
    have hsp : aff_sp (C.K a) = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
    have heq : lsum ((sp.adj.getD a []).map fun e => C.Cn e a) =
        lsum ((sp.adj.getD a []).map fun e => 2 * aff_lab (C.K (aff_oth sp e a))) :=
      lsum_map_congr (fun e he => (F e he).2 hsp)
    rw [aff_lsum_mul2] at heq
    have hle := cl_lsum_le (fun e => aff_lab (C.K (aff_oth sp e a))) (fun e => aff_lab (C.K (aff_oth sp e a)) +
      (if aff_lab (C.K (aff_oth sp e a)) ≤ 21 then 1 else 0)) (sp.adj.getD a []) (fun e _ => by (try dsimp only); omega)
    have hB : budget (C.K a) = 4 * aff_lab (C.K a) := by
      rcases hk with hk | hk <;> rw [hk] <;> simp only [budget, aff_lab] <;> omega
    omega

end TreeCtx

end N2.HU
