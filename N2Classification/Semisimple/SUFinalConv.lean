import N2Classification.Semisimple.SUFinal

/-!
# All-`SU` contents: the converse of the decomposition

`Spor.toHyper` realizes sporadic data as hypers, and **`su_conformal_of_bal`**: any decorated
matter `ms` and sporadic data `σs` satisfying the balance `SUBal` give a conformal content
`ms.map toHyper ++ σs.map toHyper`. Together with `su_decomp` / `su_classification`, the
balance equations `SUBal` characterize conformal all-`SU` contents exactly, so the families of
`su_classification` are complete descriptions (every labelling satisfying the stated local
equations occurs).
-/

namespace N2
namespace Semisimple

/-- The half/full flag. -/
def Spor.hf : Spor → Bool
  | .lam3 _ h | .adjF _ _ h | .adj3 _ _ h | .lamF _ _ h | .tri _ _ _ h => h

/-- The weight at node `x`. -/
def Spor.wt (ns : Nat → Nat) : Spor → Nat → List Nat
  | .lam3 p _, x => if x = p then lam3W (ns x) false else List.replicate (ns x) 0
  | .adjF a b _, x => if x = a then [2] else if x = b then [1] else List.replicate (ns x) 0
  | .adj3 a b _, x => if x = a then [1, 1] else if x = b then [1] else List.replicate (ns x) 0
  | .lamF a b _, x =>
      if x = a then [0, 1, 0] else if x = b then fw (ns x) false else List.replicate (ns x) 0
  | .tri p q r _, x => if x = p ∨ x = q ∨ x = r then [1] else List.replicate (ns x) 0

/-- The hyper of sporadic data. -/
def Spor.toHyper (k : Nat) (ns : Nat → Nat) (σ : Spor) : SHyper :=
  ⟨(List.range k).map (σ.wt ns), σ.hf⟩

section
variable {k : Nat} {ns : Nat → Nat}

theorem Spor.wt_zero (σ : Spor) {x : Nat} (hx : x ∉ σ.nodes) :
    σ.wt ns x = List.replicate (ns x) 0 := by
  cases σ <;> simp_all [Spor.nodes, Spor.wt]

theorem Spor.wAt_toHyper (σ : Spor) {x : Nat} (hx : x < k) :
    wAt (σ.toHyper k ns) x = σ.wt ns x := getD_map_range k _ _ hx

theorem contrib_of_wAt {h : SHyper} {i : Nat} (hi : i < k) :
    contribAt (suG k ns) i h = mulH h * (A (ns i)).ind (wAt h i) * dimExcept (suG k ns) h i := by
  unfold contribAt; rw [fac_suG ns hi]

/-- **The sporadic hypers realize their loads.** -/
theorem Spor.contrib_toHyper (hns : ∀ b < k, 1 ≤ ns b) {σ : Spor} (hσ : σ.WF k ns) {i : Nat}
    (hi : i < k) : contribAt (suG k ns) i (σ.toHyper k ns) = uA (ns i) * σ.load ns i := by
  by_cases hm : i ∉ σ.nodes
  · rw [σ.load_of_not_mem ns hm, Nat.mul_zero]
    exact contrib_zero_of _ hi (by rw [σ.wAt_toHyper hi, σ.wt_zero hm])
  have hm' : i ∈ σ.nodes := Classical.byContradiction hm
  have hz : ∀ b < k, b ∉ σ.nodes → wAt (σ.toHyper k ns) b = List.replicate (ns b) 0 :=
    fun b hb hbn => by rw [σ.wAt_toHyper hb, σ.wt_zero hbn]
  rw [contrib_of_wAt hi, mulH_eq, σ.wAt_toHyper hi]
  cases σ with
  | lam3 p hf =>
    obtain ⟨hp, h567, _⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hm'; subst hm'
    rw [dimExcept_one _ (fun b hb hbi => hz b hb (by simp [Spor.nodes, hbi]))]
    simp only [Spor.wt, Spor.load, Spor.toHyper, Spor.hf, if_true]
    have : (A (ns i)).ind (lam3W (ns i) false) = uA (ns i) * ell3 (ns i) := by
      rcases h567 with e | e | e <;> rw [e] <;> decide
    rw [this]; simp only [Nat.mul_one]; exact Nat.mul_left_comm _ _ _
  | adjF a b hf =>
    obtain ⟨ha, hb, hab, h1a, h1b⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl
    · rw [dimExcept_two hns _ hb hab (fun x hx h1 h2 => hz x hx (by simp [Spor.nodes]; omega)),
        Spor.wAt_toHyper _ hb]
      simp only [Spor.wt, Spor.load, if_true, if_neg (Ne.symm hab)]
      rw [h1a, h1b]
      show mulB hf * (A 1).ind [2] * (A 1).dim [1] = uA 1 * (8 * mulB hf)
      have e1 : (A 1).ind [2] = uA 1 * 4 := by decide
      have e2 : (A 1).dim [1] = 2 := by decide
      rw [e1, e2]; grind
    · rw [dimExcept_two hns _ ha (Ne.symm hab) (fun x hx h1 h2 => hz x hx (by simp [Spor.nodes]; omega)),
        Spor.wAt_toHyper _ ha]
      simp only [Spor.wt, Spor.load, if_true, if_neg (Ne.symm hab)]
      rw [h1a, h1b]
      show mulB hf * (A 1).ind [1] * (A 1).dim [2] = uA 1 * (3 * mulB hf)
      have e1 : (A 1).ind [1] = uA 1 * 1 := by decide
      have e2 : (A 1).dim [2] = 3 := by decide
      rw [e1, e2]; grind
  | adj3 a b hf =>
    obtain ⟨ha, hb, hab, h2a, h1b⟩ := hσ
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl
    · rw [dimExcept_two hns _ hb hab (fun x hx h1 h2 => hz x hx (by simp [Spor.nodes]; omega)),
        Spor.wAt_toHyper _ hb]
      simp only [Spor.wt, Spor.load, if_true, if_neg (Ne.symm hab)]
      rw [h2a, h1b]
      show mulB hf * (A 2).ind [1, 1] * (A 1).dim [1] = uA 2 * (12 * mulB hf)
      have e1 : (A 2).ind [1, 1] = uA 2 * 6 := by decide
      have e2 : (A 1).dim [1] = 2 := by decide
      rw [e1, e2]; grind
    · rw [dimExcept_two hns _ ha (Ne.symm hab) (fun x hx h1 h2 => hz x hx (by simp [Spor.nodes]; omega)),
        Spor.wAt_toHyper _ ha]
      simp only [Spor.wt, Spor.load, if_true, if_neg (Ne.symm hab)]
      rw [h2a, h1b]
      show mulB hf * (A 1).ind [1] * (A 2).dim [1, 1] = uA 1 * (8 * mulB hf)
      have e1 : (A 1).ind [1] = uA 1 * 1 := by decide
      have e2 : (A 2).dim [1, 1] = 8 := by decide
      rw [e1, e2]; grind
  | lamF a b hf =>
    obtain ⟨ha, hb, hab, h3a, hbw⟩ := hσ
    have hb3 : ns b = 1 ∨ ns b = 2 ∨ ns b = 3 := by omega
    simp only [Spor.nodes, List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl
    · rw [dimExcept_two hns _ hb hab (fun x hx h1 h2 => hz x hx (by simp [Spor.nodes]; omega)),
        Spor.wAt_toHyper _ hb]
      simp only [Spor.wt, Spor.load, if_true, if_neg (Ne.symm hab)]
      rw [h3a, dim_fw _ (hns b hb)]
      show mulB hf * (A 3).ind [0, 1, 0] * (ns b + 1) = uA 3 * (2 * mulB hf * (ns b + 1))
      have e1 : (A 3).ind [0, 1, 0] = uA 3 * 2 := by decide
      rw [e1]; grind
    · rw [dimExcept_two hns _ ha (Ne.symm hab) (fun x hx h1 h2 => hz x hx (by simp [Spor.nodes]; omega)),
        Spor.wAt_toHyper _ ha]
      simp only [Spor.wt, Spor.load, if_true, if_neg (Ne.symm hab)]
      rw [h3a, ind_fw _ (hns i hi)]
      show mulB hf * uA (ns i) * (A 3).dim [0, 1, 0] = uA (ns i) * (6 * mulB hf)
      have e2 : (A 3).dim [0, 1, 0] = 6 := by decide
      rw [e2]; grind
  | tri p q r hf =>
    obtain ⟨hp, hq, hr, hpq, hpr, hqr, h1, h2, h3⟩ := hσ
    have hmem : i = p ∨ i = q ∨ i = r := by
      simpa [Spor.nodes] using hm'
    have hw1 : ∀ x < k, (x = p ∨ x = q ∨ x = r) →
        wAt (Spor.toHyper k ns (.tri p q r hf)) x = [1] := by
      intro x hx hx'
      rw [Spor.wAt_toHyper _ hx]; simp only [Spor.wt]; rw [if_pos hx']
    have hd : (A 1).dim [1] = 2 := by decide
    have hind : (A 1).ind [1] = uA 1 * 1 := by decide
    simp only [Spor.wt, Spor.load, Spor.toHyper, Spor.hf, if_pos hmem]
    have hni : ns i = 1 := by rcases hmem with rfl | rfl | rfl <;> assumption
    rw [hni, hind]
    have hzz : ∀ b < k, b ≠ p → b ≠ q → b ≠ r →
        wAt (Spor.toHyper k ns (.tri p q r hf)) b = List.replicate (ns b) 0 :=
      fun b hb e1 e2 e3 => hz b hb (by simp [Spor.nodes]; omega)
    have hdim : dimExcept (suG k ns) (Spor.toHyper k ns (.tri p q r hf)) i = 4 := by
      rcases hmem with rfl | rfl | rfl
      · rw [dimExcept_three _ hq hr hpq hpr hqr hzz, hw1 q hq (by omega), hw1 r hr (by omega), h2,
          h3, hd]
      · rw [dimExcept_three _ hp hr (Ne.symm hpq) hqr hpr (fun b hb e1 e2 e3 => hzz b hb e2 e1 e3),
          hw1 p hp (by omega), hw1 r hr (by omega), h1, h3, hd]
      · rw [dimExcept_three _ hp hq (Ne.symm hpr) (Ne.symm hqr) hpq
          (fun b hb e1 e2 e3 => hzz b hb e2 e3 e1), hw1 p hp (by omega), hw1 q hq (by omega), h1,
          h2, hd]
    simp only [Spor.toHyper, Spor.hf] at hdim
    rw [hdim]; grind

/-- **Converse**: decorated matter and sporadic data satisfying the balance form a conformal
content. -/
theorem su_conformal_of_bal (hns : ∀ b < k, 1 ≤ ns b) {ms : List SUDMatter} {σs : List Spor}
    (hwf : ∀ m ∈ ms, m.WF k ns) (hσ : ∀ σ ∈ σs, σ.WF k ns) (hbal : SUBal k ns ms σs) :
    Conformal (suG k ns) (ms.map (SUDMatter.toHyper k ns) ++ σs.map (Spor.toHyper k ns)) := by
  intro i hi
  rw [suG_length] at hi
  rw [List.map_append, lsum_append, sud_load hns ms hwf hi, List.map_map]
  have : lsum (σs.map (contribAt (suG k ns) i ∘ Spor.toHyper k ns)) = uA (ns i) * sporL ns σs i := by
    unfold sporL; rw [← lsum_map_mul]
    exact lsum_map_congr (fun σ hσm => Spor.contrib_toHyper hns (hσ σ hσm) hi)
  rw [this, ← Nat.mul_add]
  have E := hbal i hi
  unfold decL at E
  unfold targetAt; rw [fac_suG ns hi, target_A_uA _ (hns i hi), E, quivN]
  exact Nat.mul_comm _ _

end

end Semisimple
end N2
