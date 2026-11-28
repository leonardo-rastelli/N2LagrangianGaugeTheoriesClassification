import N2Classification.Higgsless.Edges
import N2Classification.Catalogue.Cycles

/-!
# Flavor-free cycles and rare theories

**Cycles** (`InCycle`, CENSUS §3.3). A flavor-free cycle is
* an `SO(2n+2) – USp(2n)` loop of length `2k ≥ 4` (`n ≥ 2`; all edges half-bifundamentals), or
* the length-2 loop `SO(8) × USp(6)` with two half-bifundamentals in *different* `8`s
  (`soUspLoop 3 1`), or
* a mixed label-4 loop `mixLoop w` with no two cyclically adjacent `SU(4)`s and no two
  cyclically adjacent `USp(4)`s (i.e. an alternating `SO(6) – USp(4)` loop), of length `≥ 3`.

Excluded: every `SU(N)` loop (full bifundamentals), `soUspLoop n 1` for `n ≠ 3` (the two
half-hypers of the full bifundamental coincide), mixed loops with an `SU(4) – SU(4)` edge, and
the length-2 mixed loops (full `(6,4)`).

**Rare theories**: only R1, `SU(3) × SU(2)` with `½(8,2)`, is flavor-free.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- Two valid hypers with the same half flag and the same weights are equal. -/
theorem shyper_eq {gs : List SimpleData} {h₁ h₂ : SHyper} (v1 : Valid gs h₁) (v2 : Valid gs h₂)
    (hh : h₁.half = h₂.half) (hw : ∀ a < gs.length, wAt h₁ a = wAt h₂ a) : h₁ = h₂ := by
  obtain ⟨ws₁, b₁⟩ := h₁
  obtain ⟨ws₂, b₂⟩ := h₂
  simp only at hh; subst hh
  have l1 := v1.1; have l2 := v2.1
  simp only at l1 l2
  congr 1
  apply List.ext_getElem (by rw [l1, l2])
  intro i hi1 hi2
  have := hw i (by rw [← l1]; exact hi1)
  simp only [wAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.getD_some] at this
  exact this

/-- **A full edge whose end roles determine the weights cannot be realised flavor-free.** -/
theorem ff_no_full_unique {s : Skeleton} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes s fs c) (hff : FlavorFree fs c) {e : Edge}
    (he : e ∈ s.edges) (hfull : e.half = false)
    (hUa : ∀ f ρ w w', KindOK (kindAt s e.a) f → roleOf (kindAt s e.a) e.ra = some ρ →
      ρ ∈ roles f w → ρ ∈ roles f w' → w = w')
    (hUb : ∀ f ρ w w', KindOK (kindAt s e.b) f → roleOf (kindAt s e.b) e.rb = some ρ →
      ρ ∈ roles f w → ρ ∈ roles f w' → w = w') : False := by
  obtain ⟨φ, ψ, _, hK, hrange, R, Lc, hRe, hRr, hc, _, _⟩ := hR
  have he' := he
  rw [← hRe] at he'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
  have hmem := edge_hypers_mem (fs := fs) (s := s) hc hp
  rcases hRr p hp with ⟨h, hs, hh, _⟩ | ⟨h₁, h₂, hs, _, hh₁, hh₂, hE₁, hE₂⟩
  · have := hff.1 h (hmem h (by rw [hs]; exact List.mem_singleton_self _))
    rw [hh, hfull] at this; exact absurd this (by decide)
  · have hnd := edge_hypers_nodup hc hff.2 hp
    rw [hs] at hnd
    have hne : h₁ ≠ h₂ := by intro e; subst e; simp at hnd
    apply hne
    have kOK : ∀ x, x < s.nodes.length → KindOK (kindAt s x) (fs.getD (φ x) .G2) := fun x hx =>
      hK x hx (φ x) (by unfold nodeFacs; split <;> simp)
    unfold EdgeHyp at hE₁ hE₂
    obtain ⟨v1, hE₁⟩ := hE₁
    obtain ⟨v2, hE₂⟩ := hE₂
    split at hE₁
    · rw [hE₁.2.2.2.1] at hfull; exact absurd hfull (by decide)
    split at hE₂
    · contradiction
    obtain ⟨g1, ⟨ρa, hka, hra⟩, ⟨ρb, hkb, hrb⟩⟩ := hE₁
    obtain ⟨g2, ⟨ρa', hka', hra'⟩, ⟨ρb', hkb', hrb'⟩⟩ := hE₂
    rw [hka] at hka'; cases hka'
    rw [hkb] at hkb'; cases hkb'
    have wa := hUa _ _ _ _ (kOK _ (hrange _ he).1) hka hra hra'
    have wb := hUb _ _ _ _ (kOK _ (hrange _ he).2) hkb hrb hrb'
    refine shyper_eq v1 v2 (by rw [hh₁, hh₂]) fun x hx => ?_
    by_cases xa : x = φ p.1.a
    · subst xa; exact wa
    by_cases xb : x = φ p.1.b
    · subst xb; exact wb
    have t1 := g1.2.2.2.2.2 x hx xa xb
    have t2 := g2.2.2.2.2.2 x hx xa xb
    unfold TrivAt at t1 t2; rw [t1, t2]

/-! ## Role uniqueness for the cycle nodes -/

theorem roles_C_uspF {n : Nat} {w : List Nat} (h : Role.uspF n ∈ roles (.C n) w) : w = ω n 0 := by
  simp only [roles, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp_all

theorem roles_B2_uspF {w : List Nat} (h : Role.uspF 2 ∈ roles (.B 2) w) : w = [0, 1] := by
  simp only [roles, List.mem_append] at h
  rcases h with (h | h) | h | h <;> split at h <;> simp_all

theorem roles_D_soV {m : Nat} (hm : m ≠ 4) {N : Nat} {w : List Nat}
    (h : Role.soV N ∈ roles (.D m) w) : w = ω m 0 := by
  simp only [roles, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp_all

theorem roles_A3_soV {N : Nat} {w : List Nat} (h : Role.soV N ∈ roles (.A 3) w) :
    w = [0, 1, 0] := by
  simp only [roles, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all

theorem roles_C2_soV {N : Nat} {w : List Nat} (h : Role.soV N ∈ roles (.C 2) w) :
    w = [0, 1] := by
  simp only [roles, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp_all

/-- Uniqueness at a `USp(2n)` node through its fundamental (`C n`, or `B 2` for `n = 2`). -/
theorem uniq_C (n : Nat) : ∀ f ρ w w', KindOK (.fac (.C n)) f →
    roleOf (.fac (.C n)) .F = some ρ → ρ ∈ roles f w → ρ ∈ roles f w' → w = w' := by
  intro f ρ w w' hK hρ h1 h2
  have hρ' : ρ = .uspF n := by
    unfold roleOf at hρ; split at hρ <;> simp_all
  subst hρ'
  rcases hK.2 with rfl | ⟨hc, rfl⟩
  · rw [roles_C_uspF h1, roles_C_uspF h2]
  · cases hc; rw [roles_B2_uspF h1, roles_B2_uspF h2]

/-- Uniqueness at the `SO(2n+2)` node of an `SO–USp` loop, `n ≠ 3`. -/
theorem uniq_so (n : Nat) (hn : n ≠ 3) : ∀ f ρ w w', KindOK (soNode n).k f →
    roleOf (soNode n).k (soRep n) = some ρ → ρ ∈ roles f w → ρ ∈ roles f w' → w = w' := by
  intro f ρ w w' hK hρ h1 h2
  unfold soNode soRep at *
  by_cases h2n : n = 2
  · subst h2n
    simp only [if_true] at hK hρ
    unfold roleOf at hρ; simp at hρ; subst hρ
    rcases hK.2 with rfl | ⟨h, _⟩
    · rw [roles_A3_soV h1, roles_A3_soV h2]
    · cases h
  · simp only [h2n, if_false] at hK hρ
    unfold roleOf at hρ
    have hρ' : ρ = .soV (2 * (n + 1)) := by split at hρ <;> simp_all
    subst hρ'
    rcases hK.2 with rfl | ⟨h, _⟩
    · rw [roles_D_soV (by omega) h1, roles_D_soV (by omega) h2]
    · cases h


/-! ## The flavor-free cycles -/

/-- A full edge of effective weight `≠ 2` cannot be realised flavor-free. -/
theorem ff_no_full_simple {s : Skeleton} {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hR : Realizes s fs c) (hff : FlavorFree fs c) {e : Edge}
    (he : e ∈ s.edges) (hfull : e.half = false) (hne : skEffW s e ≠ 2) : False := by
  obtain ⟨φ, ψ, H⟩ := ff_edge hfs hR hff
  rcases H e he with h | ⟨h2, _⟩
  · rw [hfull] at h; exact absurd h (by decide)
  · exact hne h2

theorem skEffW_ne_two {s : Skeleton} {e : Edge} (h : repSd (kindAt s e.a) e.ra = false) :
    skEffW s e ≠ 2 := by
  unfold skEffW; split
  · decide
  · rw [h]; simp

/-- No two cyclically adjacent `SU(4)`s. -/
def NoTT (w : List Bool) : Prop :=
  ∀ i < w.length, w.getD i true = false ∨ w.getD ((i + 1) % w.length) true = false

/-- The flavor-free cycle skeleta. -/
def IsFFCycleSkel (s : Skeleton) : Prop :=
  (∃ n k, 2 ≤ n ∧ 2 ≤ k ∧ s = soUspLoop n k) ∨ s = soUspLoop 3 1 ∨
  (∃ w, 3 ≤ w.length ∧ MixOK w ∧ NoTT w ∧ s = mixLoop w)

/-- **Flavor-free cycles.** -/
def FFCycle (fs : List Factor) (c : List SHyper) : Prop := ∃ s, IsFFCycleSkel s ∧ Realizes s fs c

theorem FFCycle.inCycle {fs : List Factor} {c : List SHyper} (h : FFCycle fs c) :
    InCycle fs c := by
  obtain ⟨s, hs, hR⟩ := h
  refine ⟨s, ?_, hR⟩
  rcases hs with ⟨n, k, hn, hk, rfl⟩ | rfl | ⟨w, hw, hm, _, rfl⟩
  · exact Or.inr (Or.inl ⟨n, k, hn, by omega, rfl⟩)
  · exact Or.inr (Or.inl ⟨3, 1, by omega, Nat.le_refl _, rfl⟩)
  · exact Or.inr (Or.inr ⟨w, by omega, hm, rfl⟩)

theorem mix_kind (w : List Bool) (i : Nat) (hi : i < w.length) (h : w.getD i true = true) :
    kindAt (mixLoop w) i = .fac (.A 3) := by
  rw [kindAt_eq, mix_node w i hi, h]; rfl

theorem mix_kind_f (w : List Bool) (i : Nat) (hi : i < w.length) (h : w.getD i true = false) :
    kindAt (mixLoop w) i = .fac (.C 2) := by
  rw [kindAt_eq, mix_node w i hi, h]; rfl

theorem uniq_A3 : ∀ f ρ w w', KindOK (.fac (.A 3)) f →
    roleOf (.fac (.A 3)) .L2 = some ρ → ρ ∈ roles f w → ρ ∈ roles f w' → w = w' := by
  intro f ρ w w' hK hρ h1 h2
  have hρ' : ρ = .soV 6 := by unfold roleOf at hρ; simp at hρ; exact hρ.symm
  subst hρ'
  rcases hK.2 with rfl | ⟨h, _⟩
  · rw [roles_A3_soV h1, roles_A3_soV h2]
  · cases h

/-- **Classification of flavor-free cycles.** -/
theorem ff_cycle {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (h : InCycle fs c) (hff : FlavorFree fs c) : FFCycle fs c := by
  obtain ⟨s, hs, hR⟩ := h
  rcases hs with ⟨n, k, hn, hk, rfl⟩ | ⟨n, k, hn, hk, rfl⟩ | ⟨w, hw, hm, rfl⟩
  · -- SU(N) loops: full bifundamentals
    exfalso
    have he : (⟨0, 1 % k, .F, .F, false⟩ : Edge) ∈ (suLoop n k).edges :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
    refine ff_no_full_simple hfs hR hff he rfl ?_
    have hk0 : kindAt (suLoop n k) 0 = .fac (.A n) := by
      rw [kindAt_eq, suLoop_node n k 0 (by omega)]
    have hk1 : kindAt (suLoop n k) (1 % k) = .fac (.A n) := by
      rw [kindAt_eq, suLoop_node n k _ (Nat.mod_lt _ (by omega))]
    unfold skEffW; simp only [hk0, hk1]
    rcases n with _ | _ | n
    · omega
    · decide
    · simp [repSd]
  · by_cases hk1 : k = 1
    · subst hk1
      by_cases hn3 : n = 3
      · subst hn3; exact ⟨_, Or.inr (Or.inl rfl), hR⟩
      exfalso
      have he : (⟨0, 1, soRep n, .F, false⟩ : Edge) ∈ (soUspLoop n 1).edges := by
        simp [soUspLoop]
      have ka : kindAt (soUspLoop n 1) 0 = (soNode n).k := by
        rw [kindAt_eq, soUsp_node n 1 0 (by omega)]; rfl
      have kb : kindAt (soUspLoop n 1) 1 = .fac (.C n) := by
        rw [kindAt_eq, soUsp_node n 1 1 (by omega)]; rfl
      exact ff_no_full_unique hfs hR hff he rfl (by rw [ka]; exact uniq_so n hn3)
        (by rw [kb]; exact uniq_C n)
    · exact ⟨_, Or.inl ⟨n, k, hn, by omega, rfl⟩, hR⟩
  · by_cases h2 : w.length = 2
    · exfalso
      match w, h2, hm with
      | [true, true], _, _ =>
        have he : (⟨0, 1, .F, .F, false⟩ : Edge) ∈ (mixLoop [true, true]).edges := by
          decide
        exact ff_no_full_simple hfs hR hff he rfl (skEffW_ne_two (by decide))
      | [true, false], _, _ =>
        have he : (⟨0, 1, .L2, .F, false⟩ : Edge) ∈ (mixLoop [true, false]).edges := by
          simp [mixLoop, mixEdge]
        exact ff_no_full_unique hfs hR hff he rfl (by exact uniq_A3) (by exact uniq_C 2)
      | [false, true], _, _ =>
        have he : (⟨0, 1, .F, .L2, false⟩ : Edge) ∈ (mixLoop [false, true]).edges := by
          simp [mixLoop, mixEdge]
        exact ff_no_full_unique hfs hR hff he rfl (by exact uniq_C 2) (by exact uniq_A3)
      | [false, false], _, hm =>
        have := hm 0 (by decide); simp at this
    · by_cases htt : NoTT w
      · exact ⟨_, Or.inr (Or.inr ⟨w, by omega, hm, htt, rfl⟩), hR⟩
      exfalso
      have htt' : ∃ i, i < w.length ∧ w.getD i true = true ∧
          w.getD ((i + 1) % w.length) true = true := by
        apply Classical.byContradiction; intro hno; apply htt; intro i hi
        cases ha : w.getD i true
        · exact Or.inl rfl
        cases hb : w.getD ((i + 1) % w.length) true
        · exact Or.inr rfl
        exact absurd ⟨i, hi, ha, hb⟩ hno
      obtain ⟨i, hi, ha, hb⟩ := htt'
      have hedges : (mixLoop w).edges = (List.range w.length).map fun i =>
          mixEdge (w.getD i true) (w.getD ((i + 1) % w.length) true) i ((i + 1) % w.length)
            true := by
        simp [mixLoop, h2]
      have he : (⟨i, (i + 1) % w.length, .F, .F, false⟩ : Edge) ∈ (mixLoop w).edges := by
        rw [hedges]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [ha, hb]; rfl⟩
      exact ff_no_full_simple hfs hR hff he rfl (skEffW_ne_two (by
        show repSd (kindAt (mixLoop w) i) .F = false
        rw [mix_kind w i hi ha]; rfl))

/-! ## Rare theories -/

/-- R1 (both factor orders): the flavor-free rare theories. -/
def FFRare (fs : List Factor) (c : List SHyper) : Prop :=
  ∃ p ∈ rareList.take 2, fs = p.1 ∧ c.Perm p.2

theorem FFRare.rare {fs : List Factor} {c : List SHyper} (h : FFRare fs c) : Rare fs c := by
  obtain ⟨p, hp, h1, h2⟩ := h
  exact ⟨p, List.mem_of_mem_take hp, h1, h2⟩

theorem rare_check : ∀ p ∈ rareList, (∀ x ∈ p.2, x.half = true) → p ∈ rareList.take 2 := by
  decide

/-- **Only R1 is flavor-free.** -/
theorem ff_rare {fs : List Factor} {c : List SHyper} (h : Rare fs c) (hff : FlavorFree fs c) :
    FFRare fs c := by
  obtain ⟨p, hp, h1, h2⟩ := h
  exact ⟨p, rare_check p hp fun x hx => hff.1 x (h2.mem_iff.mpr hx), h1, h2⟩

end Higgsless
end N2
