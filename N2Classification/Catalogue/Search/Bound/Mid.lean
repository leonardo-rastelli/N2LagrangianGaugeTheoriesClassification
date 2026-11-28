import N2Classification.Catalogue.Search.Bound.MidChk.C15B
import N2Classification.Catalogue.Search.Bound.MidChk.C15A
import N2Classification.Catalogue.Search.Bound.MidChk.C16C
import N2Classification.Catalogue.Search.Bound.MidChk.C16D
import N2Classification.Catalogue.Search.Bound.MidChk.C16A
import N2Classification.Catalogue.Search.Bound.MidChk.C17B
import N2Classification.Catalogue.Search.Bound.MidChk.C17A
import N2Classification.Catalogue.Search.Bound.MidChk.C18C
import N2Classification.Catalogue.Search.Bound.MidChk.C18D
import N2Classification.Catalogue.Search.Bound.MidChk.C18A
import N2Classification.Catalogue.Search.Bound.MidChk.C19B
import N2Classification.Catalogue.Search.Bound.MidChk.C19A
import N2Classification.Catalogue.Search.Bound.MidChk.C20C
import N2Classification.Catalogue.Search.Bound.MidChk.C20D
import N2Classification.Catalogue.Search.Bound.MidChk.C20A
import N2Classification.Catalogue.Search.Bound.MidChk.C21B
import N2Classification.Catalogue.Search.Bound.MidChk.C21A
import N2Classification.Catalogue.Search.Bound.MidChk.C22C
import N2Classification.Catalogue.Search.Bound.MidChk.C22D
import N2Classification.Catalogue.Search.Bound.MidChk.C22A
import N2Classification.Catalogue.Search.Bound.MidChk.C23B
import N2Classification.Catalogue.Search.Bound.MidChk.C23A
import N2Classification.Catalogue.Search.Bound.MidChk.C24C
import N2Classification.Catalogue.Search.Bound.MidChk.C24D
import N2Classification.Catalogue.Search.Bound.MidChk.C24A
import N2Classification.Catalogue.Search.Bound.MidChk.C25B
import N2Classification.Catalogue.Search.Bound.MidChk.C25A
import N2Classification.Catalogue.Search.Bound.MidChk.C26C
import N2Classification.Catalogue.Search.Bound.MidChk.C26D
import N2Classification.Catalogue.Search.Bound.MidChk.C26A
import N2Classification.Catalogue.Search.Bound.MidChk.C27B
import N2Classification.Catalogue.Search.Bound.MidChk.C27A
import N2Classification.Catalogue.Search.Bound.MidChk.C28C
import N2Classification.Catalogue.Search.Bound.MidChk.C28D
import N2Classification.Catalogue.Search.Bound.MidChk.C28A
import N2Classification.Catalogue.Search.Bound.MidChk.C29B
import N2Classification.Catalogue.Search.Bound.MidChk.C29A
import N2Classification.Catalogue.Search.Bound.MidChk.C30C
import N2Classification.Catalogue.Search.Bound.MidChk.C30D
import N2Classification.Catalogue.Search.Bound.MidChk.C30A
import N2Classification.Catalogue.Search.Bound.MidChk.C31B
import N2Classification.Catalogue.Search.Bound.MidChk.C31A
import N2Classification.Catalogue.Search.Bound.MidChk.C32C
import N2Classification.Catalogue.Search.Bound.MidChk.C32D
import N2Classification.Catalogue.Search.Bound.MidChk.C32A
import N2Classification.Catalogue.Search.Bound.MidChk.C33B
import N2Classification.Catalogue.Search.Bound.MidChk.C33A
import N2Classification.Catalogue.Search.Bound.MidChk.C34C
import N2Classification.Catalogue.Search.Bound.MidChk.C34D
import N2Classification.Catalogue.Search.Bound.MidChk.C34A
import N2Classification.Catalogue.Search.Bound.MidChk.C35B
import N2Classification.Catalogue.Search.Bound.MidChk.C35A
import N2Classification.Catalogue.Search.Bound.MidChk.C36C
import N2Classification.Catalogue.Search.Bound.MidChk.C36D
import N2Classification.Catalogue.Search.Bound.MidChk.C36A
import N2Classification.Catalogue.Search.Bound.MidChk.C37B
import N2Classification.Catalogue.Search.Bound.MidChk.C37A
import N2Classification.Catalogue.Search.Bound.MidChk.C38C
import N2Classification.Catalogue.Search.Bound.MidChk.C38D
import N2Classification.Catalogue.Search.Bound.MidChk.C38A
import N2Classification.Catalogue.Search.Bound.MidChk.C39B
import N2Classification.Catalogue.Search.Bound.MidChk.C39A
import N2Classification.Catalogue.Search.Bound.MidChk.C40C
import N2Classification.Catalogue.Search.Bound.MidChk.C40D
import N2Classification.Catalogue.Search.Bound.MidChk.C40A
import N2Classification.Catalogue.Search.Bound.MidChk.C41B
import N2Classification.Catalogue.Search.Bound.MidChk.C41A
import N2Classification.Catalogue.Search.Bound.MidChk.C42C
import N2Classification.Catalogue.Search.Bound.MidChk.C42D
import N2Classification.Catalogue.Search.Bound.MidChk.C42A
import N2Classification.Catalogue.Search.Bound.MidSound
import N2Classification.Catalogue.Search.Bound.MidAllowChk

/-!
# Root labels `15 … 42`

**`bnd_mid`**: `P6FinAt M` for `15 ≤ M ≤ 42`. A tree at a root of label `M` either passes the ADE
test, or its children are relevant (`bnd_mid_rel`), so its summary is produced by the filtered
step `stepP` over the oracle `bnd_T` (`bnd_stepP_sound`, `bnd_T_sound`) and the tree is found by
`matP` up to the order of children (`bnd_matP_complete`, `bnd_dom_closed`); the kernel checks
`bnd_rck_*` (`Bound/MidChk/`) show that every such non-ADE tree is `goodB`.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

theorem bnd_mid_of {M : Nat} (hM : 15 ≤ M) (hM' : M ≤ 42)
    (hchk : ∀ k ∈ rootKinds M, bnd_rootChkK M k = true) : P6FinAt M := by
  intro k f t hb
  have hk := root_kind hb
  have hb' : Br (2 * M + 2 + 1) (rootSt k M) t := br_fuel f _ t _ hb (by simp [fuelB, rootSt])
  obtain ⟨hty, h1, h2, h3⟩ := bnd_root_kids (g := 2 * M + 2) (by omega) hb'
  have hc := hchk k hk
  unfold bnd_rootChkK at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hcl, hall⟩ := hc
  rcases Bool.eq_false_or_eq_true (smT true (2 * M + 2 + 1) t).ok with hok | hno
  · exact .inl ⟨_, hok⟩
  have hrel := bnd_mid_allow hM hM' (bnd_allow_of hM hM' hty) h1 h2 (by rw [← h3]; exact hno)
  have hF : (rootSt k M).root = true → ∀ c ∈ t.ch,
      bnd_fltS (rootSt k M) (smT false (2 * M + 2 + 1).pred c.2.2.2) = true :=
    fun _ c hc => hrel _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hσ := bnd_stepP_sound bnd_T_sound _ _ _ hcl hb' hF
  obtain ⟨t', ht', hsim⟩ := bnd_matP_complete bnd_T_sound bnd_dom_closed _ _ _ hcl hb' hF
  have h4 := hall _ hσ
  simp only [rootSt] at h4 ht'
  rw [hno, Bool.false_or, List.all_eq_true] at h4
  exact .inr ⟨_, t', hsim, h4 t' ht'⟩

theorem bnd_mid_chk (M : Nat) (h1 : 15 ≤ M) (h2 : M ≤ 42) :
    ∀ k ∈ rootKinds M, bnd_rootChkK M k = true := by
  intro k hk
  have : M = 15 ∨ M = 16 ∨ M = 17 ∨ M = 18 ∨ M = 19 ∨ M = 20 ∨ M = 21 ∨ M = 22 ∨ M = 23 ∨ M = 24 ∨ M = 25 ∨ M = 26 ∨ M = 27 ∨ M = 28 ∨ M = 29 ∨ M = 30 ∨ M = 31 ∨ M = 32 ∨ M = 33 ∨ M = 34 ∨ M = 35 ∨ M = 36 ∨ M = 37 ∨ M = 38 ∨ M = 39 ∨ M = 40 ∨ M = 41 ∨ M = 42 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e : rootKinds 15 = [.fac (.B 8), .fac (.A 14)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_15B
    · exact bnd_rck_15A
  · have e : rootKinds 16 = [.fac (.C 8), .fac (.D 9), .fac (.A 15)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_16C
    · exact bnd_rck_16D
    · exact bnd_rck_16A
  · have e : rootKinds 17 = [.fac (.B 9), .fac (.A 16)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_17B
    · exact bnd_rck_17A
  · have e : rootKinds 18 = [.fac (.C 9), .fac (.D 10), .fac (.A 17)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_18C
    · exact bnd_rck_18D
    · exact bnd_rck_18A
  · have e : rootKinds 19 = [.fac (.B 10), .fac (.A 18)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_19B
    · exact bnd_rck_19A
  · have e : rootKinds 20 = [.fac (.C 10), .fac (.D 11), .fac (.A 19)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_20C
    · exact bnd_rck_20D
    · exact bnd_rck_20A
  · have e : rootKinds 21 = [.fac (.B 11), .fac (.A 20)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_21B
    · exact bnd_rck_21A
  · have e : rootKinds 22 = [.fac (.C 11), .fac (.D 12), .fac (.A 21)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_22C
    · exact bnd_rck_22D
    · exact bnd_rck_22A
  · have e : rootKinds 23 = [.fac (.B 12), .fac (.A 22)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_23B
    · exact bnd_rck_23A
  · have e : rootKinds 24 = [.fac (.C 12), .fac (.D 13), .fac (.A 23)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_24C
    · exact bnd_rck_24D
    · exact bnd_rck_24A
  · have e : rootKinds 25 = [.fac (.B 13), .fac (.A 24)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_25B
    · exact bnd_rck_25A
  · have e : rootKinds 26 = [.fac (.C 13), .fac (.D 14), .fac (.A 25)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_26C
    · exact bnd_rck_26D
    · exact bnd_rck_26A
  · have e : rootKinds 27 = [.fac (.B 14), .fac (.A 26)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_27B
    · exact bnd_rck_27A
  · have e : rootKinds 28 = [.fac (.C 14), .fac (.D 15), .fac (.A 27)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_28C
    · exact bnd_rck_28D
    · exact bnd_rck_28A
  · have e : rootKinds 29 = [.fac (.B 15), .fac (.A 28)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_29B
    · exact bnd_rck_29A
  · have e : rootKinds 30 = [.fac (.C 15), .fac (.D 16), .fac (.A 29)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_30C
    · exact bnd_rck_30D
    · exact bnd_rck_30A
  · have e : rootKinds 31 = [.fac (.B 16), .fac (.A 30)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_31B
    · exact bnd_rck_31A
  · have e : rootKinds 32 = [.fac (.C 16), .fac (.D 17), .fac (.A 31)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_32C
    · exact bnd_rck_32D
    · exact bnd_rck_32A
  · have e : rootKinds 33 = [.fac (.B 17), .fac (.A 32)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_33B
    · exact bnd_rck_33A
  · have e : rootKinds 34 = [.fac (.C 17), .fac (.D 18), .fac (.A 33)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_34C
    · exact bnd_rck_34D
    · exact bnd_rck_34A
  · have e : rootKinds 35 = [.fac (.B 18), .fac (.A 34)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_35B
    · exact bnd_rck_35A
  · have e : rootKinds 36 = [.fac (.C 18), .fac (.D 19), .fac (.A 35)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_36C
    · exact bnd_rck_36D
    · exact bnd_rck_36A
  · have e : rootKinds 37 = [.fac (.B 19), .fac (.A 36)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_37B
    · exact bnd_rck_37A
  · have e : rootKinds 38 = [.fac (.C 19), .fac (.D 20), .fac (.A 37)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_38C
    · exact bnd_rck_38D
    · exact bnd_rck_38A
  · have e : rootKinds 39 = [.fac (.B 20), .fac (.A 38)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_39B
    · exact bnd_rck_39A
  · have e : rootKinds 40 = [.fac (.C 20), .fac (.D 21), .fac (.A 39)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_40C
    · exact bnd_rck_40D
    · exact bnd_rck_40A
  · have e : rootKinds 41 = [.fac (.B 21), .fac (.A 40)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact bnd_rck_41B
    · exact bnd_rck_41A
  · have e : rootKinds 42 = [.fac (.C 21), .fac (.D 22), .fac (.A 41)] := by decide
    rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact bnd_rck_42C
    · exact bnd_rck_42D
    · exact bnd_rck_42A

/-- **Root labels `15 … 42`.** -/
theorem bnd_mid : ∀ M, 15 ≤ M → M ≤ 42 → P6FinAt M :=
  fun M h1 h2 => bnd_mid_of h1 h2 (bnd_mid_chk M h1 h2)

end Search
end Catalogue
end N2
