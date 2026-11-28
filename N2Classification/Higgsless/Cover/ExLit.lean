import N2Classification.Higgsless.Cover.ExFam
import N2Classification.Higgsless.Cover.FbSp
import N2Classification.Catalogue.Iso

/-!
# Literals of `fa_spSk` with an `SO(12) + ½32` node next to a big `USp` (`ex_`, branch `ub-exotic`)

`F073–F079` (`USp(16)[SO(12)+½X, …]`) and `F081`, `F082`
(`USp(28)[SO(16), SO(20)[USp(8)], SO(24)[USp(16)[SO(12)+½X]]]`): the certificate `exV χ`
(resp. `exVP χ 1`, one trunk pair) padded to the actual ranks, with two other `SO` neighbours of the
`USp` as the isotropic legs.  The literals write their edges `USp` end first; `exRe` reverses them
(`realizes_map`).
-/

set_option Elab.async false

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Reverse the `USp → SO` edges. -/
def exFl (e : Edge) : Bool := e.ra == .F && e.rb == .V
def exRe (s : Skeleton) : Skeleton := ⟨s.nodes, s.edges.map (imgE id exFl)⟩

/-! ## One `USp` with three `SO` neighbours -/

def exLitQ (m d1 d2 : Nat) : OSQ := mkQ [false, true, true, true] [m, d1, d2, 12] [(1, 0), (2, 0), (3, 0)]

theorem exLitQ_wf {m d1 d2 : Nat} (hm : m % 2 = 0) : (exLitQ m d1 d2).WF := by
  refine mkQ_wf _ _ _ (by decide) fun v hv h => ?_
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by simp at hv; omega) with rfl | rfl | rfl | rfl
  · exact hm
  all_goals exact absurd h (by decide)

def exLitEmb {m d1 d2 : Nat} (hm : 12 ≤ m) (h1 : 8 ≤ d1) (h2 : 8 ≤ d2) : Emb exVQ (exLitQ m d1 d2) where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ 4 ≤ v by omega) with rfl | rfl | rfl | rfl | h
    · exact hm
    · exact h1
    · exact h2
    · exact Nat.le_refl _
    · show exVQ.dim v ≤ _
      have : exVQ.dim v = 0 := by
        simp only [exVQ, mkQ, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
      rw [this]; exact Nat.zero_le _

def exLitW (χ : Bool) {m d1 d2 : Nat} (hm : 12 ≤ m) (hm2 : m % 2 = 0) (h1 : 8 ≤ d1) (h2 : 8 ≤ d2) :
    LocWitness (exLitQ m d1 d2) 3 (exΛ χ) :=
  LocWitness.ofEmb exVQ_wf (exLitQ_wf hm2) (exLitEmb hm h1 h2) (exV χ) (ev := 2) (by decide)
    (Or.inl rfl) rfl

/-- Irreps of the literal patterns. -/
def exLR (v : Nat) : Rep := if v = 0 then .F else .V

theorem exLitFacts {m d1 d2 : Nat} (hm2 : m % 2 = 0) {K : Nat → Kind} {ρ : Nat → Role}
    (hk : ∀ v < 4, K v ≠ .so4)
    (hr : ∀ v < 4, ∃ ρ', roleOf (K v) (exLR v) = some ρ' ∧ trk_orth ρ' = ρ v)
    (hsd : ∀ v < 4, cov_roleSD (ρ v) = some ((exLitQ m d1 d2).so v, (exLitQ m d1 d2).dim v))
    (h4 : ∀ v < 4, K v ≠ .fac (.D 4)) :
    FbFacts (exLitQ m d1 d2) 4 K exLR ρ exV0_rep where
  wf := exLitQ_wf hm2
  bnd := exV0_facts.bnd
  kind := hk
  role := hr
  sd := hsd
  rep := exV0_facts.rep
  single4 v hv h := absurd h (h4 v hv)

theorem ex_lit4_wit {s : Skeleton} {m d1 d2 : Nat} (hm : 12 ≤ m) (hm2 : m % 2 = 0) (h1 : 8 ≤ d1)
    (h2 : 8 ≤ d2) {K : Nat → Kind} {ρ : Nat → Role} {τ σ : Nat → Nat}
    (hmap : N2.Catalogue.SkMap s (exRe s) id id exFl)
    (S : FbShape (exRe s) (exLitQ m d1 d2) 4 K exLR τ σ)
    (F : FbFacts (exLitQ m d1 d2) 4 K exLR ρ exV0_rep) (hρ : ρ 3 = .soV 12)
    (hok : ex_locOK (kindAt (exRe s) (τ 3)) ((exRe s).nodes.getD (τ 3) dfltNode).residual exSpin12
      none = true)
    (hpc : 2 * ((exRe s).nodes.getD (τ 3) dfltNode).residual ≤ budget (kindAt (exRe s) (τ 3)))
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes s fs c) : HasHiggsWitness fs c :=
  ex_V_finish S F (by decide) hρ rfl rfl (fun χ => exLitW χ hm hm2 h1 h2) hok hpc hfs hff
    (realizes_map hmap hR)

/-- Kinds/roles from lists. -/
def exLK (l : List Kind) (v : Nat) : Kind := l.getD v .so4
def exLρ (l : List Role) (v : Nat) : Role := l.getD v .so7S
def exLτ (l : List Nat) (v : Nat) : Nat := l.getD v 0

/-! ## `F073 – F079` -/

theorem ex_lit73 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 73) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 12) (d2 := 12) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 6), .fac (.D 6), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 12, .soV 12, .soV 12]) (τ := exLτ [0, 2, 3, 1]) (σ := exLτ [1, 2, 0])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

theorem ex_lit74 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 74) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 12) (d2 := 12) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 6), .fac (.D 6), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 12, .soV 12, .soV 12]) (τ := exLτ [0, 2, 3, 1]) (σ := exLτ [1, 2, 0])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

theorem ex_lit75 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 75) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 12) (d2 := 12) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 6), .fac (.D 6), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 12, .soV 12, .soV 12]) (τ := exLτ [0, 2, 3, 1]) (σ := exLτ [1, 2, 0])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

theorem ex_lit76 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 76) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 10) (d2 := 14) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 5), .fac (.D 7), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 10, .soV 14, .soV 12]) (τ := exLτ [0, 1, 3, 2]) (σ := exLτ [0, 2, 1])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

theorem ex_lit77 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 77) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 10) (d2 := 14) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 5), .fac (.D 7), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 10, .soV 14, .soV 12]) (τ := exLτ [0, 1, 3, 2]) (σ := exLτ [0, 2, 1])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

theorem ex_lit78 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 78) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 12) (d2 := 12) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 6), .fac (.D 6), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 12, .soV 12, .soV 12]) (τ := exLτ [0, 2, 4, 1]) (σ := exLτ [1, 3, 0])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

theorem ex_lit79 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 79) fs c) : HasHiggsWitness fs c :=
  ex_lit4_wit (m := 16) (d1 := 12) (d2 := 12) (by decide) (by decide) (by decide) (by decide)
    (K := exLK [.fac (.C 8), .fac (.D 6), .fac (.D 6), .fac (.D 6)])
    (ρ := exLρ [.uspF 8, .soV 12, .soV 12, .soV 12]) (τ := exLτ [0, 2, 4, 1]) (σ := exLτ [1, 3, 0])
    (by constructor <;> decide) (by constructor <;> decide)
    (exLitFacts (by decide) (by decide) (by decide) (by decide) (by decide)) rfl
    (by decide) (by decide) hfs hff hR

/-! ## `F081`, `F082`: one trunk pair -/

/-- `USp(28)[SO(16), SO(20), SO(12) – USp(16) – SO(24)]` in the numbering of `exVPQ 1`. -/
def ex81Q : OSQ := ⟨(exVPQ 1).so, fun v => [28, 16, 20, 12, 16, 24].getD v 12, (exVPQ 1).edges⟩

theorem ex81Q_wf : ex81Q.WF := by
  refine ⟨(exVPQ_wf 1).edge_types, fun v hv => ?_⟩
  by_cases h : v < 6
  · revert hv; revert h; revert v; decide
  · show [28, 16, 20, 12, 16, 24].getD v 12 % 2 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

def ex81Emb : Emb (exVPQ 1) ex81Q where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := by
    by_cases h : v < 6
    · revert h; revert v; decide
    · have e1 : (exVPQ 1).dim v = 12 := by
        simp only [exVPQ, insQ, show ¬ v < 4 by omega, if_false]; split <;> rfl
      show _ ≤ [28, 16, 20, 12, 16, 24].getD v 12
      rw [e1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; exact Nat.le_refl _

def ex81W (χ : Bool) : LocWitness ex81Q 3 (exΛ χ) :=
  LocWitness.ofEmb (exVPQ_wf 1) ex81Q_wf ex81Emb (exVP χ 1 (Nat.le_refl 1)) (ev := 2) (by decide)
    (Or.inl (by decide)) (by decide)

def ex81K : List Kind := [.fac (.C 14), .fac (.D 8), .fac (.D 10), .fac (.D 6), .fac (.C 8), .fac (.D 12)]
def ex81ρ : List Role := [.uspF 14, .soV 16, .soV 20, .soV 12, .uspF 8, .soV 24]
def ex81R (v : Nat) : Rep := if v = 0 ∨ v = 4 then .F else .V

theorem ex81_facts : FbFacts ex81Q 6 (exLK ex81K) ex81R (exLρ ex81ρ) fbc_rep where
  wf := ex81Q_wf
  bnd := by decide
  kind := by decide
  role := by decide
  sd := by decide
  rep := by decide
  single4 v hv h := by
    exfalso; revert h; revert hv; revert v; decide

theorem ex_lit81_gen {i : Nat} (hmap : N2.Catalogue.SkMap (fbSp i) (exRe (fbSp i)) id id exFl)
    (S : FbShape (exRe (fbSp i)) ex81Q 6 (exLK ex81K) ex81R (exLτ [0, 1, 2, 6, 5, 4])
      (exLτ [0, 1, 5, 4, 3]))
    (hok : ex_locOK (kindAt (exRe (fbSp i)) 6) ((exRe (fbSp i)).nodes.getD 6 dfltNode).residual
      exSpin12 none = true)
    (hpc : 2 * ((exRe (fbSp i)).nodes.getD 6 dfltNode).residual ≤ budget (kindAt (exRe (fbSp i)) 6))
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fbSp i) fs c) : HasHiggsWitness fs c :=
  ex_V_finish S ex81_facts (by decide) rfl rfl rfl ex81W hok hpc hfs hff (realizes_map hmap hR)

theorem ex_lit81 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 81) fs c) : HasHiggsWitness fs c :=
  ex_lit81_gen (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide)
    hfs hff hR

theorem ex_lit82 {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (fbSp 82) fs c) : HasHiggsWitness fs c :=
  ex_lit81_gen (by constructor <;> decide) (by constructor <;> decide) (by decide) (by decide)
    hfs hff hR

/-- **The literals placed here.** -/
def exLitCov : List Nat := [73, 74, 75, 76, 77, 78, 79, 81, 82]

theorem ex_lit_wit {i : Nat} (hi : i ∈ exLitCov) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fbSp i) fs c) :
    HasHiggsWitness fs c := by
  simp only [exLitCov, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ex_lit73 hfs hff hR
  · exact ex_lit74 hfs hff hR
  · exact ex_lit75 hfs hff hR
  · exact ex_lit76 hfs hff hR
  · exact ex_lit77 hfs hff hR
  · exact ex_lit78 hfs hff hR
  · exact ex_lit79 hfs hff hR
  · exact ex_lit81 hfs hff hR
  · exact ex_lit82 hfs hff hR

end N2.HU
