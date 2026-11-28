import N2Classification.Higgsless.Residual
import N2Classification.Higgsless.Single
import N2Classification.Higgsless.Cover.ADEDt0

/-!
# The complete flavor-free residual test at fixed rank (`arm_`)

`resOK` (`Residual.lean`) only constrains residuals `≤ budget / 2` (the Phase 1 tables list the
irreps of index `≤ target / 2`).  The Phase 1 *certificates* list every irrep that fits in a
conformal theory, in particular every pseudoreal irrep of index `≤ target` (`arm_cert_adm`).
So at a factor of rank `≤ 10` (`armFFData`: `SU(2)`, `SU(4)`, `SO(5) … SO(21)`, `USp(4) … USp(20)`,
`SO(8) … SO(20)`, `G₂`) the flavor-free local matter has total index a sum of distinct
pseudoreal certificate indices, for every residual: `armFF` (`arm_ff_res`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

theorem arm_wt_pr {g : SimpleData} {w : List Nat} (h : g.pseudoreal w = true) :
    g.wt w = g.ind w := by
  unfold SimpleData.wt; rw [if_pos h]

/-- **A certificate lists every pseudoreal irrep of index `≤ target`.** -/
theorem arm_cert_adm {g : SimpleData} {C : Certificate} (hC : C.check g = true) {w : List Nat}
    (hlen : w.length = g.rank) (hne : w ≠ g.zeroW) (hpr : g.pseudoreal w = true)
    (hle : g.ind w ≤ g.target) : w ∈ C.adm := by
  have hS := Certificate.checkSpec_of_check g C hC
  simp only [Certificate.checkSpec, Certificate.checkCore, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hcut⟩, hbox⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hS
  have hwt : g.wt w = g.ind w := arm_wt_pr hpr
  rcases box_or_cut w C.K (by rw [hlen, hK]) with hb | ⟨e, he, hew⟩
  · have := hbox w (mem_box hb)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true,
      List.contains_iff_mem] at this
    rcases this with ((h | h) | h) | ⟨⟨⟨_, h1⟩, _⟩, _⟩
    · exact absurd h hne
    · omega
    · omega
    · rwa [canon_self hpr] at h1
  · have h1 := hcut e he
    have h2 := g.ind_mono hew
    try simp only [decide_eq_true_eq] at h1
    omega

/-- The pseudoreal indices of a certificate (from its literal weights). -/
def armPrI (g : SimpleData) (C : Certificate) : List Nat :=
  ((C.adm.zip C.Wl).filter fun p => g.pseudoreal p.1).map (·.2)

theorem arm_prI_eq {g : SimpleData} {C : Certificate} (hC : C.check g = true) :
    armPrI g C = (C.adm.filter g.pseudoreal).map g.ind := by
  have hW : C.Wl = C.adm.map g.wt := by
    simp only [Certificate.check, Bool.and_eq_true, beq_iff_eq] at hC
    exact hC.1.2
  unfold armPrI
  rw [hW]
  generalize C.adm = l
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    by_cases hp : g.pseudoreal w = true
    · simp only [hp, if_true, List.map_cons, ih, arm_wt_pr hp]
    · simp only [hp, Bool.false_eq_true, if_false, ih]

/-- The factors of rank `≤ 10` and their certificates. -/
def armFFData : List (Factor × Certificate) :=
  [(.A 1, certA1), (.A 3, certA3), (.G2, certG2),
   (.B 2, certB2), (.B 3, certB3), (.B 4, certB4), (.B 5, certB5), (.B 6, certB6),
   (.B 7, certB7), (.B 8, certB8), (.B 9, certB9), (.B 10, certB10),
   (.C 2, certC2), (.C 3, certC3), (.C 4, certC4), (.C 5, certC5), (.C 6, certC6),
   (.C 7, certC7), (.C 8, certC8), (.C 9, certC9), (.C 10, certC10),
   (.D 4, certD4), (.D 5, certD5), (.D 6, certD6), (.D 7, certD7), (.D 8, certD8),
   (.D 9, certD9), (.D 10, certD10)]

theorem armFFData_ok : ∀ p ∈ armFFData, p.2.check p.1.data = true := by
  intro p hp
  simp only [armFFData, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := certA1_check; rw [A1lit_eq] at h; exact h
  · have h := certA3_check; rw [A3lit_eq] at h; exact h
  · exact certG2_check
  · have h := certB2_check; rw [B2lit_eq] at h; exact h
  · have h := certB3_check; rw [B3lit_eq] at h; exact h
  · have h := certB4_check; rw [B4lit_eq] at h; exact h
  · have h := certB5_check; rw [B5lit_eq] at h; exact h
  · have h := certB6_check; rw [B6lit_eq] at h; exact h
  · have h := certB7_check; rw [B7lit_eq] at h; exact h
  · have h := certB8_check; rw [B8lit_eq] at h; exact h
  · have h := certB9_check; rw [B9lit_eq] at h; exact h
  · have h := certB10_check; rw [B10lit_eq] at h; exact h
  · have h := certC2_check; rw [C2lit_eq] at h; exact h
  · have h := certC3_check; rw [C3lit_eq] at h; exact h
  · have h := certC4_check; rw [C4lit_eq] at h; exact h
  · have h := certC5_check; rw [C5lit_eq] at h; exact h
  · have h := certC6_check; rw [C6lit_eq] at h; exact h
  · have h := certC7_check; rw [C7lit_eq] at h; exact h
  · have h := certC8_check; rw [C8lit_eq] at h; exact h
  · have h := certC9_check; rw [C9lit_eq] at h; exact h
  · have h := certC10_check; rw [C10lit_eq] at h; exact h
  · have h := certD4_check; rw [D4lit_eq] at h; exact h
  · have h := certD5_check; rw [D5lit_eq] at h; exact h
  · have h := certD6_check; rw [D6lit_eq] at h; exact h
  · have h := certD7_check; rw [D7lit_eq] at h; exact h
  · have h := certD8_check; rw [D8lit_eq] at h; exact h
  · have h := certD9_check; rw [D9lit_eq] at h; exact h
  · have h := certD10_check; rw [D10lit_eq] at h; exact h

/-- The literal table `(factor, target, pseudoreal indices)` (checked by `arm_PI_eq`). -/
def armPI : List (Factor × Nat × List Nat) :=
  armFFData.map fun p => (p.1, p.2.T, armPrI p.1.data p.2)

/-- The table `armPI` as a literal (so the kernel computes the pseudoreal flags once). -/
def armPIL : List (Factor × Nat × List Nat) :=
  [(N2.Semisimple.Factor.A 1, 48, [6]),
   (N2.Semisimple.Factor.A 3, 11520, []),
   (N2.Semisimple.Factor.G2, 80640, []),
   (N2.Semisimple.Factor.B 2, 2880, [240, 2880]),
   (N2.Semisimple.Factor.B 3, 1209600, []),
   (N2.Semisimple.Factor.B 4, 14631321600, []),
   (N2.Semisimple.Factor.B 5, 10429206036480000, [2317601341440000]),
   (N2.Semisimple.Factor.B 6, 721587587962739097600000, [262395486531905126400000]),
   (N2.Semisimple.Factor.B 7, 7148496917013782250022502400000000, []),
   (N2.Semisimple.Factor.B 8, 13970497160246249192834505037263667200000000000, []),
   (N2.Semisimple.Factor.B 9, 7081010540914405427937779994638995359605414952960000000000000, []),
   (N2.Semisimple.Factor.B 10, 1182272876023277350646287389800711701237040175189727159674470400000000000000000, []),
   (N2.Semisimple.Factor.C 2, 1440, [120, 1440]),
   (N2.Semisimple.Factor.C 3, 483840, [151200, 30240]),
   (N2.Semisimple.Factor.C 4, 5225472000, [3657830400, 261273600]),
   (N2.Semisimple.Factor.C 5, 3476402012160000, [144850083840000]),
   (N2.Semisimple.Factor.C 6, 229596050715416985600000, [8199858954122035200000]),
   (N2.Semisimple.Factor.C 7, 2199537512927317615391539200000000, [68735547278978675480985600000000]),
   (N2.Semisimple.Factor.C 8,
    4191149148073874757850351511179100160000000000,
    [116420809668718743273620875310530560000000000]),
   (N2.Semisimple.Factor.C 9,
    2082650159092472184687582351364410399883945574400000000000000,
    [52066253977311804617189558784110259997098639360000000000000]),
   (N2.Semisimple.Factor.C 10,
    342236885164632917292346349679153387200195840186499967274188800000000000000000,
    [7778111026468929938462417038162576981822632731511362892595200000000000000000]),
   (N2.Semisimple.Factor.D 4, 11612160, []),
   (N2.Semisimple.Factor.D 5, 501645312000, []),
   (N2.Semisimple.Factor.D 6, 1668672965836800000, [333734593167360000, 333734593167360000]),
   (N2.Semisimple.Factor.D 7, 661236626060400918528000000, []),
   (N2.Semisimple.Factor.D 8, 44342676260614723126293430272000000000, []),
   (N2.Semisimple.Factor.D 9, 675948534601354520946104691722965273804800000000000, []),
   (N2.Semisimple.Factor.D 10, 3023008358925905225517719534652468983639544680153088000000000000000, [])]

set_option maxRecDepth 100000 in
theorem armPIL_eq : armPIL = armPI := by decide +kernel

/-- **The complete residual test**: the residual `r` of a node of kind `k` realised by a factor
of rank `≤ 10` is `budget`-proportional to a sum of distinct pseudoreal indices. -/
def armFFf (k : Kind) (f : Factor) (r : Nat) : Bool :=
  match armPIL.find? (·.1 == f) with
  | none => true
  | some p => (subSums p.2.2).any fun x => budget k * x == r * p.2.1

def armFF (k : Kind) (r : Nat) : Bool := (kindFacs k).any fun f => armFFf k f r

theorem arm_PI_find {f : Factor} {p : Factor × Nat × List Nat} (h : armPI.find? (·.1 == f) = some p) :
    ∃ C : Certificate, C.check f.data = true ∧ p.2.1 = f.data.target ∧
      p.2.2 = (C.adm.filter f.data.pseudoreal).map f.data.ind := by
  have hm := List.mem_of_find?_eq_some h
  have he := List.find?_some h
  simp only [beq_iff_eq] at he
  unfold armPI at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  simp only at he
  subst he
  have hc := armFFData_ok q hq
  refine ⟨q.2, hc, ?_, arm_prI_eq hc⟩
  simp only [Certificate.check, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.2

/-- The flavor-free local sum at a factor with a certificate. -/
theorem arm_local_sum {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {a : Nat} (ha : a < fs.length)
    {C : Certificate} (hC : C.check (fs.getD a .G2).data = true) {L : List SHyper}
    (hL : ∀ h ∈ L, Valid (gaugeOf fs) h ∧ LocalAt (gaugeOf fs) h a) (hh : ∀ h ∈ L, h.half = true)
    (hnd : L.Nodup)
    (hle : lsum (L.map (contribAt (gaugeOf fs) a)) ≤ (fs.getD a .G2).data.target) :
    lsum (L.map (contribAt (gaugeOf fs) a)) ∈
      subSums ((C.adm.filter (fs.getD a .G2).data.pseudoreal).map (fs.getD a .G2).data.ind) := by
  have hfac : fac (gaugeOf fs) a = (fs.getD a .G2).data := fac_gaugeOf fs ha
  generalize fs.getD a .G2 = f at hC hle hfac
  have hent : ∀ h ∈ L, contribAt (gaugeOf fs) a h = f.data.ind (wAt h a) ∧
      wAt h a ∈ C.adm.filter f.data.pseudoreal := by
    intro h hm
    obtain ⟨v, hl⟩ := hL h hm
    have hc := contrib_local_half hfs hl (hh h hm)
    rw [hfac] at hc
    refine ⟨hc, ?_⟩
    have hle' : contribAt (gaugeOf fs) a h ≤ lsum (L.map (contribAt (gaugeOf fs) a)) := by
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hm
      rw [hsplit, List.map_append, lsum_append, List.map_cons]; simp [lsum]; omega
    have hlen : (wAt h a).length = f.data.rank := by
      have := v.2.1 a (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
    have hne : wAt h a ≠ f.data.zeroW := by
      have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
    have hpr : f.data.pseudoreal (wAt h a) = true := by
      obtain ⟨_, hodd⟩ := v.2.2.2 (hh h hm)
      unfold numPseudo at hodd
      rw [ssum_single (j := a) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
        have := hl.2.2 b hb hba
        unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
      revert hodd; cases f.data.pseudoreal (wAt h a) <;> simp
    exact List.mem_filter.mpr ⟨arm_cert_adm hC hlen hne hpr (by rw [← hc]; omega), hpr⟩
  have hW : (L.map fun h => wAt h a).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hne hxy => hne
      (local_eq (hL x hx).1 (hL y hy).1 (hL x hx).2 (hL y hy).2 (by rw [hh x hx, hh y hy]) hxy)) hnd
  have hsum : lsum (L.map (contribAt (gaugeOf fs) a)) =
      lsum ((L.map fun h => wAt h a).map f.data.ind) := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun h hm => (hent h hm).1
  rw [hsum]
  exact sub_sum f.data.ind (C.adm.filter f.data.pseudoreal) _ hW (fun y hy => by
    obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hy; exact (hent h hm).2)

/-- **Every node of a flavor-free realisation passes the complete residual test.** -/
theorem arm_ff_res {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes s fs c) (hff : FlavorFree fs c) (hb : budgetOK s = true) :
    ∀ i < s.nodes.length, armFF (kindAt s i) (s.nodes.getD i dfltNode).residual = true := by
  classical
  obtain ⟨φ, ψ, hperm, hK, _, R, Lc, _, _, hc, hLc, hres⟩ := hR
  intro i hi
  have hmemφ : φ i ∈ nodeFacs s φ ψ i := by unfold nodeFacs; split <;> simp
  have hKi := hK i hi (φ i) hmemφ
  have hres_i := hres i hi (φ i) hmemφ
  have hbud := budget_pos_of hKi
  have ha : φ i < fs.length := by
    have : φ i ∈ facList s φ ψ := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hmemφ⟩
    exact List.mem_range.mp (hperm.mem_iff.mp this)
  unfold armFF
  refine List.any_eq_true.mpr ⟨_, mem_kindFacs hKi, ?_⟩
  unfold armFFf
  split
  · rfl
  rename_i p hp
  rw [armPIL_eq] at hp
  obtain ⟨C, hC, hT, hl⟩ := arm_PI_find hp
  have hrle0 : (s.nodes.getD i dfltNode).residual ≤ budget (kindAt s i) := by
    have := HU.ade_budget_eq hb hi; omega
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres_i hrle0
  have hrle : r ≤ budget (kindAt s i) := hrle0
  let F := contribAt (gaugeOf fs) (φ i)
  let L := Lc.filter fun h => decide (LocalAt (gaugeOf fs) h (φ i))
  have hsplit : lsum (Lc.map F) = lsum (L.map F) := by
    have hp := List.filter_append_perm (fun h => decide (LocalAt (gaugeOf fs) h (φ i))) Lc
    rw [← lsum_perm (hp.map F), List.map_append, lsum_append]
    have : lsum ((Lc.filter fun h => !decide (LocalAt (gaugeOf fs) h (φ i))).map F) = 0 := by
      apply lsum_zero_of
      intro h hm
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hm
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
      obtain ⟨_, a', ha'⟩ := hLc h hm
      have hne : φ i ≠ a' := fun e => hn (e ▸ ha')
      exact contribAt_trivial _ _ _ (ha'.2.2 _ (by rw [len_gaugeOf]; exact ha) hne)
    rw [this, Nat.add_zero]
  rw [hsplit] at hres_i
  have hX : lsum (L.map F) ≤ (fs.getD (φ i) .G2).data.target := by
    have := Nat.mul_le_mul_right ((fs.getD (φ i) .G2).data.target) hrle
    rw [← hres_i] at this
    exact Nat.le_of_mul_le_mul_left this hbud
  have hnd : L.Nodup := by
    have h1 := (hc.nodup_iff).mp hff.2
    exact (List.Nodup.sublist (List.sublist_append_right _ _) h1).sublist List.filter_sublist
  have hmemc : ∀ h ∈ L, h ∈ c := fun h hm =>
    hc.mem_iff.mpr (List.mem_append_right _ (List.mem_filter.mp hm).1)
  have hS := arm_local_sum hfs ha hC (L := L)
    (fun h hm => ⟨(hLc h (List.mem_filter.mp hm).1).1, by
      simpa using (List.mem_filter.mp hm).2⟩)
    (fun h hm => hff.1 h (hmemc h hm)) hnd hX
  rw [← hl] at hS
  refine List.any_eq_true.mpr ⟨_, hS, ?_⟩
  rw [beq_iff_eq, hres_i, hT]

end Higgsless
end N2
