import N2Classification.Higgsless.Edges
import N2Classification.Families.Prelim
import N2Classification.Semisimple.Bounds
import N2Classification.Semisimple.SUFinal

/-!
# Flavor-free local fills

At a node of a realisation, the node-local hypers fill the residual budget exactly:
`budget · ∑ contrib = residual · target`. If the content is flavor-free, these are distinct
half-hypers in pseudoreal irreps, each contributing its index. For a factor with a Phase 1
table (`tabOf f = some t`, fixed rank) and a residual at most half the budget, every such irrep
is a table entry with `pr = true`, so the total is a **sum of distinct pseudoreal table
indices** (`subSums`). `resOK k r` is the resulting Boolean test (`true` when no table applies:
large rank or large residual), and `ff_res` proves it for every node of a flavor-free
realisation.
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-- All sums of sub-lists. -/
def subSums : List Nat → List Nat
  | [] => [0]
  | x :: xs => subSums xs ++ (subSums xs).map (x + ·)

theorem sub_sum {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (m l : List α), l.Nodup → (∀ y ∈ l, y ∈ m) → lsum (l.map f) ∈ subSums (m.map f)
  | [], l, _, hl => by
    cases l with
    | nil => simp [subSums, lsum]
    | cons y _ => exact absurd (hl y (List.mem_cons_self ..)) (by simp)
  | x :: xs, l, hnd, hl => by
    simp only [List.map_cons, subSums, List.mem_append, List.mem_map]
    by_cases hx : x ∈ l
    · right
      have hp := List.perm_cons_erase hx
      refine ⟨lsum ((l.erase x).map f), sub_sum f xs (l.erase x) (hnd.sublist (List.erase_sublist ..))
        (fun y hy => ?_), ?_⟩
      · have ⟨hyx, hyl⟩ := (List.Nodup.mem_erase_iff hnd).mp hy
        rcases List.mem_cons.mp (hl y hyl) with h | h
        · exact absurd h hyx
        · exact h
      · rw [lsum_perm (hp.map f)]; rfl
    · left
      refine sub_sum f xs l hnd fun y hy => ?_
      rcases List.mem_cons.mp (hl y hy) with h | h
      · subst h; exact absurd hy hx
      · exact h

/-- The pseudoreal indices of a table. -/
def prInds (t : Tab) : List Nat := (t.ents.filter (·.pr)).map (·.ind)

/-- The residual `r` of a node of kind `k` realised by the factor `f` admits a flavor-free
fill (`true` when the table does not apply). -/
def resOKf (k : Kind) (f : Factor) (r : Nat) : Bool :=
  match tabOf f with
  | none => true
  | some t => !(2 * r ≤ budget k) || (subSums (prInds t)).any fun x => budget k * x == r * t.T

/-- The factors realising a kind (`KindOK`). -/
def kindFacs : Kind → List Factor
  | .fac (.C 2) => [.C 2, .B 2]
  | .fac g => [g]
  | .so4 => [.A 1]

theorem mem_kindFacs {k : Kind} {f : Factor} (h : KindOK k f) : f ∈ kindFacs k := by
  unfold KindOK at h
  cases k with
  | so4 => subst h; simp [kindFacs]
  | fac g =>
    rcases h.2 with rfl | ⟨rfl, rfl⟩
    · unfold kindFacs; split <;> simp_all
    · simp [kindFacs]

/-- **Flavor-free residual test** at a node. -/
def resOK (k : Kind) (r : Nat) : Bool := (kindFacs k).any fun f => resOKf k f r

/-- All nodes pass `resOK`. -/
def resOKB (s : Skeleton) : Bool := s.nodes.all fun n => resOK n.k n.residual

theorem contrib_local_half {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {h : SHyper} {a : Nat}
    (hl : LocalAt (gaugeOf fs) h a) (hh : h.half = true) :
    contribAt (gaugeOf fs) a h = (fac (gaugeOf fs) a).ind (wAt h a) := by
  unfold contribAt mulH
  rw [hh]
  have : dimExcept (gaugeOf fs) h a = 1 := by
    unfold dimExcept
    apply fprod_one
    intro b hb
    split
    · rfl
    · have := hl.2.2 b hb (by assumption)
      unfold TrivAt at this; rw [this]; exact dim_zeroW (hwf_of hfs b hb)
  rw [this]; simp

/-- Two valid local half-hypers at `a` with the same weight at `a` are equal. -/
theorem local_eq {gs : List SimpleData} {h₁ h₂ : SHyper} {a : Nat}
    (v1 : Valid gs h₁) (v2 : Valid gs h₂) (l1 : LocalAt gs h₁ a) (l2 : LocalAt gs h₂ a)
    (hh : h₁.half = h₂.half) (hw : wAt h₁ a = wAt h₂ a) : h₁ = h₂ := by
  obtain ⟨ws₁, b₁⟩ := h₁
  obtain ⟨ws₂, b₂⟩ := h₂
  simp only at hh; subst hh
  have e1 := v1.1; have e2 := v2.1
  simp only at e1 e2
  congr 1
  apply List.ext_getElem (by rw [e1, e2])
  intro i hi1 hi2
  have key : wAt ⟨ws₁, b₁⟩ i = wAt ⟨ws₂, b₁⟩ i := by
    by_cases hia : i = a
    · subst hia; exact hw
    · have t1 := l1.2.2 i (by rw [← e1]; exact hi1) hia
      have t2 := l2.2.2 i (by rw [← e1]; exact hi1) hia
      unfold TrivAt at t1 t2; rw [t1, t2]
  simp only [wAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2, Option.getD_some] at key
  exact key

/-- **The flavor-free local sum at a fixed-rank factor is a sum of distinct pseudoreal table
indices.** -/
theorem local_sum_sub {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {a : Nat} (ha : a < fs.length)
    {t : Tab} (ht : tabOf (fs.getD a .G2) = some t) {L : List SHyper}
    (hL : ∀ h ∈ L, Valid (gaugeOf fs) h ∧ LocalAt (gaugeOf fs) h a) (hh : ∀ h ∈ L, h.half = true)
    (hnd : L.Nodup)
    (h2 : 2 * lsum (L.map (contribAt (gaugeOf fs) a)) ≤ (fs.getD a .G2).data.target) :
    lsum (L.map (contribAt (gaugeOf fs) a)) ∈ subSums (prInds t) := by
  have hfac : fac (gaugeOf fs) a = (fs.getD a .G2).data := fac_gaugeOf fs ha
  generalize fs.getD a .G2 = f at ht h2 hfac
  have hok := tabOf_ok ht
  -- each local hyper: contribution = index of its weight, a pseudoreal table entry
  have hent : ∀ h ∈ L, contribAt (gaugeOf fs) a h = f.data.ind (wAt h a) ∧
      wAt h a ∈ (t.ents.filter (·.pr)).map (·.w) := by
    intro h hm
    obtain ⟨v, hl⟩ := hL h hm
    have hc := contrib_local_half hfs hl (hh h hm)
    rw [hfac] at hc
    refine ⟨hc, ?_⟩
    have hle : contribAt (gaugeOf fs) a h ≤ lsum (L.map (contribAt (gaugeOf fs) a)) := by
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hm
      rw [hsplit, List.map_append, lsum_append, List.map_cons]; simp [lsum]; omega
    have hlen : (wAt h a).length = f.data.rank := by
      have := v.2.1 a (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
    have hne : wAt h a ≠ f.data.zeroW := by
      have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
    obtain ⟨e, he, hew, _, _, _, hp, _⟩ := tab_entry ht hlen hne (by rw [← hc]; omega)
    have hpr : f.data.pseudoreal (wAt h a) = true := by
      obtain ⟨_, hodd⟩ := v.2.2.2 (hh h hm)
      unfold numPseudo at hodd
      rw [ssum_single (j := a) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
        have := hl.2.2 b hb hba
        unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
      revert hodd; cases f.data.pseudoreal (wAt h a) <;> simp
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by rw [← hp]; exact hpr⟩, hew⟩
  -- distinct weights
  have hW : (L.map fun h => wAt h a).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hne hxy => hne
      (local_eq (hL x hx).1 (hL y hy).1 (hL x hx).2 (hL y hy).2 (by rw [hh x hx, hh y hy]) hxy)) hnd
  have hsum : lsum (L.map (contribAt (gaugeOf fs) a)) =
      lsum ((L.map fun h => wAt h a).map f.data.ind) := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun h hm => (hent h hm).1
  rw [hsum]
  have := sub_sum f.data.ind ((t.ents.filter (·.pr)).map (·.w)) _ hW (fun y hy => by
    obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hy; exact (hent h hm).2)
  have hpi : ((t.ents.filter (·.pr)).map (·.w)).map f.data.ind = prInds t := by
    unfold prInds; rw [List.map_map]
    exact List.map_congr_left fun e he => (hok.ents_ok e (List.mem_filter.mp he).1).1
  rwa [hpi] at this

theorem budget_pos_of {k : Kind} {f : Factor} (h : KindOK k f) : 0 < budget k := by
  cases k with
  | so4 => decide
  | fac g => exact h.1

/-- **Every node of a flavor-free realisation passes the residual test.** -/
theorem ff_res {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes s fs c) (hff : FlavorFree fs c) :
    ∀ i < s.nodes.length, resOK (kindAt s i) (s.nodes.getD i dfltNode).residual = true := by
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
  unfold resOK
  refine List.any_eq_true.mpr ⟨_, mem_kindFacs hKi, ?_⟩
  unfold resOKf
  split
  · rfl
  rename_i t ht
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres_i
  rcases Nat.lt_or_ge (budget (kindAt s i)) (2 * r) with h2r | h2r
  · simp [Nat.not_le.mpr h2r]
  simp only [h2r, decide_true, Bool.not_true, Bool.false_or]
  -- the local hypers at `φ i`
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
  have hok := tabOf_ok ht
  have hT : (fs.getD (φ i) .G2).data.target = t.T := hok.T_eq.symm
  have h2X : 2 * lsum (L.map F) ≤ (fs.getD (φ i) .G2).data.target := by
    have e : budget (kindAt s i) * (2 * lsum (L.map F)) =
        (2 * r) * (fs.getD (φ i) .G2).data.target := by
      rw [← Nat.mul_assoc, Nat.mul_comm (budget _) 2, Nat.mul_assoc, hres_i, Nat.mul_assoc]
    have := Nat.mul_le_mul_right ((fs.getD (φ i) .G2).data.target) h2r
    rw [← e] at this
    exact Nat.le_of_mul_le_mul_left this hbud
  have hnd : L.Nodup := by
    have h1 := (hc.nodup_iff).mp hff.2
    exact (List.Nodup.sublist (List.sublist_append_right _ _) h1).sublist List.filter_sublist
  have hmemc : ∀ h ∈ L, h ∈ c := fun h hm =>
    hc.mem_iff.mpr (List.mem_append_right _ (List.mem_filter.mp hm).1)
  have hX := local_sum_sub hfs ha ht (L := L)
    (fun h hm => ⟨(hLc h (List.mem_filter.mp hm).1).1, by
      simpa using (List.mem_filter.mp hm).2⟩)
    (fun h hm => hff.1 h (hmemc h hm)) hnd h2X
  refine List.any_eq_true.mpr ⟨_, hX, ?_⟩
  rw [beq_iff_eq, hres_i, hT]

end Higgsless
end N2
