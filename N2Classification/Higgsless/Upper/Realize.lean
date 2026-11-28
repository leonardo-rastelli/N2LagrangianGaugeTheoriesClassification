import N2Classification.Higgsless.Upper.BridgeCert
import N2Classification.Higgsless.Upper.RoleModel

/-!
# Placing a pattern quiver in a content: `CPat` (content level) and `SkPat` (skeleton level)

**`CPat Γ fs c`** (content level): every node `v < nV` of `Γ` is at the factor `slot v` and acts
through the weight `wt v`, or it is a virtual `SO(1)` leaf (`slot v = fs.length`); every edge `e`
is a half-hyper `hyp e ∈ c` (pairwise distinct), valid, charged exactly at the slots of its ends
with the weights of the nodes; every real node satisfies `RoleModel`. `CPat.toQModel` turns it
into a `QModel`; `CPat.ofWitness` / `CPat.hasWitness` give `HasHiggsWitness`.

**`SkPat`** (skeleton level, `Realize` section below): the same data read off a realisation
`Realizes s fs c`.
-/

namespace N2.HU
open N2.HW Semisimple

theorem getD_idxOf {α : Type} [DecidableEq α] (d : α) :
    ∀ (c : List α) (x : α), x ∈ c → c.getD (c.idxOf x) d = x
  | [], x, h => absurd h (by simp)
  | a :: l, x, h => by
    rw [List.idxOf_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hx : x ∈ l := by simp at h; rcases h with h | h; exact absurd h.symm hax; exact h
      have hb : (a == x) = false := by simp [hax]
      simp only [hb, cond_false, Bool.false_eq_true, if_false]
      have := getD_idxOf d l x hx
      simpa using this

theorem idxOf_lt {α : Type} [DecidableEq α] {c : List α} {x : α} (h : x ∈ c) :
    c.idxOf x < c.length := List.idxOf_lt_length_iff.mpr h

/-- **A pattern quiver `Γ` placed in the content `(fs, c)`.** -/
structure CPat (Γ : OSQ) (fs : List Factor) (c : List SHyper) where
  nV : Nat
  slot : Nat → Nat
  wt : Nat → List Nat
  hyp : Nat → SHyper
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < nV ∧ Γ.esp e < nV
  slot_le : ∀ v < nV, slot v ≤ fs.length
  virt : ∀ v < nV, slot v = fs.length → Γ.dim v = 1 ∧ Γ.so v = true
  mem : ∀ e < Γ.ne, hyp e ∈ c
  inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, hyp e = hyp e' → e = e'
  ends : ∀ e < Γ.ne, slot (Γ.eso e) ≠ slot (Γ.esp e)
  valid : ∀ e < Γ.ne, Valid (gaugeOf fs) (hyp e)
  half : ∀ e < Γ.ne, (hyp e).half = true
  w_so : ∀ e < Γ.ne, slot (Γ.eso e) < fs.length → wAt (hyp e) (slot (Γ.eso e)) = wt (Γ.eso e)
  w_sp : ∀ e < Γ.ne, slot (Γ.esp e) < fs.length → wAt (hyp e) (slot (Γ.esp e)) = wt (Γ.esp e)
  triv : ∀ e < Γ.ne, ∀ b < fs.length, b ≠ slot (Γ.eso e) → b ≠ slot (Γ.esp e) →
    TrivAt (gaugeOf fs) (hyp e) b
  role : ∀ v < nV, slot v < fs.length →
    RoleModel (fs.getD (slot v) .G2) (wt v) (Γ.so v) (Γ.dim v)

namespace CPat
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : CPat Γ fs c)

theorem hy_he {e : Nat} (he : e < Γ.ne) : hy c (c.idxOf (P.hyp e)) = P.hyp e :=
  getD_idxOf dH c _ (P.mem e he)

theorem nodeM_eq {v : Nat} (hv : v < P.nV) (hs : P.slot v < fs.length) {M : IrrepModel}
    (hM : irrepOf (fs.getD (P.slot v) .G2) (P.wt v) = some M) : nodeM fs (P.slot v) (P.wt v) = M := by
  unfold nodeM; rw [if_pos hs, hM]; rfl

theorem nodeM_virt {v : Nat} (hs : ¬ P.slot v < fs.length) : nodeM fs (P.slot v) (P.wt v) = trivM := by
  unfold nodeM; rw [if_neg hs]

theorem sp_real {e : Nat} (he : e < Γ.ne) : P.slot (Γ.esp e) < fs.length := by
  have hv := (P.bnd e he).2
  have h1 := P.slot_le _ hv
  by_cases h : P.slot (Γ.esp e) < fs.length
  · exact h
  · have := (P.virt _ hv (by omega)).2
    have h2 := (P.wf.edge_types e he).2
    rw [this] at h2; exact absurd h2 (by decide)

theorem mdl_at {e : Nat} (he : e < Γ.ne) {v : Nat} (hv : v = Γ.eso e ∨ v = Γ.esp e)
    (hs : P.slot v < fs.length) : mdl fs (P.hyp e) (P.slot v) = nodeM fs (P.slot v) (P.wt v) := by
  unfold mdl hmod nodeM
  rw [if_pos hs]
  rcases hv with rfl | rfl
  · rw [P.w_so e he hs]
  · rw [P.w_sp e he hs]

theorem modelled {e : Nat} (he : e < Γ.ne) : Modelled fs (P.hyp e) := by
  have hv1 := (P.bnd e he).1
  have hv2 := (P.bnd e he).2
  have hsp := P.sp_real he
  refine ⟨P.valid e he, P.half e he, fun b hb => ?_, ?_⟩
  · by_cases h1 : b = P.slot (Γ.eso e)
    · subst h1
      obtain ⟨M, hM, _⟩ := P.role _ hv1 hb
      unfold hmod; rw [P.w_so e he hb, hM]; rfl
    · by_cases h2 : b = P.slot (Γ.esp e)
      · subst h2
        obtain ⟨M, hM, _⟩ := P.role _ hv2 hb
        unfold hmod; rw [P.w_sp e he hb, hM]; rfl
      · have hm := QModel.mdl_triv (P.triv e he b hb h1 h2)
        unfold hmod
        unfold TrivAt at *
        have ht := P.triv e he b hb h1 h2
        unfold TrivAt at ht
        rw [ht, SimpleData.zeroW, QModel.trivM_of_zero _ (QModel.replicate_all _)]; rfl
  · unfold nAsym
    rw [ssum_single hsp (fun b hb hne => ?_)]
    · obtain ⟨M, hM, _, hasym, _⟩ := P.role _ hv2 hsp
      rw [P.mdl_at he (Or.inr rfl) hsp, P.nodeM_eq hv2 hsp hM, hasym,
        (P.wf.edge_types e he).2]; rfl
    · by_cases h1 : b = P.slot (Γ.eso e)
      · subst h1
        obtain ⟨M, hM, _, hasym, _⟩ := P.role _ hv1 hb
        rw [P.mdl_at he (Or.inl rfl) hb, P.nodeM_eq hv1 hb hM, hasym,
          (P.wf.edge_types e he).1]; rfl
      · rw [QModel.mdl_triv (P.triv e he b hb h1 hne)]; rfl

/-- **The `QModel` of a placed pattern.** -/
def toQModel : QModel Γ fs c where
  nV := P.nV
  slot := P.slot
  w := P.wt
  he := fun e => c.idxOf (P.hyp e)
  wf := P.wf
  bnd := P.bnd
  slot_le := P.slot_le
  virt := fun v hv hs => (P.virt v hv hs).1
  he_lt := fun e he => idxOf_lt (P.mem e he)
  he_inj := fun e he e' he' h => by
    have := congrArg (hy c) h
    rw [P.hy_he he, P.hy_he he'] at this
    exact P.inj e he e' he' this
  ends := P.ends
  modl := fun e he => by rw [P.hy_he he]; exact P.modelled he
  w_so := fun e he hs => by rw [P.hy_he he]; exact P.w_so e he hs
  w_sp := fun e he hs => by rw [P.hy_he he]; exact P.w_sp e he hs
  triv := fun e he b hb h1 h2 => by rw [P.hy_he he]; exact P.triv e he b hb h1 h2
  ndim := fun v hv => by
    by_cases hs : P.slot v < fs.length
    · obtain ⟨M, hM, hd, _⟩ := P.role v hv hs
      rw [P.nodeM_eq hv hs hM, hd]
    · rw [P.nodeM_virt hs]
      exact (P.virt v hv (by have := P.slot_le v hv; omega)).1.symm
  nform := fun v hv => by
    by_cases hs : P.slot v < fs.length
    · obtain ⟨M, hM, _, _, hf, _⟩ := P.role v hv hs
      rw [P.nodeM_eq hv hs hM]; exact hf
    · rw [P.nodeM_virt hs]
      obtain ⟨hd, hso⟩ := P.virt v hv (by have := P.slot_le v hv; omega)
      intro r hr t ht
      rw [hd] at hr ht
      have : r = 0 := by omega
      have : t = 0 := by omega
      subst_vars
      simp [trivM, Pf, hso, one]
  npres := fun v hv hs A hA => by
    obtain ⟨M, hM, _, _, _, hp⟩ := P.role v hv hs
    rw [P.nodeM_eq hv hs hM]
    exact hp A hA

include P in
/-- **Witness on a placed pattern ⇒ Higgs witness of the content.** -/
theorem ofWitness (W : Witness GI Γ) : HasHiggsWitness fs c := QModel.ofWitness P.toQModel W

/-- General form, for certificates with projected F-terms (`NodeFlat`). -/
theorem hasWitness (Q : Config GI) (s : Step) (ss : List Step)
    (hin : s.e < Γ.ne ∧ ∀ t ∈ ss, t.e < Γ.ne) (hcl : Closed Γ s ss)
    (hne : wtrace Γ Q s ss ≠ 0) (hflat : P.toQModel.NodeFlat Q) : HasHiggsWitness fs c :=
  QModel.hasWitness P.toQModel Q s ss hin hcl hne hflat

end CPat

end N2.HU
