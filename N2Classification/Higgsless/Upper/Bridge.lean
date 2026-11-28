import N2Classification.Higgsless.Upper.BridgeAlg

/-!
# The bridge: orthosymplectic certificates ⇒ `HasHiggsWitness`

A `QModel Γ fs c` says that the orthosymplectic quiver `Γ` (`Witness/Quiver.lean`) is a piece of
the content `(fs, c)`:
* node `v < nV` of `Γ` is the factor `slot v < fs.length` acting through the irrep `w v`
  (`nodeM`: its model has dimension `dim v`, form `Pf Γ v` (`δ` or `J`) and its spanning set
  preserves the form), or it is **virtual** (`slot v = fs.length`): an `SO(1)` leaf, i.e. a
  half-hyper charged at the other end only;
* edge `e` of `Γ` is the hyper `he e` of `c` (injectively), a modelled half-hyper charged exactly
  at the slots of its two ends, with weights `w (eso e)`, `w (esp e)` there.
Several nodes may sit at the same factor (e.g. the spinor and vector copies of a mixed `SO(7)`).

`NodeFlat M Q`: for every factor `a` and spanning element `A`, the sum over the nodes `v` at `a`
of `⟨K_v(A), mom_v(Q)⟩` vanishes, where `K_v(A) = ρ_v(T_A)` (`SO`-type node) or `J ρ_v(T_A)`
(`USp`-type node). This is exactly the content F-term `μ_{a,A}` of the configuration that puts
`Q e` on the hyper `he e` and `0` elsewhere (`mu_cfg`). It holds if every `mom_v` vanishes
(`nodeFlat_of_fflat`: an ordinary `Witness`), and in the projected forms used by `SpinWitness`,
`MixWitness` and `G₂` nodes.

`QModel.cert`: a closed walk of `Γ` with non-zero trace at an F-flat point gives a `HiggsCert`.
The invariant is the closed-walk trace of the content configuration read through `M`:
natural (`wtrace_map`), local (it reads only valid coordinates of the hypers `he e`), invariant
(`ρ(T_{a,A})` acts on `Q e` as `Q e ↦ (1 + εX)Q(1 + εY)ᵀ` with `X, Y` in `so`/`sp` of the node
forms, so `wtrace_gauge` applies), homogeneous of degree `length + 1` (`wtrace_smul`).
-/

namespace N2.HU
open N2.HW Semisimple

/-- Default hyper. -/
def dH : SHyper := ⟨[], false⟩
/-- The `n`-th hyper. -/
abbrev hy (c : List SHyper) (n : Nat) : SHyper := c.getD n dH

/-- Model of a node: the irrep `w` at the factor `s`, trivial when virtual. -/
def nodeM (fs : List Factor) (s : Nat) (w : List Nat) : IrrepModel :=
  if s < fs.length then (irrepOf (fs.getD s .G2) w).getD trivM else trivM

/-- **A quiver `Γ` sitting inside the content `(fs, c)`.** -/
structure QModel (Γ : OSQ) (fs : List Factor) (c : List SHyper) where
  nV : Nat
  slot : Nat → Nat
  w : Nat → List Nat
  he : Nat → Nat
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < nV ∧ Γ.esp e < nV
  slot_le : ∀ v < nV, slot v ≤ fs.length
  virt : ∀ v < nV, slot v = fs.length → Γ.dim v = 1
  he_lt : ∀ e < Γ.ne, he e < c.length
  he_inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, he e = he e' → e = e'
  ends : ∀ e < Γ.ne, slot (Γ.eso e) ≠ slot (Γ.esp e)
  modl : ∀ e < Γ.ne, Modelled fs (hy c (he e))
  w_so : ∀ e < Γ.ne, slot (Γ.eso e) < fs.length →
    wAt (hy c (he e)) (slot (Γ.eso e)) = w (Γ.eso e)
  w_sp : ∀ e < Γ.ne, slot (Γ.esp e) < fs.length →
    wAt (hy c (he e)) (slot (Γ.esp e)) = w (Γ.esp e)
  triv : ∀ e < Γ.ne, ∀ b < fs.length, b ≠ slot (Γ.eso e) → b ≠ slot (Γ.esp e) →
    TrivAt (gaugeOf fs) (hy c (he e)) b
  ndim : ∀ v < nV, (nodeM fs (slot v) (w v)).d = Γ.dim v
  nform : ∀ v < nV, MEq (Γ.dim v) (Γ.dim v) (nodeM fs (slot v) (w v)).form (Pf Γ v)
  npres : ∀ v < nV, slot v < fs.length → ∀ A < ng (fs.getD (slot v) .G2),
    MEq (Γ.dim v) (Γ.dim v)
      (madd (mmul (Γ.dim v) (tp ((nodeM fs (slot v) (w v)).gen A)) (Pf Γ v))
        (mmul (Γ.dim v) (Pf Γ v) ((nodeM fs (slot v) (w v)).gen A))) (fun _ _ => 0)


namespace QModel
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel Γ fs c)

/-- The pairing matrix of node `v` for the spanning element `A`. -/
def Kn (v A : Nat) : Mat GI :=
  if Γ.so v then (nodeM fs (M.slot v) (M.w v)).gen A
  else mmul (Γ.dim v) Jm ((nodeM fs (M.slot v) (M.w v)).gen A)

/-- **Node-level F-flatness** (the content F-terms of the configuration `Q`, see `mu_cfg`). -/
def NodeFlat (Q : Config GI) : Prop :=
  ∀ a < fs.length, ∀ A < ng (fs.getD a .G2),
    fsum M.nV (fun v => if M.slot v = a then fro (Γ.dim v) (M.Kn v A) (mom Γ Q v) else 0) = 0

/-! ### The slots of a hyper -/

theorem trivM_of_zero (f : Factor) {w : List Nat} (h : w.all (· == 0) = true) :
    irrepOf f w = some trivM := by
  unfold irrepOf; rw [if_pos h]

theorem replicate_all (n : Nat) : (List.replicate n 0).all (· == 0) = true := by
  simp [List.all_eq_true]

theorem mdl_triv {h : SHyper} {b : Nat} (hb : TrivAt (gaugeOf fs) h b) : mdl fs h b = trivM := by
  unfold mdl hmod
  unfold TrivAt at hb
  rw [hb]
  unfold SimpleData.zeroW
  rw [trivM_of_zero _ (replicate_all _)]
  rfl

theorem mdl_out {h : SHyper} (hl : h.ws.length = fs.length) : mdl fs h fs.length = trivM := by
  have e : wAt h fs.length = [] := by
    unfold wAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  unfold mdl hmod
  rw [e, trivM_of_zero _ (by rfl)]
  rfl

theorem hlen {e : Nat} (he : e < Γ.ne) : (hy c (M.he e)).ws.length = fs.length := by
  have := (M.modl e he).1.1
  simpa [gaugeOf] using this

theorem mdl_so {e : Nat} (he : e < Γ.ne) :
    mdl fs (hy c (M.he e)) (M.slot (Γ.eso e)) = nodeM fs (M.slot (Γ.eso e)) (M.w (Γ.eso e)) := by
  unfold nodeM
  by_cases hs : M.slot (Γ.eso e) < fs.length
  · rw [if_pos hs]; unfold mdl hmod; rw [M.w_so e he hs]
  · have : M.slot (Γ.eso e) = fs.length := by
      have := M.slot_le _ (M.bnd e he).1; omega
    rw [if_neg hs, this, QModel.mdl_out (M.hlen he)]

theorem mdl_sp {e : Nat} (he : e < Γ.ne) :
    mdl fs (hy c (M.he e)) (M.slot (Γ.esp e)) = nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e)) := by
  unfold nodeM
  by_cases hs : M.slot (Γ.esp e) < fs.length
  · rw [if_pos hs]; unfold mdl hmod; rw [M.w_sp e he hs]
  · have : M.slot (Γ.esp e) = fs.length := by
      have := M.slot_le _ (M.bnd e he).2; omega
    rw [if_neg hs, this, QModel.mdl_out (M.hlen he)]

theorem hd_other {e : Nat} (he : e < Γ.ne) {b : Nat} (hb : b < fs.length)
    (h1 : b ≠ M.slot (Γ.eso e)) (h2 : b ≠ M.slot (Γ.esp e)) : hd fs (hy c (M.he e)) b = 1 := by
  unfold hd; rw [mdl_triv (M.triv e he b hb h1 h2)]; rfl

theorem bd_so {e : Nat} (he : e < Γ.ne) :
    bd (hd fs (hy c (M.he e))) (M.slot (Γ.eso e)) fs.length = Γ.dim (Γ.eso e) := by
  unfold bd
  by_cases hs : M.slot (Γ.eso e) < fs.length
  · rw [if_pos hs]; unfold hd; rw [M.mdl_so he, M.ndim _ (M.bnd e he).1]
  · rw [if_neg hs, M.virt _ (M.bnd e he).1 (by have := M.slot_le _ (M.bnd e he).1; omega)]

theorem bd_sp {e : Nat} (he : e < Γ.ne) :
    bd (hd fs (hy c (M.he e))) (M.slot (Γ.esp e)) fs.length = Γ.dim (Γ.esp e) := by
  unfold bd
  by_cases hs : M.slot (Γ.esp e) < fs.length
  · rw [if_pos hs]; unfold hd; rw [M.mdl_sp he, M.ndim _ (M.bnd e he).2]
  · rw [if_neg hs, M.virt _ (M.bnd e he).2 (by have := M.slot_le _ (M.bnd e he).2; omega)]

/-- The two-slot sum over the multi-indices of the hyper of edge `e`. -/
theorem tsum_edge {S : Type} [Lean.Grind.CommRing S] {e : Nat} (he : e < Γ.ne)
    (f : (Nat → Nat) → S) :
    tsum fs.length (hd fs (hy c (M.he e))) f =
      fsum (Γ.dim (Γ.eso e)) fun i => fsum (Γ.dim (Γ.esp e)) fun j =>
        f (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) := by
  rw [tsum_two _ (M.ends e he) _ f (fun b hb h1 h2 => M.hd_other he hb h1 h2), M.bd_so he,
    M.bd_sp he]

/-- The form of the hyper of edge `e` on two-slot indices. -/
theorem hform_edge {e : Nat} (he : e < Γ.ne) {i i' j j' : Nat}
    (hi : i < Γ.dim (Γ.eso e)) (hi' : i' < Γ.dim (Γ.eso e))
    (hj : j < Γ.dim (Γ.esp e)) (hj' : j' < Γ.dim (Γ.esp e)) :
    hform fs (hy c (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j)
      (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j') =
      Pf Γ (Γ.eso e) i i' * Pf Γ (Γ.esp e) j j' := by
  have h12 := M.ends e he
  unfold hform
  rw [gprod_two _ h12 _ (fun b hb h1 h2 => by
    rw [mdl_triv (M.triv e he b hb h1 h2)]
    simp [k2, upd, h1, h2, zidx, trivM])]
  have e1 : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j (M.slot (Γ.eso e)) = i := by
    simp [k2, upd, h12]
  have e1' : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j' (M.slot (Γ.eso e)) = i' := by
    simp [k2, upd, h12]
  have e2 : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j (M.slot (Γ.esp e)) = j := by
    simp [k2, upd]
  have e2' : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j' (M.slot (Γ.esp e)) = j' := by
    simp [k2, upd]
  rw [e1, e1', e2, e2', M.mdl_so he, M.mdl_sp he]
  have hv1 := (M.bnd e he).1
  have hv2 := (M.bnd e he).2
  congr 1
  · by_cases hs : M.slot (Γ.eso e) < fs.length
    · rw [if_pos hs]; exact M.nform _ hv1 i hi i' hi'
    · rw [if_neg hs]
      have hd1 := M.virt _ hv1 (by have := M.slot_le _ hv1; omega)
      have : i = 0 := by omega
      have : i' = 0 := by omega
      subst_vars
      have hso := (M.wf.edge_types e he).1
      simp [Pf, hso, one]
  · by_cases hs : M.slot (Γ.esp e) < fs.length
    · rw [if_pos hs]; exact M.nform _ hv2 j hj j' hj'
    · exfalso
      have hd2 := M.virt _ hv2 (by have := M.slot_le _ hv2; omega)
      have := M.wf.usp_even _ (M.wf.edge_types e he).2
      omega

end QModel

end N2.HU
