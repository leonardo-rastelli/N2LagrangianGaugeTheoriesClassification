import N2Classification.Higgsless.Upper.So4.Idx

/-!
# The bridge with `SO(4) = SU(2) × SU(2)` nodes: `QModel4` (`so4_`)

`QModel4 Γ fs c` is `QModel` (`Upper/Bridge.lean`) where a node `v` with `s4 v = true` is an
`SO(4)` node of `Γ` (dimension `4`, `δ`) sitting at the **two** `SU(2)` factors `slot v`,
`slot2 v` of the content: the hyper of an edge `e` with `eso e = v` is a half-hyper `½(2,2,R)`
charged at `slot v`, `slot2 v` (weight `[1]` each) and at `slot (esp e)`.

The content coordinates of such a hyper are `x (i4 b c s p j)` (`p = 2α + β`, the `(2,2)` index);
the quiver reads them through the integral change of basis `C` (`So4/Data.lean`):
`Qx e = C · x` (and `(1+i) · x` on the ordinary edges, so that both kinds scale alike: the
F-flat point is `V Q` resp. `(1+i) Q`, read back as `2i · Q`).
-/

namespace N2.HU
open N2.HW Semisimple

/-- **A quiver with `SO(4)` nodes sitting inside the content `(fs, c)`.** -/
structure QModel4 (Γ : OSQ) (fs : List Factor) (c : List SHyper) where
  nV : Nat
  slot : Nat → Nat
  slot2 : Nat → Nat
  s4 : Nat → Bool
  w : Nat → List Nat
  he : Nat → Nat
  wf : Γ.WF
  bnd : ∀ e < Γ.ne, Γ.eso e < nV ∧ Γ.esp e < nV
  slot_le : ∀ v < nV, slot v ≤ fs.length
  virt : ∀ v < nV, slot v = fs.length → Γ.dim v = 1
  s4_ok : ∀ v < nV, s4 v = true → Γ.so v = true ∧ Γ.dim v = 4 ∧ slot v < fs.length ∧
    slot2 v < fs.length ∧ slot v ≠ slot2 v ∧ fs.getD (slot v) .G2 = .A 1 ∧
    fs.getD (slot2 v) .G2 = .A 1
  he_lt : ∀ e < Γ.ne, he e < c.length
  he_inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, he e = he e' → e = e'
  ends : ∀ e < Γ.ne, slot (Γ.eso e) ≠ slot (Γ.esp e)
  ends2 : ∀ e < Γ.ne, s4 (Γ.eso e) = true → slot2 (Γ.eso e) ≠ slot (Γ.esp e)
  modl : ∀ e < Γ.ne, Modelled fs (hy c (he e))
  w_so : ∀ e < Γ.ne, s4 (Γ.eso e) = false → slot (Γ.eso e) < fs.length →
    wAt (hy c (he e)) (slot (Γ.eso e)) = w (Γ.eso e)
  w_s4 : ∀ e < Γ.ne, s4 (Γ.eso e) = true →
    wAt (hy c (he e)) (slot (Γ.eso e)) = [1] ∧ wAt (hy c (he e)) (slot2 (Γ.eso e)) = [1]
  w_sp : ∀ e < Γ.ne, slot (Γ.esp e) < fs.length →
    wAt (hy c (he e)) (slot (Γ.esp e)) = w (Γ.esp e)
  triv : ∀ e < Γ.ne, ∀ b < fs.length, b ≠ slot (Γ.eso e) → b ≠ slot (Γ.esp e) →
    (s4 (Γ.eso e) = true → b ≠ slot2 (Γ.eso e)) → TrivAt (gaugeOf fs) (hy c (he e)) b
  ndim : ∀ v < nV, s4 v = false → (nodeM fs (slot v) (w v)).d = Γ.dim v
  nform : ∀ v < nV, s4 v = false →
    MEq (Γ.dim v) (Γ.dim v) (nodeM fs (slot v) (w v)).form (Pf Γ v)
  npres : ∀ v < nV, s4 v = false → slot v < fs.length → ∀ A < ng (fs.getD (slot v) .G2),
    MEq (Γ.dim v) (Γ.dim v)
      (madd (mmul (Γ.dim v) (tp ((nodeM fs (slot v) (w v)).gen A)) (Pf Γ v))
        (mmul (Γ.dim v) (Pf Γ v) ((nodeM fs (slot v) (w v)).gen A))) (fun _ _ => 0)

namespace QModel4
variable {Γ : OSQ} {fs : List Factor} {c : List SHyper} (M : QModel4 Γ fs c)

/-! ### Basic facts -/

theorem sp_n4 {e : Nat} (he : e < Γ.ne) : M.s4 (Γ.esp e) = false := by
  cases h : M.s4 (Γ.esp e)
  · rfl
  · have := (M.s4_ok _ (M.bnd e he).2 h).1
    have h2 := (M.wf.edge_types e he).2
    rw [this] at h2; exact absurd h2 (by decide)

theorem sp_real {e : Nat} (he : e < Γ.ne) : M.slot (Γ.esp e) < fs.length := by
  have h1 := M.slot_le _ (M.bnd e he).2
  by_cases h : M.slot (Γ.esp e) < fs.length
  · exact h
  exfalso
  have hd2 := M.virt _ (M.bnd e he).2 (by omega)
  have := M.wf.usp_even _ (M.wf.edge_types e he).2
  omega

theorem hlen {e : Nat} (he : e < Γ.ne) : (hy c (M.he e)).ws.length = fs.length := by
  have := (M.modl e he).1.1
  simpa [gaugeOf] using this

theorem mdl_so {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) :
    mdl fs (hy c (M.he e)) (M.slot (Γ.eso e)) = nodeM fs (M.slot (Γ.eso e)) (M.w (Γ.eso e)) := by
  unfold nodeM
  by_cases hs : M.slot (Γ.eso e) < fs.length
  · rw [if_pos hs]; unfold mdl hmod; rw [M.w_so e he h4 hs]
  · have : M.slot (Γ.eso e) = fs.length := by
      have := M.slot_le _ (M.bnd e he).1; omega
    rw [if_neg hs, this, QModel.mdl_out (M.hlen he)]

theorem mdl_sp {e : Nat} (he : e < Γ.ne) :
    mdl fs (hy c (M.he e)) (M.slot (Γ.esp e)) = nodeM fs (M.slot (Γ.esp e)) (M.w (Γ.esp e)) := by
  unfold nodeM
  rw [if_pos (M.sp_real he)]; unfold mdl hmod; rw [M.w_sp e he (M.sp_real he)]

theorem mdl_b {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    mdl fs (hy c (M.he e)) (M.slot (Γ.eso e)) = a1M := by
  have hok := M.s4_ok _ (M.bnd e he).1 h4
  unfold mdl hmod; rw [(M.w_s4 e he h4).1, hok.2.2.2.2.2.1]; rfl

theorem mdl_c {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    mdl fs (hy c (M.he e)) (M.slot2 (Γ.eso e)) = a1M := by
  have hok := M.s4_ok _ (M.bnd e he).1 h4
  unfold mdl hmod; rw [(M.w_s4 e he h4).2, hok.2.2.2.2.2.2]; rfl

theorem hd_other {e : Nat} (he : e < Γ.ne) {b : Nat} (hb : b < fs.length)
    (h1 : b ≠ M.slot (Γ.eso e)) (h2 : b ≠ M.slot (Γ.esp e))
    (h3 : M.s4 (Γ.eso e) = true → b ≠ M.slot2 (Γ.eso e)) : hd fs (hy c (M.he e)) b = 1 := by
  unfold hd; rw [QModel.mdl_triv (M.triv e he b hb h1 h2 h3)]; rfl

theorem hd_so {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) :
    hd fs (hy c (M.he e)) (M.slot (Γ.eso e)) = Γ.dim (Γ.eso e) := by
  unfold hd; rw [M.mdl_so he h4, M.ndim _ (M.bnd e he).1 h4]
theorem hd_sp {e : Nat} (he : e < Γ.ne) :
    hd fs (hy c (M.he e)) (M.slot (Γ.esp e)) = Γ.dim (Γ.esp e) := by
  unfold hd; rw [M.mdl_sp he, M.ndim _ (M.bnd e he).2 (M.sp_n4 he)]
theorem hd_b {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    hd fs (hy c (M.he e)) (M.slot (Γ.eso e)) = 2 := by
  unfold hd; rw [M.mdl_b he h4]; rfl
theorem hd_c {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    hd fs (hy c (M.he e)) (M.slot2 (Γ.eso e)) = 2 := by
  unfold hd; rw [M.mdl_c he h4]; rfl

theorem bd_so {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) :
    bd (hd fs (hy c (M.he e))) (M.slot (Γ.eso e)) fs.length = Γ.dim (Γ.eso e) := by
  unfold bd
  by_cases hs : M.slot (Γ.eso e) < fs.length
  · rw [if_pos hs, M.hd_so he h4]
  · rw [if_neg hs, M.virt _ (M.bnd e he).1 (by have := M.slot_le _ (M.bnd e he).1; omega)]

theorem bd_sp {e : Nat} (he : e < Γ.ne) :
    bd (hd fs (hy c (M.he e))) (M.slot (Γ.esp e)) fs.length = Γ.dim (Γ.esp e) := by
  unfold bd; rw [if_pos (M.sp_real he), M.hd_sp he]

/-! ### Ordinary edges (two slots) -/

theorem tsum_edge {S : Type} [Lean.Grind.CommRing S] {e : Nat} (he : e < Γ.ne)
    (h4 : M.s4 (Γ.eso e) = false) (f : (Nat → Nat) → S) :
    tsum fs.length (hd fs (hy c (M.he e))) f =
      fsum (Γ.dim (Γ.eso e)) fun i => fsum (Γ.dim (Γ.esp e)) fun j =>
        f (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) := by
  rw [tsum_two _ (M.ends e he) _ f (fun b hb h1 h2 => M.hd_other he hb h1 h2
    (fun h => by rw [h4] at h; exact absurd h (by decide))), M.bd_so he h4, M.bd_sp he]

theorem hform_edge {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) {i i' j j' : Nat}
    (hi : i < Γ.dim (Γ.eso e)) (hi' : i' < Γ.dim (Γ.eso e))
    (hj : j < Γ.dim (Γ.esp e)) (hj' : j' < Γ.dim (Γ.esp e)) :
    hform fs (hy c (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j)
      (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j') =
      Pf Γ (Γ.eso e) i i' * Pf Γ (Γ.esp e) j j' := by
  have h12 := M.ends e he
  have h3 : ∀ b, M.s4 (Γ.eso e) = true → b ≠ M.slot2 (Γ.eso e) :=
    fun _ h => by rw [h4] at h; exact absurd h (by decide)
  unfold hform
  rw [gprod_two _ h12 _ (fun b hb h1 h2 => by
    rw [QModel.mdl_triv (M.triv e he b hb h1 h2 (h3 b))]
    simp [k2, upd, h1, h2, zidx, trivM])]
  have e1 : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j (M.slot (Γ.eso e)) = i := by
    simp [k2, upd, h12]
  have e1' : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j' (M.slot (Γ.eso e)) = i' := by
    simp [k2, upd, h12]
  have e2 : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j (M.slot (Γ.esp e)) = j := by
    simp [k2, upd]
  have e2' : k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i' j' (M.slot (Γ.esp e)) = j' := by
    simp [k2, upd]
  rw [e1, e1', e2, e2', M.mdl_so he h4, M.mdl_sp he]
  have hv1 := (M.bnd e he).1
  have hv2 := (M.bnd e he).2
  congr 1
  · by_cases hs : M.slot (Γ.eso e) < fs.length
    · rw [if_pos hs]; exact M.nform _ hv1 h4 i hi i' hi'
    · rw [if_neg hs]
      have hd1 := M.virt _ hv1 (by have := M.slot_le _ hv1; omega)
      have : i = 0 := by omega
      have : i' = 0 := by omega
      subst_vars
      have hso := (M.wf.edge_types e he).1
      simp [Pf, hso, one]
  · rw [if_pos (M.sp_real he)]; exact M.nform _ hv2 (M.sp_n4 he) j hj j' hj'

theorem valid_k2 {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = false) {i j : Nat}
    (hi : i < Γ.dim (Γ.eso e)) (hj : j < Γ.dim (Γ.esp e)) :
    ValidIdx fs (hy c (M.he e)) (k2 (M.slot (Γ.eso e)) (M.slot (Γ.esp e)) i j) := by
  have h12 := M.ends e he
  have h3 : ∀ b, M.s4 (Γ.eso e) = true → b ≠ M.slot2 (Γ.eso e) :=
    fun _ h => by rw [h4] at h; exact absurd h (by decide)
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases h1 : b = M.slot (Γ.eso e)
    · subst h1; rw [QModel.k2_fst h12, M.hd_so he h4]; exact hi
    · by_cases h2 : b = M.slot (Γ.esp e)
      · subst h2; rw [QModel.k2_snd, M.hd_sp he]; exact hj
      · rw [QModel.k2_other h1 h2, M.hd_other he hb h1 h2 (h3 b)]; omega
  · have := M.sp_real he
    have h2 : b ≠ M.slot (Γ.esp e) := by omega
    by_cases h1 : b = M.slot (Γ.eso e)
    · subst h1; rw [QModel.k2_fst h12]
      have := M.virt _ (M.bnd e he).1 (by have := M.slot_le _ (M.bnd e he).1; omega)
      omega
    · exact QModel.k2_other h1 h2 i j

/-! ### `SO(4)` edges (three slots) -/

/-- The flattened index of an `SO(4)` edge. -/
abbrev j4 (e p j : Nat) : Nat → Nat :=
  i4 (M.slot (Γ.eso e)) (M.slot2 (Γ.eso e)) (M.slot (Γ.esp e)) p j

theorem e4_ne {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) :
    M.slot (Γ.eso e) ≠ M.slot2 (Γ.eso e) ∧ M.slot (Γ.eso e) ≠ M.slot (Γ.esp e) ∧
      M.slot2 (Γ.eso e) ≠ M.slot (Γ.esp e) :=
  ⟨(M.s4_ok _ (M.bnd e he).1 h4).2.2.2.2.1, M.ends e he, M.ends2 e he h4⟩

theorem j4_b {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) (p j : Nat) :
    M.j4 e p j (M.slot (Γ.eso e)) = p / 2 :=
  k3_b (M.e4_ne he h4).1 (M.e4_ne he h4).2.1 _ _ _
theorem j4_c {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) (p j : Nat) :
    M.j4 e p j (M.slot2 (Γ.eso e)) = p % 2 :=
  k3_c (M.e4_ne he h4).2.2 _ _ _
theorem j4_s (e p j : Nat) : M.j4 e p j (M.slot (Γ.esp e)) = j := k3_s _ _ _

theorem tsum_e4 {S : Type} [Lean.Grind.CommRing S] {e : Nat} (he : e < Γ.ne)
    (h4 : M.s4 (Γ.eso e) = true) (f : (Nat → Nat) → S) :
    tsum fs.length (hd fs (hy c (M.he e))) f =
      fsum 4 fun p => fsum (Γ.dim (Γ.esp e)) fun j => f (M.j4 e p j) := by
  obtain ⟨h1, h2, h3⟩ := M.e4_ne he h4
  have hok := M.s4_ok _ (M.bnd e he).1 h4
  rw [tsum_three _ h1 h2 h3 _ f (fun b hb hb1 hb2 hb3 => M.hd_other he hb hb1 hb3 (fun _ => hb2)),
    M.bd_sp he]
  have eb : bd (hd fs (hy c (M.he e))) (M.slot (Γ.eso e)) fs.length = 2 := by
    unfold bd; rw [if_pos hok.2.2.1, M.hd_b he h4]
  have ec : bd (hd fs (hy c (M.he e))) (M.slot2 (Γ.eso e)) fs.length = 2 := by
    unfold bd; rw [if_pos hok.2.2.2.1, M.hd_c he h4]
  rw [eb, ec, fsum22 (fun α β => fsum (Γ.dim (Γ.esp e)) fun j =>
    f (k3 (M.slot (Γ.eso e)) (M.slot2 (Γ.eso e)) (M.slot (Γ.esp e)) α β j))]
  rfl

theorem hform_e4 {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) {p p' j j' : Nat}
    (hj : j < Γ.dim (Γ.esp e)) (hj' : j' < Γ.dim (Γ.esp e)) :
    hform fs (hy c (M.he e)) (M.j4 e p j) (M.j4 e p' j') = so4B p p' * Pf Γ (Γ.esp e) j j' := by
  obtain ⟨h1, h2, h3⟩ := M.e4_ne he h4
  have hok := M.s4_ok _ (M.bnd e he).1 h4
  unfold hform
  rw [gprod_three _ h1 h2 h3 _ (fun b hb hb1 hb2 hb3 => by
    rw [QModel.mdl_triv (M.triv e he b hb hb1 hb3 (fun _ => hb2))]
    simp [i4, k3_other hb1 hb2 hb3, trivM])]
  rw [if_pos hok.2.2.1, if_pos hok.2.2.2.1, if_pos (M.sp_real he), M.j4_b he h4, M.j4_b he h4,
    M.j4_c he h4, M.j4_c he h4, M.j4_s, M.j4_s, M.mdl_b he h4, M.mdl_c he h4, M.mdl_sp he,
    M.nform _ (M.bnd e he).2 (M.sp_n4 he) j hj j' hj']
  unfold so4B; rfl

theorem valid_j4 {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) {p j : Nat}
    (hp : p < 4) (hj : j < Γ.dim (Γ.esp e)) : ValidIdx fs (hy c (M.he e)) (M.j4 e p j) := by
  obtain ⟨h1, h2, h3⟩ := M.e4_ne he h4
  have hok := M.s4_ok _ (M.bnd e he).1 h4
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases hb1 : b = M.slot (Γ.eso e)
    · subst hb1; rw [M.j4_b he h4, M.hd_b he h4]; omega
    · by_cases hb2 : b = M.slot2 (Γ.eso e)
      · subst hb2; rw [M.j4_c he h4, M.hd_c he h4]; omega
      · by_cases hb3 : b = M.slot (Γ.esp e)
        · subst hb3; rw [M.j4_s, M.hd_sp he]; exact hj
        · show k3 _ _ _ _ _ _ b < _
          rw [k3_other hb1 hb2 hb3, M.hd_other he hb hb1 hb3 (fun _ => hb2)]; omega
  · have := M.sp_real he
    exact k3_other (by omega) (by omega) (by omega) _ _ _

theorem upd_j4_b {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) (p j γ : Nat) :
    upd (M.j4 e p j) (M.slot (Γ.eso e)) γ = M.j4 e (2 * γ + p % 2) j := by
  obtain ⟨h1, h2, _⟩ := M.e4_ne he h4
  unfold j4 i4; rw [k3_upd_b h1 h2]
  have e1 : (2 * γ + p % 2) / 2 = γ := by omega
  have e2 : (2 * γ + p % 2) % 2 = p % 2 := by omega
  rw [e1, e2]
theorem upd_j4_c {e : Nat} (he : e < Γ.ne) (h4 : M.s4 (Γ.eso e) = true) (p j : Nat) {γ : Nat}
    (hγ : γ < 2) : upd (M.j4 e p j) (M.slot2 (Γ.eso e)) γ = M.j4 e (2 * (p / 2) + γ) j := by
  obtain ⟨h1, _, h3⟩ := M.e4_ne he h4
  unfold j4 i4; rw [k3_upd_c h1 h3]
  have e1 : (2 * (p / 2) + γ) / 2 = p / 2 := by omega
  have e2 : (2 * (p / 2) + γ) % 2 = γ := by omega
  rw [e1, e2]
theorem upd_j4_s (e p j m : Nat) : upd (M.j4 e p j) (M.slot (Γ.esp e)) m = M.j4 e p m := by
  unfold j4 i4; rw [k3_upd_s]

end QModel4

end N2.HU
