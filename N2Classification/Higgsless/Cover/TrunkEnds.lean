import N2Classification.Higgsless.Cover.TrunkLeaf
import N2Classification.Higgsless.Witness.ExG2
import N2Classification.Higgsless.Witness.Spin5Mix
import N2Classification.Higgsless.Witness.ChainOne
import N2Classification.Higgsless.Witness.ExSpin

/-!
# End witnesses (with leaves) at the `USp(6)` ends of a trunk (`tk_`)

Each `TkEnd eb` is a pattern on `tkX eb` (the end and the adjacent trunk `SO(8)`), so it covers
`trunk ea eb L` for every `ea ∈ {trkE1, trkE4}` and every even `L`, uniform or mixed.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

set_option maxRecDepth 10000

/-! ## End `#26`: `USp(6)+½𝟔[G₂[SU(2)+½𝟐]]` (`ex_wG2E26`, branch `hl-exact`) -/

def tkU26 : Skeleton := usp6Ends.getD 25 ⟨[], []⟩

def tkE26P : LPat (tkX tkU26) ex_wG2E26Q where
  nV := 6
  τ v := ([0, 1, 2, 3, 1, 3] : List Nat).getD v 0
  virt v := ([false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 0, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true, true] : List Bool).getD e true
  ρ v := ([.soV 8, .uspF 3, .g2F, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 0, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem tk_g2gen : ∀ A < 49, ∀ r < 7, ∀ t < 7, ex_g2Gen 0 A r t = g2M.gen A r t := by
  decide +kernel

def tkE26 : TkEnd tkU26 where
  Γ := ex_wG2E26Q
  P := tkE26P
  std := ex_wG2E26Std
  sns := ex_wG2E26SN
  W := ex_wG2E26
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [ex_wG2E26SN, List.mem_singleton] at hsn
    subst hsn
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro i hi
    have : i = 0 := by simp at hi; omega
    subst this
    exact tk_g2gen
  hcov := by decide

/-! ## Mixed `SO(7)` nodes as special nodes -/

/-- Generators of a mixed `SO(7)` node: copy `0` spinor, copy `1` vector. -/
def tkG7 (i k : Nat) : Mat GI := if i = 0 then spin7M.gen k else vecGen 7 k

/-- The special node of a mixed `SO(7)` (spinor copy `a`, vector copy `b`). -/
def tkSN7 (a b : Nat) : SNode := ⟨[a, b], 49, tkG7⟩

theorem tk_mix_sflat {Γ : OSQ} (hwf : Γ.WF) (Q : Config GI) {a b : Nat}
    (hd : Γ.dim a = 8 ∧ Γ.dim b = 7 ∧ Γ.so a = true ∧ Γ.so b = true) (hm : MixF Γ Q a b) :
    ∀ k < 49, (tkSN7 a b).F Γ Q k = 0 := by
  intro A hA
  obtain ⟨hd1, hd2, hso1, hso2⟩ := hd
  unfold SNode.F SNode.pi
  show fsum 2 _ = 0
  rw [fsum_succ, fsum_succ, fsum_zero]
  have c0 : (tkSN7 a b).c 0 = a := rfl
  have c1 : (tkSN7 a b).c 1 = b := rfl
  simp only [c0, c1, hso1, hso2, if_true, hd1, hd2]
  show 0 + tr 8 (mmul 8 (spin7M.gen A) (mom Γ Q a)) + tr 7 (mmul 7 (vecGen 7 A) (mom Γ Q b)) = 0
  rw [QModel.tr_spin7, QModel.tr_vec7 A _ (fun r _ t _ => mom_anti hwf Q hso2 r t) hA]
  by_cases h : A / 7 = A % 7
  · simp only [h, if_true]; grind
  · simp only [h, if_false]
    have hm' := hm (A / 7) (by omega) (A % 7) (by omega)
    have hrt : MEq 8 8 (mmul 8 (Lmat (A / 7)) (Lmat (A % 7))) (Rt (A / 7) (A % 7)) :=
      fun r hr t ht => by rw [Rt_eq _ (by omega) _ (by omega) r hr t ht, if_neg h]
    rw [tr_congr (mmul_congr hrt (MEq.refl 8 8 (mom Γ Q a)))]
    grind

/-! ## End `#6`: `USp(6) –S– SO(7) –S– SU(2)`, `–V– SU(2)+½𝟐` (`s6_wE6`, branch `hl-spin6`) -/

def tkU6 : Skeleton := usp6Ends.getD 5 ⟨[], []⟩

def tkW6 : ExWitness s6_wE6Q s6_wE6Std [tkSN7 1 2] where
  Q := s6_wE6.Q
  s := s6_wE6.s
  ss := s6_wE6.ss
  flat := s6_wE6.flat
  sflat sn hsn := by
    simp only [List.mem_singleton] at hsn; subst hsn
    exact tk_mix_sflat (mkQ_wf _ _ _ (by decide) (by decide)) _ (s6_wE6.dims (1, 2) (List.mem_singleton_self _))
      (s6_wE6.mix (1, 2) (List.mem_singleton_self _))
  inΓ := by decide
  closed := s6_wE6.closed
  ne := s6_wE6.ne

def tkE6P : LPat (tkX tkU6) s6_wE6Q where
  nV := 6
  τ v := ([1, 2, 2, 3, 4, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([1, 2, 3, 0] : List Nat).getD e 0
  fwd e := ([false, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .so7S, .soV 7, .uspF 1, .uspF 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 2, 1, 2, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

theorem tk_spin7gen : ∀ A < 49, ∀ r < 8, ∀ t < 8, tkG7 0 A r t = spin7M.gen A r t := by
  intro A _ r _ t _; rfl
theorem tk_vec7gen : ∀ A < 49, ∀ r < 7, ∀ t < 7, tkG7 1 A r t = (vecM 7).gen A r t := by
  intro A _ r _ t _; rfl

theorem tk_sn7_gen {s : Skeleton} {Γ : OSQ} (P : LPat s Γ) {a b : Nat} (ha : P.ρ a = .so7S) (hb : P.ρ b = .soV 7)
    (hda : Γ.dim a = 8) (hdb : Γ.dim b = 7) :
    ∀ i < (tkSN7 a b).cs.length, match roleM (P.ρ ((tkSN7 a b).c i)) with
      | some M => ∀ A < (tkSN7 a b).ng, ∀ r < Γ.dim ((tkSN7 a b).c i),
          ∀ t < Γ.dim ((tkSN7 a b).c i), (tkSN7 a b).gen i A r t = M.gen A r t
      | none => False := by
  intro i hi
  have : i = 0 ∨ i = 1 := by simp [tkSN7] at hi; omega
  rcases this with rfl | rfl
  · show match roleM (P.ρ a) with | some M => _ | none => False
    rw [ha]; show ∀ A < 49, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
    rw [hda]; exact tk_spin7gen
  · show match roleM (P.ρ b) with | some M => _ | none => False
    rw [hb]; show ∀ A < 49, ∀ r < Γ.dim b, ∀ t < Γ.dim b, _ = _
    rw [hdb]; exact tk_vec7gen

def tkE6 : TkEnd tkU6 where
  Γ := s6_wE6Q
  P := tkE6P
  std := s6_wE6Std
  sns := [tkSN7 1 2]
  W := tkW6
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [List.mem_singleton] at hsn; subst hsn
    exact ⟨by decide, by decide, by decide, by decide, by decide,
      tk_sn7_gen tkE6P rfl rfl rfl rfl⟩
  hcov := by decide

/-! ## End `#7`: `USp(6) –S– SO(7) –V– SU(2)+½𝟐`, `–V– SU(2)+½𝟐` (`s6_wE7`) -/

def tkU7 : Skeleton := usp6Ends.getD 6 ⟨[], []⟩

def tkW7 : ExWitness s6_wE7Q s6_wE7Std [tkSN7 1 2] where
  Q := s6_wE7.Q
  s := s6_wE7.s
  ss := s6_wE7.ss
  flat := s6_wE7.flat
  sflat sn hsn := by
    simp only [List.mem_singleton] at hsn; subst hsn
    exact tk_mix_sflat (mkQ_wf _ _ _ (by decide) (by decide)) _ (s6_wE7.dims (1, 2) (List.mem_singleton_self _))
      (s6_wE7.mix (1, 2) (List.mem_singleton_self _))
  inΓ := by decide
  closed := s6_wE7.closed
  ne := s6_wE7.ne

def tkE7P : LPat (tkX tkU7) s6_wE7Q where
  nV := 7
  τ v := ([1, 2, 2, 3, 4, 3, 4] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([1, 2, 3, 0, 0] : List Nat).getD e 0
  fwd e := ([false, true, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .so7S, .soV 7, .uspF 1, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 1, 2, 0, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE7 : TkEnd tkU7 where
  Γ := s6_wE7Q
  P := tkE7P
  std := s6_wE7Std
  sns := [tkSN7 1 2]
  W := tkW7
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [List.mem_singleton] at hsn; subst hsn
    exact ⟨by decide, by decide, by decide, by decide, by decide,
      tk_sn7_gen tkE7P rfl rfl rfl rfl⟩
  hcov := by decide

/-! ## End `#30`: `USp(6)+½𝟔[SO(7)[SU(2)+½𝟐, SU(2)+½𝟐]]`: `P2` (`wP2`, `ChainOne.lean`) at actual
ranks, with the trunk `SO(8)` as one of the two `SO(1)` legs of the `USp(2)`. -/

def tkU30 : Skeleton := usp6Ends.getD 29 ⟨[], []⟩

/-- `P2` at the ranks of the end `#30` with the adjacent `SO(8)`. -/
def tkP2Q : OSQ := mkQ [false, true, true, true, false, true, false, true] [6, 1, 8, 7, 2, 1, 2, 1]
  [(1, 0), (2, 0), (3, 0), (3, 4), (5, 4), (3, 6), (7, 6)]

theorem tkP2_wf : tkP2Q.WF := mkQ_wf _ _ _ (by decide) (by decide)

def tkP2E : Emb wP2Q tkP2Q where
  φ := id
  ψ := id
  ψ_lt := by decide
  ψ_inj := by decide
  h_so := by decide
  h_sp := by decide
  φ_inj_so := by decide
  φ_inj_sp := by decide
  dim_le := dim_le_of_mkQ (by decide)

def tkP2W : Witness GI tkP2Q := Witness.ofEmb wP2_wf tkP2_wf tkP2E wP2

def tkE30P : LPat (tkX tkU30) tkP2Q where
  nV := 8
  τ v := ([1, 1, 0, 2, 3, 3, 4, 4] : List Nat).getD v 0
  virt v := ([false, true, false, false, false, true, false, true] : List Bool).getD v false
  σ e := ([0, 0, 1, 2, 0, 3, 0] : List Nat).getD e 0
  fwd e := ([true, true, false, true, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 1, .soV 8, .soV 7, .uspF 1, .soV 1, .uspF 1, .soV 1] : List Role).getD v .g2F
  rep v := ([1, 0, 1, 2, 3, 0, 5, 0] : List Nat).getD v 0
  wf := tkP2_wf
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE30 : TkEnd tkU30 where
  Γ := tkP2Q
  P := tkE30P
  std _ := true
  sns := []
  W := tkP2W.toEx
  single := by unfold LPat.Single4; decide
  hsn := fun _ h => absurd h (by simp)
  hcov := fun _ _ _ h => absurd h (by simp)

/-! ## `USp(6)+½𝟔 –V– SO(7)` ends: hand constructions (`scripts/higgsless_trunk/ends_half.py`)

The spinor-side data of the witnesses of the ends `#5` (`s6_wE5`: leaves `r₁, r₂`), `#6` (`s6_wE6`:
`r`, `a`, `c`), `T3` (`wU6P3`: `p`) and `#17` (`s6_wE17`: `a`, `c`, `d`, the `𝟓`-edge moved to the
content basis by a signed permutation) cancel the `spin(7)` moment of the maximal isotropic spinor
edge `q` of a `USp(6)` end.  Here that edge is the vector edge `B = μ[e₀; e₁]` (`BJBᵀ = μ² e₀∧e₁`),
`μ² = 2i` from the mixed `SO(7)` F-term (`μ² = 8i` for `#40`, plain `SO(7)`); the `USp(6)` moment
`BᵀB = μ²(e₀e₀ᵀ + e₁e₁ᵀ)` is cancelled by the leaf `ℓ = iμ e₀` and the trunk `SO(8)` edge
`A = iμ f₀e₁ᵀ` (`AJAᵀ = 0`).  Special nodes use `hl-exact`'s generators (`ExSpin.lean`). -/

theorem tk_spin7m_vec : ∀ A < 49, ∀ r < 7, ∀ t < 7, ex_spin7mGen 0 A r t = (vecM 7).gen A r t := by
  decide +kernel
theorem tk_spin7m_spin : ∀ A < 49, ∀ r < 8, ∀ t < 8, ex_spin7mGen 1 A r t = spin7M.gen A r t := by
  decide +kernel
theorem tk_spin5_vec : ∀ A < 25, ∀ r < 5, ∀ t < 5, ex_spin5Gen 0 A r t = (vecM 5).gen A r t := by
  decide +kernel
theorem tk_spin5_spin : ∀ A < 25, ∀ r < 4, ∀ t < 4,
    ex_spin5Gen 1 A r t = (spinM 5 4 gam5 1 Jm true).gen A r t := by
  decide +kernel

theorem tk_sn7m {s : Skeleton} {Γ : OSQ} (P : LPat s Γ) {std : Nat → Bool} {a b : Nat}
    (ha : P.ρ a = .soV 7) (hb : P.ρ b = .so7S) (hda : Γ.dim a = 7) (hdb : Γ.dim b = 8)
    (h : ([a, b] : List Nat) ≠ [] ∧ [a, b].Nodup ∧ (∀ v ∈ [a, b], v < P.nV) ∧
      (∀ v < P.nV, v ∈ [a, b] ↔ (P.virt v = false ∧ std v = false ∧ P.τ v = P.τ a)) ∧
      (∀ f ∈ kindFacs (kindAt s (P.τ a)), ng f ≤ 49)) :
    P.SnOK std ⟨[a, b], 49, ex_spin7mGen⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl
  · show match roleM (P.ρ a) with | some M => _ | none => False
    rw [ha]; show ∀ A < 49, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
    rw [hda]; exact tk_spin7m_vec
  · show match roleM (P.ρ b) with | some M => _ | none => False
    rw [hb]; show ∀ A < 49, ∀ r < Γ.dim b, ∀ t < Γ.dim b, _ = _
    rw [hdb]; exact tk_spin7m_spin

theorem tk_sn5 {s : Skeleton} {Γ : OSQ} (P : LPat s Γ) {std : Nat → Bool} {a b : Nat}
    (ha : P.ρ a = .soV 5) (hb : P.ρ b = .uspF 2) (hda : Γ.dim a = 5) (hdb : Γ.dim b = 4)
    (h : ([a, b] : List Nat) ≠ [] ∧ [a, b].Nodup ∧ (∀ v ∈ [a, b], v < P.nV) ∧
      (∀ v < P.nV, v ∈ [a, b] ↔ (P.virt v = false ∧ std v = false ∧ P.τ v = P.τ a)) ∧
      (∀ f ∈ kindFacs (kindAt s (P.τ a)), ng f ≤ 25)) :
    P.SnOK std ⟨[a, b], 25, ex_spin5Gen⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl
  · show match roleM (P.ρ a) with | some M => _ | none => False
    rw [ha]; show ∀ A < 25, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
    rw [hda]; exact tk_spin5_vec
  · show match roleM (P.ρ b) with | some M => _ | none => False
    rw [hb]; show ∀ A < 25, ∀ r < Γ.dim b, ∀ t < Γ.dim b, _ = _
    rw [hdb]; exact tk_spin5_spin

/-! ## End `#17` -/

def tkU17 : Skeleton := usp6Ends.getD 16 ⟨[], []⟩

/-- End `#17` with the trunk `SO(8)` (hand construction, `ends_half.py`) -/
def tkW17Q : OSQ := mkQ [false, true, true, true, false, false, true] [6, 7, 8, 5, 4, 2, 1] [(2, 0), (1, 4), (3, 5), (6, 4)]
/-- Ordinary nodes of `tkW17Q`. -/
def tkW17Std (v : Nat) : Bool := ([true, false, false, false, false, true, true] : List Bool).getD v true
/-- Special nodes of `tkW17Q`. -/
def tkW17SN : List SNode := [⟨[1, 2], 49, ex_spin7mGen⟩, ⟨[3, 4], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def tkW17C : Config GI := mkC
  [[[2, 0, 0, 0, 0, 0], [⟨0, 2⟩, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0], [0, ⟨0, 2⟩, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0], [0, 0, ⟨0, 2⟩, 0, 0, 0], [0, 0, 0, 2, 0, 0], [0, 0, 0, ⟨0, -2⟩, 0, 0]],
   [[2, 0, 0, 0], [0, ⟨0, -4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨0, -1⟩], [(-1), 0], [⟨0, -1⟩, 0], [0, 1], [0, 0]],
   [[0, 4, 0, 0]]]
/-- Higgs-branch witness (invariant value `128`). -/
def tkW17 : ExWitness tkW17Q tkW17Std tkW17SN where
  Q := tkW17C
  s := ⟨1, true⟩
  ss := [⟨1, false⟩, ⟨1, true⟩, ⟨1, false⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def tkE17P : LPat (tkX tkU17) tkW17Q where
  nV := 7
  τ v := ([1, 2, 2, 3, 3, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([1, 2, 3, 0] : List Nat).getD e 0
  fwd e := ([false, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 7, .so7S, .soV 5, .uspF 2, .uspF 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 1, 0, 2, 1, 2, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE17 : TkEnd tkU17 where
  Γ := tkW17Q
  P := tkE17P
  std := tkW17Std
  sns := tkW17SN
  W := tkW17
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [tkW17SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
    rcases hsn with rfl | rfl
    · refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
    · refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide
  hcov := by decide

/-! ## End `#28` -/

def tkU28 : Skeleton := usp6Ends.getD 27 ⟨[], []⟩

/-- End `#28` with the trunk `SO(8)` (hand construction, `ends_half.py`) -/
def tkW28Q : OSQ := mkQ [false, true, true, true, false, false, true] [6, 8, 7, 8, 2, 2, 1] [(1, 0), (2, 0), (3, 4), (3, 5), (6, 0)]
/-- Ordinary nodes of `tkW28Q`. -/
def tkW28Std (v : Nat) : Bool := ([true, true, false, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `tkW28Q`. -/
def tkW28SN : List SNode := [⟨[2, 3], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def tkW28C : Config GI := mkC
  [[[0, ⟨-1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[⟨1, 1⟩, 0, 0, 0, 0, 0], [0, ⟨1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[⟨0, 1⟩, 0], [(-1), 0], [0, ⟨0, 1⟩], [0, (-1)], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[(-1), 0], [⟨0, 1⟩, 0], [0, (-1)], [0, ⟨0, 1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨-1, 1⟩, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `(-4)`). -/
def tkW28 : ExWitness tkW28Q tkW28Std tkW28SN where
  Q := tkW28C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩]
  flat := exflat_of_B (nV := 7) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def tkE28P : LPat (tkX tkU28) tkW28Q where
  nV := 7
  τ v := ([1, 0, 2, 2, 3, 4, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 8, .soV 7, .so7S, .uspF 1, .uspF 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 2, 3, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE28 : TkEnd tkU28 where
  Γ := tkW28Q
  P := tkE28P
  std := tkW28Std
  sns := tkW28SN
  W := tkW28
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [tkW28SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
    subst hsn
    refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  hcov := by decide

/-! ## End `#29` -/

def tkU29 : Skeleton := usp6Ends.getD 28 ⟨[], []⟩

/-- End `#29` with the trunk `SO(8)` (hand construction, `ends_half.py`) -/
def tkW29Q : OSQ := mkQ [false, true, true, true, false, false, true, true] [6, 8, 7, 8, 2, 2, 1, 1] [(1, 0), (2, 0), (3, 4), (2, 5), (6, 0), (7, 5)]
/-- Ordinary nodes of `tkW29Q`. -/
def tkW29Std (v : Nat) : Bool := ([true, true, false, false, true, true, true, true] : List Bool).getD v true
/-- Special nodes of `tkW29Q`. -/
def tkW29SN : List SNode := [⟨[2, 3], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def tkW29C : Config GI := mkC
  [[[0, ⟨-1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[⟨1, 1⟩, 0, 0, 0, 0, 0], [0, ⟨1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[1, 0], [⟨0, -1⟩, 0], [0, 1], [0, ⟨0, -1⟩], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[1, 0], [0, ⟨0, -1⟩], [0, 1], [0, 0], [0, 0], [0, 0], [0, 0]],
   [[⟨-1, 1⟩, 0, 0, 0, 0, 0]],
   [[⟨0, 1⟩, 0]]]
/-- Higgs-branch witness (invariant value `(-4)`). -/
def tkW29 : ExWitness tkW29Q tkW29Std tkW29SN where
  Q := tkW29C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def tkE29P : LPat (tkX tkU29) tkW29Q where
  nV := 8
  τ v := ([1, 0, 2, 2, 3, 4, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 0, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 8, .soV 7, .so7S, .uspF 1, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 2, 3, 0, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE29 : TkEnd tkU29 where
  Γ := tkW29Q
  P := tkE29P
  std := tkW29Std
  sns := tkW29SN
  W := tkW29
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [tkW29SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
    subst hsn
    refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  hcov := by decide

/-! ## End `#31` -/

def tkU31 : Skeleton := usp6Ends.getD 30 ⟨[], []⟩

/-- End `#31` with the trunk `SO(8)` (hand construction, `ends_half.py`) -/
def tkW31Q : OSQ := mkQ [false, true, true, true, false, true] [6, 8, 7, 8, 4, 1] [(1, 0), (2, 0), (3, 4), (5, 0)]
/-- Ordinary nodes of `tkW31Q`. -/
def tkW31Std (v : Nat) : Bool := ([true, true, false, false, true, true] : List Bool).getD v true
/-- Special nodes of `tkW31Q`. -/
def tkW31SN : List SNode := [⟨[2, 3], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def tkW31C : Config GI := mkC
  [[[0, ⟨-1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[⟨1, 1⟩, 0, 0, 0, 0, 0], [0, ⟨1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[1, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, -1⟩, 0], [0, 0, 0, 1], [0, 0, 0, ⟨0, 1⟩]],
   [[⟨-1, 1⟩, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `(-4)`). -/
def tkW31 : ExWitness tkW31Q tkW31Std tkW31SN where
  Q := tkW31C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def tkE31P : LPat (tkX tkU31) tkW31Q where
  nV := 6
  τ v := ([1, 0, 2, 2, 3, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 8, .soV 7, .so7S, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 2, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE31 : TkEnd tkU31 where
  Γ := tkW31Q
  P := tkE31P
  std := tkW31Std
  sns := tkW31SN
  W := tkW31
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [tkW31SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
    subst hsn
    refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  hcov := by decide

/-! ## End `#39` -/

def tkU39 : Skeleton := usp6Ends.getD 38 ⟨[], []⟩

/-- End `#39` with the trunk `SO(8)` (hand construction, `ends_half.py`) -/
def tkW39Q : OSQ := mkQ [false, true, true, true, false, true] [6, 8, 7, 8, 4, 1] [(1, 0), (2, 0), (3, 4), (5, 0)]
/-- Ordinary nodes of `tkW39Q`. -/
def tkW39Std (v : Nat) : Bool := ([true, true, false, false, true, true] : List Bool).getD v true
/-- Special nodes of `tkW39Q`. -/
def tkW39SN : List SNode := [⟨[2, 3], 49, ex_spin7mGen⟩]
/-- Configuration. -/
def tkW39C : Config GI := mkC
  [[[0, ⟨-1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[⟨1, 1⟩, 0, 0, 0, 0, 0], [0, ⟨1, 1⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[1, 0, 0, 0], [⟨0, -1⟩, 0, 0, 0], [0, 1, 0, 0], [0, ⟨0, -1⟩, 0, 0], [0, 0, 1, 0], [0, 0, ⟨0, -1⟩, 0], [0, 0, 0, 1], [0, 0, 0, ⟨0, 1⟩]],
   [[⟨-1, 1⟩, 0, 0, 0, 0, 0]]]
/-- Higgs-branch witness (invariant value `(-4)`). -/
def tkW39 : ExWitness tkW39Q tkW39Std tkW39SN where
  Q := tkW39C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩]
  flat := exflat_of_B (nV := 6) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def tkE39P : LPat (tkX tkU39) tkW39Q where
  nV := 6
  τ v := ([1, 0, 2, 2, 3, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 8, .soV 7, .so7S, .uspF 2, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 2, 2, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE39 : TkEnd tkU39 where
  Γ := tkW39Q
  P := tkE39P
  std := tkW39Std
  sns := tkW39SN
  W := tkW39
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [tkW39SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
    subst hsn
    refine tk_sn7m _ ?_ ?_ ?_ ?_ ?_ <;> decide
  hcov := by decide

/-! ## End `#40` -/

def tkU40 : Skeleton := usp6Ends.getD 39 ⟨[], []⟩

/-- End `#40` with the trunk `SO(8)` (hand construction, `ends_half.py`) -/
def tkW40Q : OSQ := mkQ [false, true, true, true, false, false, true, true] [6, 8, 7, 5, 4, 2, 1, 1] [(1, 0), (2, 0), (2, 4), (3, 5), (6, 0), (7, 4)]
/-- Ordinary nodes of `tkW40Q`. -/
def tkW40Std (v : Nat) : Bool := ([true, true, true, false, false, true, true, true] : List Bool).getD v true
/-- Special nodes of `tkW40Q`. -/
def tkW40SN : List SNode := [⟨[3, 4], 25, ex_spin5Gen⟩]
/-- Configuration. -/
def tkW40C : Config GI := mkC
  [[[0, ⟨-2, 2⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[⟨2, 2⟩, 0, 0, 0, 0, 0], [0, ⟨2, 2⟩, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
   [[2, 0, 0, 0], [0, ⟨0, -4⟩, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
   [[0, ⟨0, -1⟩], [(-1), 0], [⟨0, -1⟩, 0], [0, 1], [0, 0]],
   [[⟨-2, 2⟩, 0, 0, 0, 0, 0]],
   [[0, 4, 0, 0]]]
/-- Higgs-branch witness (invariant value `(-64)`). -/
def tkW40 : ExWitness tkW40Q tkW40Std tkW40SN where
  Q := tkW40C
  s := ⟨0, false⟩
  ss := [⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩]
  flat := exflat_of_B (nV := 8) (by decide) (by decide +kernel)
  sflat := by decide +kernel
  inΓ := by decide
  closed := closed_of_B _ _ _ (by decide)
  ne := by decide +kernel

def tkE40P : LPat (tkX tkU40) tkW40Q where
  nV := 8
  τ v := ([1, 0, 2, 3, 3, 4, 0, 0] : List Nat).getD v 0
  virt v := ([false, false, false, false, false, false, true, true] : List Bool).getD v false
  σ e := ([0, 1, 2, 3, 0, 0] : List Nat).getD e 0
  fwd e := ([true, false, true, true, true, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .soV 8, .soV 7, .soV 5, .uspF 2, .uspF 1, .soV 1, .soV 1] : List Role).getD v .g2F
  rep v := ([0, 0, 1, 3, 2, 3, 0, 0] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  vdim := by decide
  nlt := by decide
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj := by decide
  leaf := by decide
  leaf_inj := by decide
  rep_lt := by decide

def tkE40 : TkEnd tkU40 where
  Γ := tkW40Q
  P := tkE40P
  std := tkW40Std
  sns := tkW40SN
  W := tkW40
  single := by unfold LPat.Single4; decide
  hsn := by
    intro sn hsn
    simp only [tkW40SN, List.mem_cons, List.not_mem_nil, or_false] at hsn
    subst hsn
    refine tk_sn5 _ ?_ ?_ ?_ ?_ ?_ <;> decide
  hcov := by decide


/-! ## Assembly -/

/-- The `USp(6)` ends of `trkU6Open` with a `TkEnd` here. -/
def tkU6Done : List Skeleton := [tkU6, tkU7, tkU17, tkU26, tkU28, tkU29, tkU30, tkU31, tkU39, tkU40]

/-- The remaining `USp(6)` ends `#11, #14, #20, #34, #37, #43`. -/
def tkU6Hard : List Skeleton := [10, 13, 19, 33, 36, 42].map fun i => usp6Ends.getD i ⟨[], []⟩

theorem tk_open_split : trkU6Open.all (fun e => tkU6Done.contains e || tkU6Hard.contains e) = true := by
  decide +kernel

theorem tk_open_mem {eb : Skeleton} (h : eb ∈ trkU6Open) : eb ∈ tkU6Done ∨ eb ∈ tkU6Hard := by
  have := List.all_eq_true.mp tk_open_split eb h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact this

theorem tk_E_node0 {ea : Skeleton} (h : ea ∈ [trkE1, trkE4]) :
    0 < ea.nodes.length ∧ ea.nodes.getD 0 dfltNode = ⟨.fac (.D 4), 6, 0⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- **Every trunk with an `SO(8)[SU(2), USp(4)…]` end and a `USp(6)` end of `tkU6Done` has a Higgs
witness** (every even `L`, uniform or mixed triality). -/
theorem tk_done_witness {ea eb : Skeleton} (hea : ea ∈ [trkE1, trkE4]) (heb : eb ∈ tkU6Done)
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  obtain ⟨hn, h0⟩ := tk_E_node0 hea
  simp only [tkU6Done, List.mem_cons, List.not_mem_nil, or_false] at heb
  rcases heb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tkE6.witness hL hn h0 hfs hff hR
  · exact tkE7.witness hL hn h0 hfs hff hR
  · exact tkE17.witness hL hn h0 hfs hff hR
  · exact tkE26.witness hL hn h0 hfs hff hR
  · exact tkE28.witness hL hn h0 hfs hff hR
  · exact tkE29.witness hL hn h0 hfs hff hR
  · exact tkE30.witness hL hn h0 hfs hff hR
  · exact tkE31.witness hL hn h0 hfs hff hR
  · exact tkE39.witness hL hn h0 hfs hff hR
  · exact tkE40.witness hL hn h0 hfs hff hR

end N2.HU
