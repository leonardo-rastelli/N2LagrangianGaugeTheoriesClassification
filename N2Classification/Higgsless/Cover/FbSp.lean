import N2Classification.Higgsless.Cover.FbG2
import N2Classification.Higgsless.Cover.FinIrrFam

/-!
# Seven literals of `fa_spSk` placed with existing witnesses (`fb_`)

* `F033` `SO(8)[SU(2), USp(4)[SO(4)], USp(6)[SO(7)_S[USp(4)_S[SO(4)]]]]`: end `#16` (`wU6P3`);
* `F035` `USp(8)+½𝟖[G₂, SU(4), SU(4)]`, `F068` `USp(10)+½𝟏𝟎[SO(7), SO(7)_S, SO(8)[SU(2)]]`: placed
  `D̃₄` stars (`G₂` as `SO(7)`, `SO(7)_S` as `SO(8)`, the `½□` as the virtual leaf);
* `F038`, `F039` `USp(8)[SO(7)_S[SU(2)], SU(4), SU(4)]` (`m = 8` of family (c)): `wSpinC8`;
* `F069` `USp(10)[SO(7)_S, SO(7)_S, SO(8)[SU(2)]]`: `wSpinA`;
* `F072` `USp(10)[SO(7)_S, SO(8)[SU(2)], SO(8)[SU(2)]]`: `wSpinB`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

abbrev fbSp (i : Nat) : Skeleton := fa_spSk.getD i ⟨[], []⟩

/-! ## `Spin(7)` witnesses -/

def fbP33 : TrkPat (fbSp 33) wU6P3Q where
  nV := 3
  τ v := ([4, 5, 6] : List Nat).getD v 0
  σ e := ([4, 5] : List Nat).getD e 0
  fwd e := ([false, true] : List Bool).getD e true
  ρ v := ([.uspF 3, .so7S, .uspF 2] : List Role).getD v .so7S
  rep v := ([0, 0, 1] : List Nat).getD v 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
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
  rep_lt := by decide

def fbP69 : TrkPat (fbSp 69) wSpinAQ where
  nV := 3
  τ v := v
  σ e := e
  fwd _ := false
  ρ v := ([.uspF 5, .so7S, .so7S] : List Role).getD v .so7S
  rep v := if v = 0 then 0 else v - 1
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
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
  rep_lt := by decide

def fbP72 : TrkPat (fbSp 72) wSpinBQ where
  nV := 4
  τ v := ([0, 1, 2, 4] : List Nat).getD v 0
  σ e := ([0, 1, 3] : List Nat).getD e 0
  fwd _ := false
  ρ v := ([.uspF 5, .so7S, .soV 8, .soV 8] : List Role).getD v .so7S
  rep v := if v = 0 then 0 else v - 1
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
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
  rep_lt := by decide

def fbP38 : TrkPat (fbSp 38) wSpinC8Q where
  nV := 4
  τ v := ([0, 3, 4, 1] : List Nat).getD v 0
  σ e := ([2, 3, 0] : List Nat).getD e 0
  fwd _ := false
  ρ v := ([.uspF 4, .soV 6, .soV 6, .so7S] : List Role).getD v .so7S
  rep v := if v = 0 then 0 else v - 1
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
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
  rep_lt := by decide

def fbP39 : TrkPat (fbSp 39) wSpinC8Q where
  nV := 4
  τ v := ([0, 3, 4, 1] : List Nat).getD v 0
  σ e := ([2, 3, 0] : List Nat).getD e 0
  fwd _ := false
  ρ v := ([.uspF 4, .soV 6, .soV 6, .so7S] : List Role).getD v .so7S
  rep v := if v = 0 then 0 else v - 1
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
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
  rep_lt := by decide

theorem fb_sp_spin {s : Skeleton} {Γ : OSQ} (P : TrkPat s Γ) {spin : Nat → Bool} (W : SpinWitness Γ spin)
    (hin : W.s.e < Γ.ne ∧ ∀ t ∈ W.ss, t.e < Γ.ne) (hspin : ∀ v < P.nV, spin v = true → P.ρ v = .so7S)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) (hR : Realizes s fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  exact P.spinWitness D hfs hff (P.uni_of_D4Uniform D hfs hU) W hin hspin

/-! ## `D̃₄` stars -/

def fbDt35 : FirDt (fbSp 35) false 0 where
  nd v := v
  virt v := v == 4
  sk e := e
  fw _ := false
  ρ v := ([.uspF 4, .g2F, .soV 6, .soV 6] : List Role).getD v .g2F
  vleaf := by decide
  node := by decide
  ndinj := by decide
  sd := by decide
  edge := by unfold EdgeOK; simp only [Bool.false_eq_true, if_false]; decide
  leaf := by decide
  vone := by decide

def fbDt68 : FirDt (fbSp 68) false 0 where
  nd v := v
  virt v := v == 4
  sk e := e
  fw _ := false
  ρ v := ([.uspF 5, .soV 7, .so7S, .soV 8] : List Role).getD v .g2F
  vleaf := by decide
  node := by decide
  ndinj := by decide
  sd := by decide
  edge := by unfold EdgeOK; simp only [Bool.false_eq_true, if_false]; decide
  leaf := by decide
  vone := by decide

theorem fb_sp_dt {s : Skeleton} (C : FirDt s false 0) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes s fs c) :
    HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact fir_dt_witness' C.toPl hfs hff D hD (C.toPl.uni_of D hU)

/-! ## The seven literals -/

def fbSpCov : List Skeleton := [fbSp 33, fbSp 35, fbSp 38, fbSp 39, fbSp 68, fbSp 69, fbSp 72]

theorem fb_sp_wit {s : Skeleton} (hs : s ∈ fbSpCov) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c) (hR : Realizes s fs c) :
    HasHiggsWitness fs c := by
  simp only [fbSpCov, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fb_sp_spin fbP33 wU6P3 (by decide) (by decide) hfs hff hU hR
  · exact fb_sp_dt fbDt35 hfs hff hU hR
  · exact fb_sp_spin fbP38 wSpinC8 (by decide) (by decide) hfs hff hU hR
  · exact fb_sp_spin fbP39 wSpinC8 (by decide) (by decide) hfs hff hU hR
  · exact fb_sp_dt fbDt68 hfs hff hU hR
  · exact fb_sp_spin fbP69 wSpinA (by decide) (by decide) hfs hff hU hR
  · exact fb_sp_spin fbP72 wSpinB (by decide) (by decide) hfs hff hU hR

end N2.HU
