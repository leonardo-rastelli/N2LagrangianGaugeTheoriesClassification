import N2Classification.Semisimple.MultiWF
import N2Classification.Semisimple.BTList

/-!
# Classical factors of large rank: the irreps allowed in multi-charged matter

For `SU(N)` (`N ≥ 14`), `USp(2m)` (`m ≥ 11`), `SO(N)` (`N ≥ 22`, both parities) the Phase 2
reductions (`forb_SU`, `forb_USp`, `forb_B`, `forb_D`) show that a non-trivial irrep `R` with
`2·ind R ≤ target` (which holds as soon as `R` is tensored with a non-trivial representation of
another factor, `two_ind_le`) is one of

* the **defining representation** (`□`, `□̄` of `SU`; `□` of `USp`; the vector of `SO`), with
  `target = κ · ind` for `κ = 4N`, `4m+4`, `2N-4`, `dim = N, 2m, N`, the reality type and the
  [BT] role (`suF N`, `uspF m`, `soV N`); or
* a **big** representation: `target < 5 · ind` and `dim ≥ 14` (`Λ², S², adj` and conjugates,
  `Λ²₀` and `adj` of `USp`, `adj` of `SO`).

This is packaged as `LargeOK f L` (`L : LData` records the family and `N`), proved in
`largeOK_A`, `largeOK_C`, `largeOK_B`, `largeOK_D`.
-/

namespace N2
namespace Semisimple

inductive LFam | su | usp | so
deriving DecidableEq, Repr

/-- A defining representation of a classical group: `SU(N)`, `USp(2N)`, `SO(N)`. -/
structure LData where
  fam : LFam
  N : Nat
deriving DecidableEq, Repr

namespace LData

def role : LData → Role
  | ⟨.su, N⟩ => .suF N
  | ⟨.usp, m⟩ => .uspF m
  | ⟨.so, N⟩ => .soV N

/-- `target / ind`. -/
def κ : LData → Nat
  | ⟨.su, N⟩ => 4 * N
  | ⟨.usp, m⟩ => 4 * m + 4
  | ⟨.so, N⟩ => 2 * N - 4

def d : LData → Nat
  | ⟨.su, N⟩ => N
  | ⟨.usp, m⟩ => 2 * m
  | ⟨.so, N⟩ => N

def sd : LData → Bool
  | ⟨.su, _⟩ => false
  | _ => true

def pr : LData → Bool
  | ⟨.usp, _⟩ => true
  | _ => false

/-- Large rank. -/
def Big : LData → Prop
  | ⟨.su, N⟩ => 14 ≤ N
  | ⟨.usp, m⟩ => 11 ≤ m
  | ⟨.so, N⟩ => 22 ≤ N

theorem d_ge (L : LData) (h : L.Big) : 14 ≤ L.d := by
  rcases L with ⟨f, N⟩; cases f <;> (simp only [Big, d] at h ⊢; omega)

theorem κ_le (L : LData) (h : L.Big) : L.κ ≤ 4 * L.d := by
  rcases L with ⟨f, N⟩; cases f <;> (simp only [Big, κ, d] at h ⊢; omega)

end LData

/-- The data of a non-trivial `R` with `2·ind R ≤ target` of a large classical factor. -/
def LCase (f : Factor) (L : LData) (w : List Nat) : Prop :=
  (f.data.target = L.κ * f.data.ind w ∧ f.data.dim w = L.d ∧ f.data.selfDual w = L.sd ∧
    f.data.pseudoreal w = L.pr ∧ roles f w = [L.role]) ∨
  (f.data.target < 5 * f.data.ind w ∧ 14 ≤ f.data.dim w)

structure LargeOK (f : Factor) (L : LData) : Prop where
  big : L.Big
  T_pos : 0 < f.data.target
  wf : WF f.data
  fd : fundDimsB f.data = true
  cls : ∀ w, w.length = f.data.rank → w ≠ f.data.zeroW → 2 * f.data.ind w ≤ f.data.target →
    LCase f L w

/-! ## Helpers -/

theorem mem_of_forb {g : SimpleData} {w : List Nat} {L : List (List Nat)}
    (hforb : w ∉ L → g.target < 2 * g.ind w) (h2 : 2 * g.ind w ≤ g.target) : w ∈ L :=
  Classical.byContradiction fun h => absurd (hforb h) (by omega)

theorem wt_le_two_ind (g : SimpleData) (w : List Nat) : g.wt w ≤ 2 * g.ind w := by
  unfold SimpleData.wt; split <;> omega

theorem le_dim_of {g : SimpleData} {w : List Nat} {D c P q : Nat} (hden : g.dimDen = D)
    (hD : 0 < D) (hc : 0 < c) (h : g.dimNum w * c = D * P) (hP : q * c ≤ P) : q ≤ g.dim w := by
  unfold SimpleData.dim
  rw [hden]
  apply (Nat.le_div_iff_mul_le hD).mpr
  refine Nat.le_of_mul_le_mul_right (c := c) ?_ hc
  rw [h, Nat.mul_assoc, Nat.mul_comm D, ← Nat.mul_assoc, Nat.mul_comm (q * c)]
  exact Nat.mul_le_mul_left D hP

theorem dim_eq_of {g : SimpleData} {w : List Nat} {D c q : Nat} (hden : g.dimDen = D)
    (hD : 0 < D) (hc : 0 < c) (h : g.dimNum w * c = D * (q * c)) : g.dim w = q := by
  have : g.dimNum w = D * q := by
    apply Nat.eq_of_mul_eq_mul_right hc; rw [h, Nat.mul_assoc]
  unfold SimpleData.dim; rw [hden, this, Nat.mul_comm]; exact Nat.mul_div_cancel _ hD

theorem lt_of_eqs {T I X a b : Nat} (hX : 0 < X) (hab : a < b) (h1 : T = X * a)
    (h2 : I = X * b) : T < I := by
  rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_left hab hX

theorem selfDual_false {g : SimpleData} {w v : List Nat} (h : g.dual w = v) (hne : v ≠ w) :
    g.selfDual w = false := by
  simp [SimpleData.selfDual, h, hne]

theorem selfDual_true {g : SimpleData} {w : List Nat} (h : g.dual w = w) :
    g.selfDual w = true := by
  simp [SimpleData.selfDual, h]

/-! ## `SU(N)`, `N = j + 5 ≥ 14` -/

section SU
variable (j : Nat)

theorem roles_A_fund (w : List Nat) (hw : w = ω (j + 4) 0 ∨ w = ω (j + 4) (j + 4 - 1)) :
    roles (.A (j + 4)) w = [.suF (j + 5)] := by
  simp only [roles]
  rw [if_pos hw, if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega)),
    if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega))]
  rfl

theorem dim_A_first : (A (j + 4)).dim (w1 (j + 4) 0 1) = j + 5 := by
  have := dim_fw0 (j + 3); rwa [ω_eq_w1] at this

theorem dim_A_last : (A (j + 4)).dim (w1 (j + 4) (j + 3) 1) = j + 5 := by
  have := dim_fw (j + 4) (by omega) true
  simp only [fw, if_true] at this
  rwa [ω_eq_w1, show j + 4 - 1 = j + 3 by omega] at this

theorem dim_A_second : 14 ≤ (A (j + 4)).dim (w1 (j + 4) 1 1) ∨ j < 9 := by
  by_cases hj : 9 ≤ j
  · left
    have h := dn_Dk 1 (j + 2)
    rw [show 1 + 1 + (j + 2) = j + 4 by omega, show 1 + (j + 2) + 2 = j + 5 by omega,
      show (1 : Nat) + 1 = 2 from rfl] at h
    have hw : List.replicate 1 0 ++ 1 :: List.replicate (j + 2) 0 = w1 (j + 4) 1 1 :=
      (w1_second_cons j).symm
    rw [hw] at h
    have h2 := choose_two (j + 5)
    refine le_dim_of (c := 1) (dimDen_A _) (dd_pos _) (by omega)
      (by rw [dimNum_A _ _ (w1_length _ _ _), Nat.mul_one, h]) ?_
    have : 28 ≤ (j + 5) * (j + 5 - 1) := by
      have := Nat.mul_le_mul (show 14 ≤ j + 5 by omega) (show 2 ≤ j + 5 - 1 by omega)
      omega
    omega
  · right; omega

theorem dim_A_penult (hj : 9 ≤ j) : 14 ≤ (A (j + 4)).dim (w1 (j + 4) (j + 2) 1) := by
  have h := dim_A_second j
  rcases h with h | h
  · unfold SimpleData.dim at h ⊢
    rw [dimNum_A _ _ (w1_length _ _ _)] at h ⊢
    have := dn_w1_rev (j + 4) 1 1 (by omega)
    rw [show j + 4 - 1 - 1 = j + 2 by omega] at this
    rwa [this]
  · omega

theorem LeP_w1_wv (n p : Nat) (f : Nat → Nat) (h : 1 ≤ f p) : LeP (w1 n p 1) (wv n f) :=
  LeP_w1 n p 1 f h

theorem largeOK_A (j : Nat) (hj : 9 ≤ j) : LargeOK (.A (j + 4)) ⟨.su, j + 5⟩ := by
  have hX : 0 < dd (j + 4) * KA j :=
    Nat.mul_pos (dd_pos _) (by unfold KA; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  refine ⟨by simp [LData.Big]; omega, ?_, wf_A _, fd_A _, ?_⟩
  · show 0 < (A (j + 4)).target
    rw [target_SU]; exact Nat.mul_pos (by omega) (Nat.mul_pos hX (by omega))
  intro w hlen hne h2
  have hlen' : w.length = j + 4 := by rw [hlen]; exact rank_A _
  have hmem : w ∈ suIrrepsW j := mem_of_forb (fun h => Nat.lt_of_lt_of_le
    (forb_SU j hj w hlen' hne h) (Nat.le_mul_of_pos_left _ (by omega))) h2
  have hT := target_SU j
  simp only [suIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hmem
  show LCase (.A (j + 4)) ⟨.su, j + 5⟩ w
  unfold LCase
  simp only [Factor.data, LData.κ, LData.d, LData.sd, LData.pr, LData.role]
  have dfst := dim_A_first j
  have dlst := dim_A_last j
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨by rw [hT, ind_first1]; grind, dfst, ?_, pseudoreal_first j 1 (by omega),
      roles_A_fund j _ (.inl (ω_eq_w1 _ _).symm)⟩
    exact selfDual_false (dual_w1_first (j + 4) (by omega) 1 (by omega))
      (w1_ne j _ 0 1 (by omega) (by omega) (by omega))
  · left
    refine ⟨by rw [hT, ind_last1]; grind, dlst, ?_, pseudoreal_last j 1 (by omega),
      roles_A_fund j _ (.inr (by rw [ω_eq_w1]; rfl))⟩
    have h := dual_w1_last (j + 4) (by omega) 1 (by omega)
    rw [show j + 4 - 1 = j + 3 by omega] at h
    exact selfDual_false h (w1_ne j 0 _ 1 (by omega) (by omega) (by omega))
  · right
    refine ⟨lt_of_eqs (a := 4 * j + 20) (b := 5 * j + 15) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_second]; grind), ?_⟩
    rcases dim_A_second j with h | h
    · exact h
    · omega
  · right
    exact ⟨lt_of_eqs (a := 4 * j + 20) (b := 5 * j + 15) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_penult]; grind), dim_A_penult j hj⟩
  · right
    refine ⟨lt_of_eqs (a := 4 * j + 20) (b := 5 * j + 35) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_first2]; grind), ?_⟩
    have := dim_mono (g := A (j + 4))
      (LeP_w1_wv (j + 4) 0 _ (by simp) : LeP (w1 (j + 4) 0 1) (w1 (j + 4) 0 2))
    rw [dfst] at this; exact Nat.le_trans (by omega) this
  · right
    refine ⟨lt_of_eqs (a := 4 * j + 20) (b := 5 * j + 35) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_last2]; grind), ?_⟩
    have := dim_mono (g := A (j + 4))
      (LeP_w1_wv (j + 4) (j + 3) _ (by simp) : LeP (w1 (j + 4) (j + 3) 1) (w1 (j + 4) (j + 3) 2))
    rw [dlst] at this; exact Nat.le_trans (by omega) this
  · right
    refine ⟨lt_of_eqs (a := 4 * j + 20) (b := 10 * j + 50) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_adjW]; grind), ?_⟩
    have := dim_mono (g := A (j + 4))
      (LeP_w1_wv (j + 4) 0 _ (by simp) : LeP (w1 (j + 4) 0 1) (w2 (j + 4) 0 1 (j + 4 - 1) 1))
    rw [dfst] at this; exact Nat.le_trans (by omega) this

end SU

/-! ## `USp(2m)`, `m = k + 3 ≥ 11` -/

section USp
variable (k : Nat)

theorem roles_C_fund : roles (.C (k + 3)) (w1 (k + 3) 0 1) = [.uspF (k + 3)] := by
  simp only [roles]
  rw [if_pos (ω_eq_w1 _ _).symm, if_neg (fun h => absurd h.1 (by omega))]
  rfl

theorem dim_C_first : (C (k + 3)).dim (w1 (k + 3) 0 1) = 2 * k + 6 := by
  have h := dnC_V1 1 k
  rw [← w1C_first] at h
  refine dim_eq_of (c := fact (1 + 1) * (2 * k + 5)) (dimDen_C _) (ddC_pos _)
    (Nat.mul_pos (fact_pos _) (by omega))
    (by rw [dimNum_C _ _ (w1_length _ _ _), h]; simp only [rf, fact]; grind)

theorem dim_C_second : 14 ≤ (C (k + 3)).dim (w1 (k + 3) 1 1) := by
  have h := dnC_V2 0 1 k
  rw [← w1C_second] at h
  have hq : (C (k + 3)).dim (w1 (k + 3) 1 1) = (k + 2) * (2 * k + 7) :=
    dim_eq_of (c := fact (1 + 1) * fact (0 + 1 + 2) * ((2 * k + 3) * (2 * k + 4) * (2 * k + 5)))
      (dimDen_C _) (ddC_pos _) (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _))
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
      (by rw [dimNum_C _ _ (w1_length _ _ _), h]; simp only [rf, fact]; grind)
  rw [hq]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul (show 2 ≤ k + 2 by omega) (show 7 ≤ 2 * k + 7 by omega))

theorem largeOK_C (hk : 8 ≤ k) : LargeOK (.C (k + 3)) ⟨.usp, k + 3⟩ := by
  have hX : 0 < ddC (k + 3) * ((2 * k + 6) * (2 * k + 7)) :=
    Nat.mul_pos (ddC_pos _) (Nat.mul_pos (by omega) (by omega))
  have hT := target_USp k
  refine ⟨by simp [LData.Big]; omega, ?_, wf_C _, fd_C _, ?_⟩
  · show 0 < (C (k + 3)).target
    rw [hT]; exact Nat.mul_pos (ddC_pos _) (by
      exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
  intro w hlen hne h2
  have hlen' : w.length = k + 3 := by rw [hlen]; exact rank_C _
  have hmem : w ∈ uspW k := mem_of_forb (fun h => Nat.lt_of_lt_of_le
    (forb_USp k hk w hlen' hne h) (Nat.le_mul_of_pos_left _ (by omega))) h2
  simp only [uspW, List.mem_cons, List.not_mem_nil, or_false] at hmem
  show LCase (.C (k + 3)) ⟨.usp, k + 3⟩ w
  unfold LCase
  simp only [Factor.data, LData.κ, LData.d, LData.sd, LData.pr, LData.role]
  have dfst := dim_C_first k
  rcases hmem with rfl | rfl | rfl
  · left
    exact ⟨by rw [hT, ind_fundC]; grind, by rw [dfst]; omega,
      selfDual_true (dualC_first (k + 3) (by omega) 1 (by omega)), pseudoreal_fund k,
      roles_C_fund k⟩
  · right
    exact ⟨lt_of_eqs (a := 4 * k + 16) (b := 10 * k + 20) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_asymC]; grind), dim_C_second k⟩
  · right
    refine ⟨lt_of_eqs (a := 4 * k + 16) (b := 10 * k + 40) hX (by omega)
      (by rw [hT]; grind) (by rw [ind_adjC]; grind), ?_⟩
    have := dim_mono (g := C (k + 3))
      (LeP_w1_wv (k + 3) 0 _ (by simp) : LeP (w1 (k + 3) 0 1) (w1 (k + 3) 0 2))
    rw [dfst] at this; exact Nat.le_trans (by omega) this

end USp

/-! ## `SO(2n+1)`, `n = j + 4 ≥ 11` -/

section SOodd
variable (j : Nat)

theorem roles_B_fund (hj : 1 ≤ j) : roles (.B (j + 4)) (w1 (j + 4) 0 1) = [.soV (2 * j + 9)] := by
  simp only [roles]
  rw [if_pos (ω_eq_w1 _ _).symm, if_neg (fun h => absurd h.1 (by omega)),
    if_neg (fun h => absurd h.1 (by omega)), if_neg (fun h => absurd h.1 (by omega)),
    show 2 * (j + 4) + 1 = 2 * j + 9 by omega]
  rfl

theorem largeOK_B (hj : 7 ≤ j) : LargeOK (.B (j + 4)) ⟨.so, 2 * j + 9⟩ := by
  have hY := dnB_om2 j
  have hYp := dnB_om2_pos j hj
  have hT := target_B' j
  have h1 : (B (j + 4)).ind (w1 (j + 4) 0 1) = ddB (j + 4) * (2 * j + 9) * (8 * j + 32) := by
    rw [ind_B _ _ (w1_length _ _ _), casB_om1, ← dnB_om1 j, Nat.mul_one]
  have h2' : (B (j + 4)).ind (w1 (j + 4) 1 1) = dnB (w1 (j + 4) 1 1) * (16 * j + 56) := by
    rw [ind_B _ _ (w1_length _ _ _), casB_om2]
  refine ⟨by simp [LData.Big]; omega, ?_, wf_B _, fd_B _, ?_⟩
  · show 0 < (B (j + 4)).target
    rw [hT]; exact Nat.mul_pos (by omega) (Nat.mul_pos hYp (by omega))
  intro w hlen hne h2
  have hlen' : w.length = j + 4 := by rw [hlen]; exact rank_B _
  have hmem : w ∈ soIrrepsW (j + 4) := mem_of_forb (fun h => Nat.lt_of_lt_of_le
    (forb_B j hj w hlen' hne h) (wt_le_two_ind _ _)) h2
  simp only [soIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hmem
  show LCase (.B (j + 4)) ⟨.so, 2 * j + 9⟩ w
  unfold LCase
  simp only [Factor.data, LData.κ, LData.d, LData.sd, LData.pr, LData.role]
  rcases hmem with rfl | rfl
  · left
    refine ⟨?_, dim_eq_of (c := 1) (dimDen_B _) (ddB_pos _) (by omega)
        (by rw [dimNum_B _ _ (w1_length _ _ _), dnB_om1 j, Nat.mul_one]),
      selfDual_true (dualB_first (j + 4) (by omega)), pseudoreal_B j 0 1 (by omega) (.inl rfl),
      roles_B_fund j (by omega)⟩
    rw [hT, h1]
    have e : 2 * (dnB (w1 (j + 4) 1 1) * (16 * j + 56)) =
        (dnB (w1 (j + 4) 1 1) * 2) * (16 * j + 56) := by grind
    rw [e, hY]; grind
  · right
    refine ⟨?_, le_dim_of (c := 2) (q := 14) (dimDen_B _) (ddB_pos _) (by omega)
      (by rw [dimNum_B _ _ (w1_length _ _ _), hY]) ?_⟩
    · rw [hT, h2']
      have := Nat.mul_pos hYp (show 0 < 16 * j + 56 by omega)
      omega
    · exact Nat.le_trans (by omega)
        (Nat.mul_le_mul (show 2 ≤ 2 * j + 9 by omega) (show 14 ≤ 2 * j + 8 by omega))

end SOodd

/-! ## `SO(2n)`, `n = j + 5 ≥ 11` -/

section SOeven
variable (j : Nat)

theorem roles_D_fund : roles (.D (j + 5)) (w1 (j + 5) 0 1) = [.soV (2 * j + 10)] := by
  simp only [roles]
  rw [if_pos (ω_eq_w1 _ _).symm, if_neg (fun h => absurd h.1 (by omega)),
    show 2 * (j + 5) = 2 * j + 10 by omega]
  rfl

theorem largeOK_D (hj : 6 ≤ j) : LargeOK (.D (j + 5)) ⟨.so, 2 * j + 10⟩ := by
  have hY := dnD_om2 j
  have hYp := dnD_om2_pos j
  have hT := target_D' j
  have h1 : (D (j + 5)).ind (w1 (j + 5) 0 1) = ddD (j + 5) * (2 * j + 10) * (8 * j + 36) := by
    rw [ind_D _ _ (w1_length _ _ _), casD_om1, ← dnD_om1 j, Nat.mul_one]
  have h2' : (D (j + 5)).ind (w1 (j + 5) 1 1) = dnD (w1 (j + 5) 1 1) * (16 * j + 64) := by
    rw [ind_D _ _ (w1_length _ _ _), casD_om2]
  refine ⟨by simp [LData.Big]; omega, ?_, wf_D _ (by omega), fd_D _ (by omega), ?_⟩
  · show 0 < (D (j + 5)).target
    rw [hT]; exact Nat.mul_pos (by omega) (Nat.mul_pos hYp (by omega))
  intro w hlen hne h2
  have hlen' : w.length = j + 5 := by rw [hlen]; exact rank_D _
  have hmem : w ∈ soIrrepsW (j + 5) := mem_of_forb (fun h => Nat.lt_of_lt_of_le
    (forb_D j hj w hlen' hne h) (wt_le_two_ind _ _)) h2
  simp only [soIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hmem
  show LCase (.D (j + 5)) ⟨.so, 2 * j + 10⟩ w
  unfold LCase
  simp only [Factor.data, LData.κ, LData.d, LData.sd, LData.pr, LData.role]
  rcases hmem with rfl | rfl
  · left
    refine ⟨?_, dim_eq_of (c := 1) (dimDen_D _) (ddD_pos' j) (by omega)
        (by rw [dimNum_D _ _ (w1_length _ _ _), dnD_om1 j, Nat.mul_one]),
      selfDual_true (dualD_first (j + 5) (by omega)), pseudoreal_D j 0 1 (by omega) (.inl rfl),
      roles_D_fund j⟩
    rw [hT, h1]
    have e : 2 * (dnD (w1 (j + 5) 1 1) * (16 * j + 64)) =
        (dnD (w1 (j + 5) 1 1) * 2) * (16 * j + 64) := by grind
    rw [e, hY]; grind
  · right
    refine ⟨?_, le_dim_of (c := 2) (q := 14) (dimDen_D _) (ddD_pos' j) (by omega)
      (by rw [dimNum_D _ _ (w1_length _ _ _), hY]) ?_⟩
    · rw [hT, h2']
      have := Nat.mul_pos hYp (show 0 < 16 * j + 64 by omega)
      omega
    · exact Nat.le_trans (by omega)
        (Nat.mul_le_mul (show 2 ≤ 2 * j + 10 by omega) (show 14 ≤ 2 * j + 9 by omega))

end SOeven

end Semisimple
end N2
