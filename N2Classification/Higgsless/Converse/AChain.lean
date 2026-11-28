import N2Classification.Higgsless.Converse.Path

/-!
# Preprojective vanishing for a chain (`A_N`), any length

An abstract representation of the doubled `A_N` graph (`N` vertices `0, …, N-1`): spaces of
dimension `d k`, arrows `up k : k → k+1` (`d k × d (k+1)`) and `dn k : k+1 → k`, with the
preprojective relations `up k · dn k + dn (k-1) · up (k-1) = 0` at every vertex (terms with a
missing arrow omitted).  A word (`true` = up, `false` = down) from `x` has matrix `ρA x w`.

`cvA_normal`: every valid word is a scalar multiple of the "normal" word `F^a T^b` with the same
endpoints (or zero).  The proof rewrites the last turn `T F = - F T` using the relation at that
vertex.  Since a valid normal word has at most `2N - 2` letters, **every valid word with at least
`2N - 1` letters has zero matrix** (`cvA_long_zero`), over any commutative ring.
-/

namespace N2.HW

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- An abstract chain representation. -/
structure ARep (R : Type) where
  N : Nat
  d : Nat → Nat
  up : Nat → Mat R
  dn : Nat → Mat R

namespace ARep
variable (A : ARep R)

/-- The relation at vertex `k`. -/
def rel (k : Nat) : Mat R :=
  madd (if k + 1 < A.N then mmul (A.d (k + 1)) (A.up k) (A.dn k) else zm)
    (if 0 < k then mmul (A.d (k - 1)) (A.dn (k - 1)) (A.up (k - 1)) else zm)

/-- F-flatness of a chain representation. -/
def Flat : Prop := ∀ k < A.N, MEq (A.d k) (A.d k) (A.rel k) zm

/-- Matrix of a word. -/
def ρ : Nat → List Bool → Mat R
  | _, [] => one
  | x, true :: w => mmul (A.d (x + 1)) (A.up x) (ρ (x + 1) w)
  | x, false :: w => mmul (A.d (x - 1)) (A.dn (x - 1)) (ρ (x - 1) w)

/-- Validity: the word stays in `[0, N)`. -/
def valid : Nat → List Bool → Prop
  | x, [] => x < A.N
  | x, true :: w => x + 1 < A.N ∧ valid (x + 1) w
  | x, false :: w => x < A.N ∧ 0 < x ∧ valid (x - 1) w

/-- End vertex. -/
def fin (B : ARep R) : Nat → List Bool → Nat
  | x, [] => x
  | x, true :: w => fin B (x + 1) w
  | x, false :: w => fin B (x - 1) w

theorem fin_append : ∀ (x : Nat) (w v : List Bool), A.fin x (w ++ v) = A.fin (A.fin x w) v := by
  intro x w; induction w generalizing x with
  | nil => intro v; rfl
  | cons l w ih => intro v; cases l <;> exact ih _ v

theorem valid_append : ∀ (x : Nat) (w v : List Bool),
    A.valid x (w ++ v) ↔ A.valid x w ∧ A.valid (A.fin x w) v := by
  intro x w; induction w generalizing x with
  | nil =>
    intro v
    simp only [List.nil_append, valid, fin]
    constructor
    · intro h; refine ⟨?_, h⟩
      cases v with
      | nil => exact h
      | cons l v => cases l <;> simp only [valid] at h <;> omega
    · intro h; exact h.2
  | cons l w ih =>
    intro v
    cases l <;> simp only [List.cons_append, valid, fin, ih, and_assoc]

theorem ρ_append : ∀ (x : Nat) (w v : List Bool), A.valid x w →
    MEq (A.d x) (A.d (A.fin (A.fin x w) v)) (A.ρ x (w ++ v))
      (mmul (A.d (A.fin x w)) (A.ρ x w) (A.ρ (A.fin x w) v)) := by
  intro x w; induction w generalizing x with
  | nil => intro v _; exact (one_mmul _ _ _).symm
  | cons l w ih =>
    intro v hv
    cases l
    · simp only [List.cons_append, ρ, fin]
      rw [mmul_assoc]
      exact mmul_congr (MEq.refl _ _ _) (ih _ v hv.2.2)
    · simp only [List.cons_append, ρ, fin]
      rw [mmul_assoc]
      exact mmul_congr (MEq.refl _ _ _) (ih _ v hv.2)

theorem ρ_snoc (x : Nat) (w : List Bool) (l : Bool) (hv : A.valid x w) :
    MEq (A.d x) (A.d (A.fin x (w ++ [l]))) (A.ρ x (w ++ [l]))
      (mmul (A.d (A.fin x w)) (A.ρ x w) (A.ρ (A.fin x w) [l])) := by
  have := A.ρ_append x w [l] hv
  rw [← A.fin_append] at this
  exact this

/-- The normal word `F^a T^b`. -/
def nw (a b : Nat) : List Bool := List.replicate a false ++ List.replicate b true

theorem fin_F : ∀ (a x : Nat), a ≤ x → A.fin x (List.replicate a false) = x - a := by
  intro a; induction a with
  | zero => intro x _; simp [fin]
  | succ a ih => intro x hx; simp only [List.replicate_succ, fin]; rw [ih (x - 1) (by omega)]; omega

theorem fin_T : ∀ (b x : Nat), A.fin x (List.replicate b true) = x + b := by
  intro b; induction b with
  | zero => intro x; simp [fin]
  | succ b ih => intro x; simp only [List.replicate_succ, fin]; rw [ih]; omega

theorem valid_F : ∀ (a x : Nat), a ≤ x → x < A.N → A.valid x (List.replicate a false) := by
  intro a; induction a with
  | zero => intro x _ h; simpa [valid] using h
  | succ a ih => intro x hx hN; simp only [List.replicate_succ, valid]
                 exact ⟨by omega, by omega, ih _ (by omega) (by omega)⟩

theorem valid_T : ∀ (b x : Nat), x + b < A.N → A.valid x (List.replicate b true) := by
  intro b; induction b with
  | zero => intro x h; simpa [valid] using h
  | succ b ih => intro x h; simp only [List.replicate_succ, valid]
                 exact ⟨by omega, ih _ (by omega)⟩

theorem fin_nw (a b x : Nat) (h : a ≤ x) : A.fin x (nw a b) = x - a + b := by
  unfold nw; rw [fin_append, A.fin_F a x h, fin_T]

theorem valid_lt : ∀ (x : Nat) (w : List Bool), A.valid x w → x < A.N := by
  intro x w h
  cases w with
  | nil => exact h
  | cons l w => cases l <;> simp only [valid] at h <;> omega

theorem valid_nw (a b x : Nat) (h : a ≤ x) (hx : x < A.N) (h2 : x - a + b < A.N) :
    A.valid x (nw a b) := by
  unfold nw
  rw [valid_append]
  exact ⟨A.valid_F a x h hx, by rw [A.fin_F a x h]; exact A.valid_T b _ h2⟩

/-- The normal form matrix (zero if the normal word is invalid). -/
def NF (x a b : Nat) : Mat R :=
  if a ≤ x ∧ x < A.N ∧ x - a + b < A.N then A.ρ x (nw a b) else zm

theorem nw_snoc_T (a b : Nat) : nw a b ++ [true] = nw a (b + 1) := by
  unfold nw; simp [List.replicate_succ', List.append_assoc]

theorem nw_snoc_F (a : Nat) : nw a 0 ++ [false] = nw (a + 1) 0 := by
  unfold nw; simp [List.replicate_succ']

theorem fin_one_T (y : Nat) : A.fin y [true] = y + 1 := rfl
theorem fin_one_F (y : Nat) : A.fin y [false] = y - 1 := rfl

/-- `NF · up = NF` with one more `T` (when the endpoint stays in range). -/
theorem NF_T (x a b : Nat) (hab : a ≤ x) (hx : x < A.N) (hN : x - a + b + 1 < A.N) :
    MEq (A.d x) (A.d (x - a + b + 1))
      (mmul (A.d (x - a + b)) (A.NF x a b) (A.ρ (x - a + b) [true])) (A.NF x a (b + 1)) := by
  unfold NF
  rw [if_pos ⟨hab, hx, by omega⟩, if_pos ⟨hab, hx, by omega⟩]
  have h := A.ρ_snoc x (nw a b) true (A.valid_nw a b x hab hx (by omega))
  rw [nw_snoc_T, A.fin_nw a b x hab] at h
  rw [A.fin_nw a (b + 1) x hab] at h
  have e : x - a + (b + 1) = x - a + b + 1 := by omega
  rw [e] at h
  exact h.symm

theorem NF_F0 (x a : Nat) (hab : a + 1 ≤ x) (hN : x < A.N) :
    MEq (A.d x) (A.d (x - a - 1))
      (mmul (A.d (x - a)) (A.NF x a 0) (A.ρ (x - a) [false])) (A.NF x (a + 1) 0) := by
  unfold NF
  rw [if_pos ⟨by omega, hN, by omega⟩, if_pos ⟨by omega, hN, by omega⟩]
  have h := A.ρ_snoc x (nw a 0) false (A.valid_nw a 0 x (by omega) hN (by omega))
  rw [nw_snoc_F, A.fin_nw a 0 x (by omega), A.fin_nw (a + 1) 0 x (by omega)] at h
  have e : x - (a + 1) + 0 = x - a - 1 := by omega
  have e2 : x - a + 0 = x - a := by omega
  rw [e, e2] at h
  exact h.symm

theorem msmul_meq {r c : Nat} {X Y : Mat R} (k : R) (h : MEq r c X Y) : MEq r c (msmul k X) (msmul k Y) := by
  intro i hi j hj; unfold msmul; rw [h i hi j hj]

theorem mmul_msmul_left' (k : Nat) (c : R) (X Y : Mat R) : mmul k (msmul c X) Y = msmul c (mmul k X Y) :=
  mmul_smul_left k c X Y

/-- **Normal form.** -/
theorem normal (hA : A.Flat) : ∀ (ℓ x : Nat) (w : List Bool), w.length = ℓ → A.valid x w →
    ∃ a b : Nat, ∃ c : R, a + b = ℓ ∧ A.fin x w + a = x + b ∧
      MEq (A.d x) (A.d (A.fin x w)) (A.ρ x w) (msmul c (A.NF x a b)) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro x w hw hv
    cases w with
    | cons _ _ => simp at hw
    | nil =>
      refine ⟨0, 0, 1, rfl, rfl, ?_⟩
      have hx : x < A.N := hv
      unfold NF; rw [if_pos ⟨Nat.zero_le _, hx, by omega⟩]
      intro i _ j _; simp [msmul, nw, ρ, fin]; grind
  | succ ℓ ih =>
    intro x w hw hv
    rcases List.eq_nil_or_concat w with h | ⟨w', l, rfl⟩
    · subst h; simp at hw
    rw [List.concat_eq_append] at hw hv ⊢
    have hx : x < A.N := A.valid_lt x _ hv
    have hw' : w'.length = ℓ := by simp at hw; omega
    have hv' := (A.valid_append x w' [l]).1 hv
    obtain ⟨a, b, c, hab, hend, hρ⟩ := ih x w' hw' hv'.1
    have hsn := A.ρ_snoc x w' l hv'.1
    generalize hy : A.fin x w' = y at *
    have hfin : A.fin x (w' ++ [l]) = A.fin y [l] := by rw [A.fin_append, hy]
    rw [hfin]
    rw [hfin] at hsn
    -- `ρ w ≡ c · NF · arrow`
    have hstep : MEq (A.d x) (A.d (A.fin y [l])) (A.ρ x (w' ++ [l]))
        (msmul c (mmul (A.d y) (A.NF x a b) (A.ρ y [l]))) := by
      refine MEq.trans hsn ?_
      rw [← mmul_smul_left]
      exact mmul_congr hρ (MEq.refl _ _ _)
    by_cases hval : a ≤ x ∧ x < A.N ∧ x - a + b < A.N
    · have hya : y = x - a + b := by omega
      cases l
      · -- appended `F`
        have hy1 : 0 < y := by have := hv'.2; simp only [valid] at this; omega
        obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
        cases b with
        | zero =>
          refine ⟨a + 1, 0, c, by omega, by rw [fin_one_F]; omega, ?_⟩
          refine MEq.trans hstep (msmul_meq c ?_)
          rw [fin_one_F]
          have := A.NF_F0 x a (by omega) hval.2.1
          have e : x - a - 1 = z + 1 - 1 := by omega
          have e2 : x - a = z + 1 := by omega
          rw [e, e2] at this
          exact this
        | succ b =>
          unfold NF at hstep; rw [if_pos hval] at hstep
          have hfz : A.fin (z + 1) [false] = z := rfl
          rw [hfz] at hstep
          -- ρ(F^a T^(b+1)) = ρ(F^a T^b) · up z
          have hsplit := A.ρ_snoc x (nw a b) true (A.valid_nw a b x hval.1 hx (by omega))
          rw [nw_snoc_T, A.fin_nw a b x hval.1] at hsplit
          have hz : x - a + b = z := by omega
          rw [hz] at hsplit
          rw [show A.fin x (nw a (b + 1)) = z + 1 by rw [A.fin_nw a (b + 1) x hval.1]; omega] at hsplit
          have hρy : A.ρ (z + 1) [false] = mmul (A.d z) (A.dn z) one := rfl
          have hρz : A.ρ z [true] = mmul (A.d (z + 1)) (A.up z) one := rfl
          have hbox1 : MEq (A.d x) (A.d z)
              (mmul (A.d (z + 1)) (A.ρ x (nw a (b + 1))) (A.ρ (z + 1) [false]))
              (mmul (A.d z) (A.ρ x (nw a b)) (mmul (A.d (z + 1)) (A.up z) (A.dn z))) := by
            refine MEq.trans (mmul_congr hsplit (MEq.refl _ _ _)) ?_
            rw [hρy, hρz, mmul_assoc]
            exact mmul_congr (MEq.refl _ _ _)
              (mmul_congr (mmul_one (A.d z) (A.d (z + 1)) (A.up z)) (mmul_one (A.d (z + 1)) (A.d z) (A.dn z)))
          have E1 : MEq (A.d x) (A.d z) (A.ρ x (w' ++ [false]))
              (msmul c (mmul (A.d z) (A.ρ x (nw a b)) (mmul (A.d (z + 1)) (A.up z) (A.dn z)))) :=
            hstep.trans (msmul_meq c hbox1)
          have hrelz := hA z (by omega)
          unfold rel at hrelz
          rw [if_pos (by omega)] at hrelz
          cases z with
          | zero =>
            refine ⟨a + 1, b + 1, 0, by omega, by rw [fin_one_F]; omega, ?_⟩
            rw [hfz]
            intro i hi j hj
            have hr : MEq (A.d 0) (A.d 0) (mmul (A.d (0 + 1)) (A.up 0) (A.dn 0)) zm := by
              intro i' hi' j' hj'
              have := hrelz i' hi' j' hj'
              rw [if_neg (by omega)] at this
              simp only [madd, zm] at this ⊢; rw [← this]; grind
            rw [E1 i hi j hj]
            have := mmul_congr (MEq.refl (A.d x) (A.d 0) (A.ρ x (nw a b))) hr i hi j hj
            simp only [msmul]; rw [this, mmul_zm_right]; simp only [zm]; grind
          | succ e =>
            rw [if_pos (by omega)] at hrelz
            have hr : MEq (A.d (e + 1)) (A.d (e + 1)) (mmul (A.d (e + 1 + 1)) (A.up (e + 1)) (A.dn (e + 1)))
                (msmul (-1) (mmul (A.d e) (A.dn e) (A.up e))) := by
              intro i' hi' j' hj'
              have := hrelz i' hi' j' hj'
              simp only [madd, zm, msmul] at this ⊢
              have e' : e + 1 - 1 = e := rfl
              rw [e'] at this; grind
            -- the shorter word `F^a T^b F`
            have hu_valid : A.valid x (nw a b ++ [false]) := by
              rw [valid_append]
              refine ⟨A.valid_nw a b x hval.1 hx (by omega), ?_⟩
              rw [A.fin_nw a b x hval.1, hz]; simp only [valid]; omega
            have hu_len : (nw a b ++ [false]).length = ℓ := by simp [nw]; omega
            have hu_fin : A.fin x (nw a b ++ [false]) = e := by
              rw [A.fin_append, A.fin_nw a b x hval.1, hz]; rfl
            obtain ⟨a', b', c', hab', hend', hρu⟩ := ih x _ hu_len hu_valid
            rw [hu_fin] at hρu hend'
            have hsnu := A.ρ_snoc x (nw a b) false (A.valid_nw a b x hval.1 hx (by omega))
            rw [A.fin_nw a b x hval.1, hz] at hsnu
            rw [show A.fin x (nw a b ++ [false]) = e from hu_fin] at hsnu
            have E4 : MEq (A.d x) (A.d e) (mmul (A.d (e + 1)) (A.ρ x (nw a b)) (A.dn e))
                (msmul c' (A.NF x a' b')) := by
              refine MEq.trans ?_ hρu
              refine MEq.trans ?_ hsnu.symm
              exact mmul_congr (MEq.refl _ _ _) (mmul_one _ _ _).symm
            -- NF · up = NF with one more T
            have E7 : MEq (A.d x) (A.d (e + 1)) (mmul (A.d e) (A.NF x a' b') (A.up e))
                (A.NF x a' (b' + 1)) := by
              by_cases ha' : a' ≤ x
              · have he : x - a' + b' = e := by omega
                have := A.NF_T x a' b' ha' hx (by omega)
                rw [he] at this
                refine MEq.trans ?_ this
                exact mmul_congr (MEq.refl _ _ _) (mmul_one _ _ _).symm
              · have z1 : A.NF x a' b' = zm := by unfold NF; rw [if_neg (by omega)]
                have z2 : A.NF x a' (b' + 1) = zm := by unfold NF; rw [if_neg (by omega)]
                rw [z1, z2, mmul_zm_left]; exact MEq.refl _ _ _
            refine ⟨a', b' + 1, c * (-1) * c', by omega, by rw [fin_one_F]; omega, ?_⟩
            rw [hfz]
            refine MEq.trans E1 ?_
            refine MEq.trans (msmul_meq c (mmul_congr (MEq.refl _ _ _) hr)) ?_
            rw [mmul_smul_right, ← mmul_assoc, msmul_msmul]
            refine MEq.trans (msmul_meq _ (mmul_congr E4 (MEq.refl _ _ _))) ?_
            rw [mmul_smul_left, msmul_msmul]
            exact msmul_meq _ E7
      · -- appended `T`
        refine ⟨a, b + 1, c, by omega, by rw [fin_one_T]; omega, ?_⟩
        refine MEq.trans hstep (msmul_meq c ?_)
        rw [fin_one_T, hya]
        have hN : x - a + b + 1 < A.N := by have := hv'.2; simp only [valid] at this; omega
        exact A.NF_T x a b hval.1 hx hN
    · -- the normal word is invalid: everything vanishes
      have hz : A.NF x a b = zm := by unfold NF; rw [if_neg hval]
      rw [hz, mmul_zm_left] at hstep
      cases l
      · refine ⟨a + 1, b, 0, by omega, ?_, ?_⟩
        · have : A.fin y [false] = y - 1 := rfl
          have hy1 : 0 < y := by have := hv'.2; simp only [valid] at this; omega
          rw [this]; omega
        · intro i hi j hj; rw [hstep i hi j hj]; simp only [msmul, zm]; grind
      · refine ⟨a, b + 1, 0, by omega, by rw [fin_one_T]; omega, ?_⟩
        intro i hi j hj; rw [hstep i hi j hj]; simp only [msmul, zm]; grind

/-- Valid normal words are short. -/
theorem NF_long (x a b : Nat) (h : 2 * A.N ≤ a + b + 1) : A.NF x a b = (zm : Mat R) := by
  unfold NF; rw [if_neg (by omega)]

/-- **Preprojective vanishing for chains**: every valid word with at least `2N - 1` letters has
zero matrix. -/
theorem long_zero (hA : A.Flat) (x : Nat) (w : List Bool) (hv : A.valid x w)
    (hl : 2 * A.N ≤ w.length + 1) : MEq (A.d x) (A.d (A.fin x w)) (A.ρ x w) zm := by
  obtain ⟨a, b, c, hab, _, hρ⟩ := A.normal hA w.length x w rfl hv
  rw [A.NF_long x a b (by omega)] at hρ
  intro i hi j hj; rw [hρ i hi j hj]; simp only [msmul, zm]; grind

end ARep

end

end N2.HW
