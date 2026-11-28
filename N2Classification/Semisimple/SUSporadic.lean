import N2Classification.Semisimple.SULift

/-!
# All-`SU` contents at all ranks: the complete list of hypers

`su_classify`: in a conformal content of `⊕_{i<k} 𝔰𝔲(Nᵢ)` (any `k`, any `Nᵢ ≥ 2`) every hyper is

1. decorated quiver matter (`SUDMatter`): a bifundamental, adjoint, fundamental, `Λ²` or `S²`
   (or conjugates) — the shifted balance `sud_conformal_iff` and the classification
   `sud_quiver_classification` apply to these; or
2. `Λ³` or `Λ³̄` of an `SU(6)`, `SU(7)` or `SU(8)` node (`lam3W`; half-hypers only for `SU(6)`); or
3. a 2-gon of [BT] Table 3 between two nodes of rank `≤ 12` which is not a bifundamental
   (by the table: `SU(4)`'s `Λ²` with `□` of `SU(2), SU(3), SU(4)`, `SU(2)`'s `adj ⊗ □` and
   `SU(3)`'s `adj ⊗ □` of `SU(2)` (half-hypers)); or
4. the `SU(2)³` trifundamental (3-gon of [BT] Table 4).

The single-node part at rank `≤ 12` comes from the Phase 1 certificates (`cert_irreps`: every
`R` with `wt R ≤ target` is in the certificate's list), checked against `sudW`/`lam3W` by the
kernel (`small_irreps`).

`su3_su2_isolated`: [BT]'s isolated `SU(3) × SU(2)` theory with one half-hyper in `(8, 2)` is
conformal; so case 3 does occur.
-/

namespace N2
namespace Semisimple

/-- `Λ³` (`s = false`) or `Λ³̄` (`s = true`) of `SU(n+1)`. -/
def lam3W (n : Nat) (s : Bool) : List Nat := if s then w1 n (n - 3) 1 else w1 n 2 1

/-- The node-local weights of `SUDMatter` at a node of rank `n`. -/
def sudW (n : Nat) : List (List Nat) :=
  [fw n false, fw n true, adjW n, symW n false, symW n true] ++
    (if 3 ≤ n then [asymW n false, asymW n true] else [])

/-- The Phase 1 certificates of `SU(2), …, SU(13)`. -/
def certSU : Nat → Certificate
  | 1 => certA1 | 2 => certA2 | 3 => certA3 | 4 => certA4 | 5 => certA5 | 6 => certA6
  | 7 => certA7 | 8 => certA8 | 9 => certA9 | 10 => certA10 | 11 => certA11 | 12 => certA12
  | _ => certA1

theorem certSU_check (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 12) : (certSU n).check (A n) = true := by
  match n, h1, h2 with
  | 1, _, _ => exact A1lit_eq ▸ certA1_check
  | 2, _, _ => exact A2lit_eq ▸ certA2_check
  | 3, _, _ => exact A3lit_eq ▸ certA3_check
  | 4, _, _ => exact A4lit_eq ▸ certA4_check
  | 5, _, _ => exact A5lit_eq ▸ certA5_check
  | 6, _, _ => exact A6lit_eq ▸ certA6_check
  | 7, _, _ => exact A7lit_eq ▸ certA7_check
  | 8, _, _ => exact A8lit_eq ▸ certA8_check
  | 9, _, _ => exact A9lit_eq ▸ certA9_check
  | 10, _, _ => exact A10lit_eq ▸ certA10_check
  | 11, _, _ => exact A11lit_eq ▸ certA11_check
  | 12, _, _ => exact A12lit_eq ▸ certA12_check

/-- The admissible irreps of `SU(2), …, SU(13)` are `SUDMatter` weights or `Λ³`, `Λ³̄` of
`SU(6), SU(7), SU(8)`. -/
theorem small_irreps (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 12) :
    ∀ w ∈ (certSU n).irreps, w ∈ sudW n ∨
      ((n = 5 ∨ n = 6 ∨ n = 7) ∧ (w = lam3W n false ∨ w = lam3W n true)) := by
  match n, h1, h2 with
  | 1, _, _ => decide
  | 2, _, _ => decide
  | 3, _, _ => decide
  | 4, _, _ => decide
  | 5, _, _ => decide
  | 6, _, _ => decide
  | 7, _, _ => decide
  | 8, _, _ => decide
  | 9, _, _ => decide
  | 10, _, _ => decide
  | 11, _, _ => decide
  | 12, _, _ => decide

theorem pseudoreal_symW (n : Nat) (hn : 1 ≤ n) (s : Bool) : (A n).pseudoreal (symW n s) = false := by
  match n, hn with
  | 1, _ => cases s <;> decide
  | 2, _ => cases s <;> decide
  | 3, _ => cases s <;> decide
  | j + 4, _ =>
    cases s
    · exact pseudoreal_first j 2 (by omega)
    · show (A (j + 4)).pseudoreal (w1 (j + 4) (j + 4 - 1) 2) = false
      rw [show j + 4 - 1 = j + 3 by omega]; exact pseudoreal_last j 2 (by omega)

theorem pseudoreal_asymW (n : Nat) (hn : 3 ≤ n) (s : Bool) :
    (A n).pseudoreal (asymW n s) = false := by
  match n, hn with
  | 3, _ => cases s <;> decide
  | j + 4, _ =>
    cases s
    · exact pseudoreal_second j
    · show (A (j + 4)).pseudoreal (w1 (j + 4) (j + 4 - 2) 1) = false
      rw [show j + 4 - 2 = j + 2 by omega]; exact pseudoreal_penult j

section
variable {k : Nat} {ns : Nat → Nat}

/-- **Single-node hypers at rank `≤ 12`.** -/
theorem su_single_small (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) {h : SHyper} (hh : h ∈ c)
    {p : Nat} (hcp : charged (suG k ns) h = [p]) (hsmall : ns p ≤ 12) :
    (∃ m : SUDMatter, m.WF k ns ∧ m.toHyper k ns = h) ∨
      ((ns p = 5 ∨ ns p = 6 ∨ ns p = 7) ∧ ∃ s, wAt h p = lam3W (ns p) s) := by
  have hvh := hv h hh
  have hp : p < k := charged_lt (by rw [hcp]; simp)
  have hz := zero_of_charged_single hcp
  have hn1 := hns p hp
  have hb : mulH h * (A (ns p)).ind (wAt h p) ≤ (A (ns p)).target := by
    have := contribAt_le_target hc hh (by rw [suG_length]; exact hp)
    unfold contribAt at this
    rw [dimExcept_one h hz, fac_suG ns hp, Nat.mul_one] at this
    unfold targetAt at this; rw [fac_suG ns hp] at this
    exact this
  have hlen := su_len hvh (by rw [suG_length]; exact hp) (fac_suG ns hp)
  have hntp := (mem_charged.mp (show p ∈ charged (suG k ns) h by rw [hcp]; simp)).2
  have hne := su_ne (fac_suG ns hp) hntp
  have hwt : (A (ns p)).wt (wAt h p) ≤ (A (ns p)).target := by
    unfold SimpleData.wt
    split
    · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (one_le_mulH h)) hb
    · rename_i hpr
      have hhalf : h.half = false :=
        half_false_single hvh hp hz (by simpa using hpr)
      have : mulH h = 2 := by unfold mulH; rw [hhalf]; rfl
      rwa [this] at hb
  have hmem := cert_irreps (certSU_check (ns p) hn1 hsmall) (wAt h p)
    (by rw [rank_A]; exact hlen) (by rw [zeroW_A]; exact hne) hwt
  have hpr : ∀ w, wAt h p = w → (A (ns p)).pseudoreal w = false → h.half = false :=
    fun w hw hpw => half_false_single hvh hp hz (by rw [hw]; exact hpw)
  rcases small_irreps (ns p) hn1 hsmall _ hmem with hs | ⟨h567, hl⟩
  · left
    simp only [sudW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (e | e | e | e | e) | hs
    · refine ⟨.base (.fund p false h.half), hp, ?_⟩
      rw [single_eq hvh hz (fun n => fw n false) e]; rfl
    · refine ⟨.base (.fund p true h.half), hp, ?_⟩
      rw [single_eq hvh hz (fun n => fw n true) e]; rfl
    · by_cases hn2 : 2 ≤ ns p
      · have ea : wAt h p = (A (ns p)).adjoint := by rw [e, adjoint_A _ hn2]
        refine ⟨.base (.adj p), hp, ?_⟩
        rw [single_eq hvh hz (fun n => (A n).adjoint) ea,
          hpr _ ea (pseudoreal_adjoint_A _ hn1)]; rfl
      · have e1 : ns p = 1 := by omega
        have ef : wAt h p = fw (ns p) false := by rw [e, e1]; decide
        refine ⟨.base (.fund p false h.half), hp, ?_⟩
        rw [single_eq hvh hz (fun n => fw n false) ef]; rfl
    · refine ⟨.sym p false, hp, ?_⟩
      rw [single_eq hvh hz (fun n => symW n false) e, hpr _ e (pseudoreal_symW _ hn1 _)]; rfl
    · refine ⟨.sym p true, hp, ?_⟩
      rw [single_eq hvh hz (fun n => symW n true) e, hpr _ e (pseudoreal_symW _ hn1 _)]; rfl
    · by_cases h3 : 3 ≤ ns p
      · simp only [h3, if_true, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with e | e
        · refine ⟨.asym p false, ⟨hp, h3⟩, ?_⟩
          rw [single_eq hvh hz (fun n => asymW n false) e,
            hpr _ e (pseudoreal_asymW _ h3 _)]; rfl
        · refine ⟨.asym p true, ⟨hp, h3⟩, ?_⟩
          rw [single_eq hvh hz (fun n => asymW n true) e,
            hpr _ e (pseudoreal_asymW _ h3 _)]; rfl
      · simp [h3] at hs
  · right
    refine ⟨h567, ?_⟩
    rcases hl with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩

/-- **The hypers of a conformal all-`SU` content, all ranks.** -/
theorem su_classify (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) {h : SHyper} (hh : h ∈ c) :
    (∃ m : SUDMatter, m.WF k ns ∧ m.toHyper k ns = h) ∨
    (∃ p, charged (suG k ns) h = [p] ∧ (ns p = 5 ∨ ns p = 6 ∨ ns p = 7) ∧
      ∃ s, wAt h p = lam3W (ns p) s) ∨
    (∃ p q, charged (suG k ns) h = [p, q] ∧ ns p ≤ 12 ∧ ns q ≤ 12 ∧
      ¬ (IsFund (ns p) (wAt h p) ∧ IsFund (ns q) (wAt h q)) ∧
      btPairOK (.A (ns p)) (wAt h p) (.A (ns q)) (wAt h q) h.half = true) ∨
    (∃ p q r, charged (suG k ns) h = [p, q, r] ∧ ns p ≤ 3 ∧ ns q ≤ 3 ∧ ns r ≤ 3 ∧
      btTripleOK (.A (ns p)) (wAt h p) (.A (ns q)) (wAt h q) (.A (ns r)) (wAt h r)
        h.half = true) := by
  rcases su_lift hns c hv hc hh with H | Hs
  · exact .inl H
  rcases su_hyper_cases hns c hv hc hh with ⟨p, hcp, _⟩ | ⟨p, q, hcp, hbt⟩ | ⟨p, q, r, hcp, hbt⟩
  · rcases su_single_small hns c hv hc hh hcp (Hs p (by rw [hcp]; simp)) with H | H
    · exact .inl H
    · exact .inr (.inl ⟨p, hcp, H⟩)
  · by_cases hf : IsFund (ns p) (wAt h p) ∧ IsFund (ns q) (wAt h q)
    · obtain ⟨m, hm, hmh⟩ := su_lift_baf hns (hv h hh) (.inr ⟨p, q, hcp, hf.1, hf.2⟩)
      exact .inl ⟨.base m, hm, hmh⟩
    · exact .inr (.inr (.inl ⟨p, q, hcp, Hs p (by rw [hcp]; simp), Hs q (by rw [hcp]; simp),
        hf, hbt⟩))
  · have hvh := hv h hh
    have hnd := nodup_charged (gs := suG k ns) h
    rw [hcp] at hnd
    have hpq : p ≠ q := fun e => by subst e; simp at hnd
    have hpr : p ≠ r := fun e => by subst e; simp at hnd
    have hqr : q ≠ r := fun e => by subst e; simp at hnd
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    have hr : r < k := charged_lt (by rw [hcp]; simp)
    have hl : ∀ x < k, x < (suG k ns).length := fun x hx => by rw [suG_length]; exact hx
    have hnt : ∀ x, x ∈ charged (suG k ns) h → ¬ TrivAt (suG k ns) h x :=
      fun x hx => (mem_charged.mp hx).2
    obtain ⟨s1, s2, s3⟩ := su_triple_small (wf_suG ns) hc hh hvh (hl p hp) (hl q hq) (hl r hr)
      hpq hpr hqr (fac_suG ns hp) (fac_suG ns hq) (fac_suG ns hr) (hns p hp) (hns q hq)
      (hns r hr) (hnt p (by rw [hcp]; simp)) (hnt q (by rw [hcp]; simp))
      (hnt r (by rw [hcp]; simp))
    exact .inr (.inr (.inr ⟨p, q, r, hcp, s1, s2, s3, hbt⟩))

end

/-! ## The non-bifundamental 2-gons between `SU` factors, explicitly -/

/-- The 2-gons of [BT] Table 3 between `SU` factors which are not bifundamentals:
`SU(2)`'s `adj ⊗ □` of `SU(2)`; `SU(3)`'s `adj ⊗ □` of `SU(2)`; `SU(4)`'s `Λ² ⊗ □` of `SU(2)`
(half or full); `SU(4)`'s `Λ² ⊗ □` of `SU(3)` or `SU(4)` (full). -/
def SporPair (na : Nat) (wa : List Nat) (nb : Nat) (wb : List Nat) (half : Bool) : Prop :=
  (na = 1 ∧ wa = [2] ∧ nb = 1 ∧ wb = [1]) ∨
  (na = 2 ∧ wa = [1, 1] ∧ nb = 1 ∧ wb = [1]) ∨
  (na = 3 ∧ wa = [0, 1, 0] ∧ nb = 1 ∧ wb = [1]) ∨
  (na = 3 ∧ wa = [0, 1, 0] ∧ (nb = 2 ∨ nb = 3) ∧ IsFund nb wb ∧ half = false)

theorem mem_roles_A {n : Nat} {w : List Nat} {r : Role} (h : r ∈ roles (.A n) w) :
    (r = .suF (n + 1) ∧ IsFund n w) ∨ (r = .uspF 1 ∧ n = 1 ∧ w = [1]) ∨
    (r = .soV 3 ∧ n = 1 ∧ w = [2]) ∨ (r = .soV 6 ∧ n = 3 ∧ w = [0, 1, 0]) ∨
    (r = .su3Adj ∧ n = 2 ∧ w = [1, 1]) := by
  simp only [roles, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · by_cases hc : w = ω n 0 ∨ w = ω n (n - 1)
    · rw [if_pos hc] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      refine .inl ⟨h, ?_⟩
      rcases hc with e | e
      · exact .inl (by rw [e]; rfl)
      · exact .inr (by rw [e]; rfl)
    · rw [if_neg hc] at h; simp at h
  · by_cases hc : n = 1 ∧ w = [1]
    · rw [if_pos hc] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr (.inl ⟨h, hc⟩)
    · rw [if_neg hc] at h; simp at h
  · by_cases hc : n = 1 ∧ w = [2]
    · rw [if_pos hc] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr (.inr (.inl ⟨h, hc⟩))
    · rw [if_neg hc] at h; simp at h
  · by_cases hc : n = 3 ∧ w = [0, 1, 0]
    · rw [if_pos hc] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr (.inr (.inr (.inl ⟨h, hc⟩)))
    · rw [if_neg hc] at h; simp at h
  · by_cases hc : n = 2 ∧ w = [1, 1]
    · rw [if_pos hc] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr (.inr (.inr (.inr ⟨h, hc⟩)))
    · rw [if_neg hc] at h; simp at h

theorem isFund_A1 : IsFund 1 [1] := .inl (by decide)

/-- **Explicit [BT] Table 3 for `SU × SU`.** -/
theorem btPairOK_A_cases {na nb : Nat} (hna : 1 ≤ na) (hnb : 1 ≤ nb) {wa wb : List Nat}
    {half : Bool} (h : btPairOK (.A na) wa (.A nb) wb half = true) :
    (IsFund na wa ∧ IsFund nb wb) ∨ SporPair na wa nb wb half ∨ SporPair nb wb na wa half := by
  unfold btPairOK at h
  obtain ⟨ra, hra, h1⟩ := List.any_eq_true.mp h
  obtain ⟨rb, hrb, hcond⟩ := List.any_eq_true.mp h1
  have fa := mem_roles_A hra
  have fb := mem_roles_A hrb
  clear h h1 hra hrb
  unfold SporPair
  rcases fa with ⟨rfl, fa⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases fb with ⟨rfl, fb⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp [btHalf, btFull] at hcond <;>
  first
  | (exfalso; simp_all; done)
  | (exfalso; omega)
  | exact .inl ⟨fa, fb⟩
  | exact .inl ⟨fa, isFund_A1⟩
  | exact .inl ⟨isFund_A1, fb⟩
  | exact .inl ⟨isFund_A1, isFund_A1⟩
  | (right; left; simp; done)
  | (right; right; simp; done)
  | (right; left; right; right; right; exact ⟨rfl, rfl, by omega, fb, hcond.1⟩)
  | (right; right; right; right; right; exact ⟨rfl, rfl, by omega, fa, hcond.1⟩)

theorem isU_roles_A {n : Nat} {w : List Nat} {r : Role} (h : r ∈ roles (.A n) w) :
    isU2 r = false ∧ (isU1 r = true → n = 1 ∧ w = [1]) := by
  rcases mem_roles_A h with ⟨rfl, _⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    simp_all [isU1, isU2]

/-- **Explicit [BT] Table 4 for `SU` factors**: the `SU(2)³` trifundamental. -/
theorem btTripleOK_A {na nb nd : Nat} {wa wb wd : List Nat} {half : Bool}
    (h : btTripleOK (.A na) wa (.A nb) wb (.A nd) wd half = true) :
    na = 1 ∧ wa = [1] ∧ nb = 1 ∧ wb = [1] ∧ nd = 1 ∧ wd = [1] := by
  unfold btTripleOK at h
  obtain ⟨ra, hra, h1⟩ := List.any_eq_true.mp h
  obtain ⟨rb, hrb, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨rd, hrd, h3⟩ := List.any_eq_true.mp h2
  obtain ⟨a2, a1⟩ := isU_roles_A hra
  obtain ⟨b2, b1⟩ := isU_roles_A hrb
  obtain ⟨d2, d1⟩ := isU_roles_A hrd
  simp only [a2, b2, d2, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_eq_true] at h3
  obtain ⟨⟨ea, eb⟩, ed⟩ := h3
  obtain ⟨x1, x2⟩ := a1 ea
  obtain ⟨y1, y2⟩ := b1 eb
  obtain ⟨z1, z2⟩ := d1 ed
  exact ⟨x1, x2, y1, y2, z1, z2⟩

section
variable {k : Nat} {ns : Nat → Nat}

/-- **The hypers of a conformal all-`SU` content, explicitly** (all ranks, any number of
nodes): decorated quiver matter; `Λ³`/`Λ³̄` of `SU(6), SU(7), SU(8)`; one of the
non-bifundamental 2-gons `SporPair`; or the `SU(2)³` trifundamental. -/
theorem su_classify_explicit (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) {h : SHyper} (hh : h ∈ c) :
    (∃ m : SUDMatter, m.WF k ns ∧ m.toHyper k ns = h) ∨
    (∃ p, charged (suG k ns) h = [p] ∧ (ns p = 5 ∨ ns p = 6 ∨ ns p = 7) ∧
      ∃ s, wAt h p = lam3W (ns p) s) ∨
    (∃ p q, charged (suG k ns) h = [p, q] ∧
      (SporPair (ns p) (wAt h p) (ns q) (wAt h q) h.half ∨
        SporPair (ns q) (wAt h q) (ns p) (wAt h p) h.half)) ∨
    (∃ p q r, charged (suG k ns) h = [p, q, r] ∧ ns p = 1 ∧ ns q = 1 ∧ ns r = 1 ∧
      wAt h p = [1] ∧ wAt h q = [1] ∧ wAt h r = [1]) := by
  rcases su_classify hns c hv hc hh with H | H | ⟨p, q, hcp, _, _, hnf, hbt⟩ | ⟨p, q, r, hcp, _, _, _, hbt⟩
  · exact .inl H
  · exact .inr (.inl H)
  · have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    rcases btPairOK_A_cases (hns p hp) (hns q hq) hbt with hf | hs | hs
    · exact absurd hf hnf
    · exact .inr (.inr (.inl ⟨p, q, hcp, .inl hs⟩))
    · exact .inr (.inr (.inl ⟨p, q, hcp, .inr hs⟩))
  · obtain ⟨x1, x2, y1, y2, z1, z2⟩ := btTripleOK_A hbt
    exact .inr (.inr (.inr ⟨p, q, r, hcp, x1, y1, z1, x2, y2, z2⟩))

end

/-! ## The content as a decorated quiver plus sporadic hypers -/

/-- The sporadic hypers of an all-`SU` content: `Λ³`/`Λ³̄` of `SU(6), SU(7), SU(8)`, the
non-bifundamental 2-gons `SporPair`, the `SU(2)³` trifundamental. -/
def SUSporadic (k : Nat) (ns : Nat → Nat) (h : SHyper) : Prop :=
  (∃ p, charged (suG k ns) h = [p] ∧ (ns p = 5 ∨ ns p = 6 ∨ ns p = 7) ∧
      ∃ s, wAt h p = lam3W (ns p) s) ∨
  (∃ p q, charged (suG k ns) h = [p, q] ∧
      (SporPair (ns p) (wAt h p) (ns q) (wAt h q) h.half ∨
        SporPair (ns q) (wAt h q) (ns p) (wAt h p) h.half)) ∨
  (∃ p q r, charged (suG k ns) h = [p, q, r] ∧ ns p = 1 ∧ ns q = 1 ∧ ns r = 1 ∧
      wAt h p = [1] ∧ wAt h q = [1] ∧ wAt h r = [1])

theorem split_content {k : Nat} {ns : Nat → Nat} {S : SHyper → Prop} :
    ∀ c : List SHyper, (∀ h ∈ c, (∃ m : SUDMatter, m.WF k ns ∧ m.toHyper k ns = h) ∨ S h) →
    ∃ ms : List SUDMatter, ∃ sp : List SHyper, (∀ m ∈ ms, m.WF k ns) ∧ (∀ h ∈ sp, S h) ∧
      (ms.map (SUDMatter.toHyper k ns) ++ sp).Perm c
  | [], _ => ⟨[], [], by simp, by simp, by simp⟩
  | h :: c, H => by
    obtain ⟨ms, sp, h1, h2, hp⟩ := split_content c (fun x hx => H x (List.mem_cons_of_mem _ hx))
    rcases H h List.mem_cons_self with ⟨m, hm, hmh⟩ | hs
    · refine ⟨m :: ms, sp, ?_, h2, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hm
        · exact h1 x hx
      · rw [List.map_cons, hmh, List.cons_append]; exact hp.cons h
    · refine ⟨ms, h :: sp, h1, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact h2 x hx
      · exact List.perm_middle.trans (hp.cons h)

/-- **All-`SU` conformal contents as decorated quivers with sporadic remainder** (all ranks,
any number of nodes). Up to reordering, the content is `ms.map toHyper ++ sp` with `ms`
decorated quiver matter and `sp` sporadic hypers, and at every node
`ind □ᵢ · (2 (A N)ᵢ + Fᵢ + 2(Nᵢ-2) asᵢ + 2(Nᵢ+2) syᵢ) + (sporadic contributions)ᵢ
  = 4 Nᵢ · ind □ᵢ`. -/
theorem su_shifted_balance {k : Nat} {ns : Nat → Nat} (hns : ∀ b < k, 1 ≤ ns b)
    (c : List SHyper) (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) :
    ∃ ms : List SUDMatter, ∃ sp : List SHyper, (∀ m ∈ ms, m.WF k ns) ∧
      (∀ h ∈ sp, SUSporadic k ns h) ∧ (ms.map (SUDMatter.toHyper k ns) ++ sp).Perm c ∧
      ∀ i < k, uA (ns i) * (2 * Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) +
          quivFD ms i + 2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i) +
        lsum (sp.map (contribAt (suG k ns) i)) = 4 * quivN ns i * uA (ns i) := by
  obtain ⟨ms, sp, h1, h2, hp⟩ := split_content (S := SUSporadic k ns) c (fun h hh =>
    (su_classify_explicit hns c hv hc hh).elim .inl .inr)
  refine ⟨ms, sp, h1, h2, hp, fun i hi => ?_⟩
  have H := hc i (by rw [suG_length]; exact hi)
  rw [← lsum_perm (hp.map (contribAt (suG k ns) i)), List.map_append, lsum_append,
    sud_load hns ms h1 hi] at H
  rw [H]; unfold targetAt; rw [fac_suG ns hi, target_A_uA _ (hns i hi), quivN]

/-! ## Non-vacuity -/

/-- [BT]'s isolated theory: `SU(3) × SU(2)` with one half-hyper in `(8, 2)` is conformal. -/
theorem su3_su2_isolated :
    Conformal (suG 2 fun i => if i = 0 then 2 else 1) [⟨[[1, 1], [1]], true⟩] ∧
    Valid (suG 2 fun i => if i = 0 then 2 else 1) ⟨[[1, 1], [1]], true⟩ := by
  unfold Conformal Valid Pseudoreal; decide

/-- Two `SU(2)³` trifundamental half-hypers are conformal. -/
example : Conformal (suG 3 fun _ => 1) [⟨[[1], [1], [1]], true⟩, ⟨[[1], [1], [1]], true⟩] ∧
    Valid (suG 3 fun _ => 1) ⟨[[1], [1], [1]], true⟩ := by
  unfold Conformal Valid Pseudoreal; decide

/-- `SU(6)` with a half-hyper in `Λ³` and nine fundamentals (`ℓ(Λ³) = 6`: `6 + 9·2 = 24`). -/
example : Conformal (suG 1 fun _ => 5)
      (⟨[[0, 0, 1, 0, 0]], true⟩ :: List.replicate 9 ⟨[[1, 0, 0, 0, 0]], false⟩) ∧
    Valid (suG 1 fun _ => 5) ⟨[[0, 0, 1, 0, 0]], true⟩ := by
  unfold Conformal Valid Pseudoreal; decide

end Semisimple
end N2
