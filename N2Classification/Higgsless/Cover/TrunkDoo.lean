import N2Classification.Higgsless.Cover.TrunkSk
import N2Classification.Higgsless.Witness.ParamChains

/-!
# `SO(8) – SO(8)` trunks with ends `SO(8)[SU(2), USp(4)…]`: the `D̃` chain (`trk_`)

For `L = 2k + 1`, the trunk `SO(8)[SU(2), USp(4)] – USp(6) – SO(8) – ⋯ – USp(6) – SO(8)[SU(2), USp(4)]`
contains the affine `D̃` chain with both ends `SO` (paper Figure `fig:chain`): `wDtoo3` for `k = 0`
and `pm_Dtoo k` (trunk insertion) for `k ≥ 1`, at ranks `2δ = (4; 4, 2, 2)`, which embed in the
actual ranks `(8; 6, 2, 4)`.  The `SO(4)` (resp. `SU(2)–SO(3)`) tail of the `USp(4)` is not used.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The certificate quiver, `L = 2k + 1`. -/
def trkDooBase : Nat → OSQ
  | 0 => wDtoo3Q
  | k + 1 => pm_DtooQ (k + 1)

def trkDooBaseW : (k : Nat) → Witness GI (trkDooBase k)
  | 0 => wDtoo3
  | k + 1 => pm_Dtoo (k + 1) (by omega)

theorem trkDooBase_wf : ∀ k, (trkDooBase k).WF
  | 0 => wDtoo3_wf
  | k + 1 => pm_DtooQ_wf (k + 1)

/-- Actual ranks. -/
def trkDooDim : Nat → Nat
  | 0 => 8 | 1 => 6 | 2 => 8 | 3 => 2 | 4 => 4 | 5 => 2 | 6 => 4
  | v + 7 => if v % 2 = 0 then 6 else 8

/-- The chain at its actual ranks. -/
def trkDooQ (k : Nat) : OSQ := { trkDooBase k with dim := trkDooDim }

theorem trkDooBase_ne (k : Nat) : (trkDooBase k).ne = 6 + 2 * k := by
  cases k with
  | zero => rfl
  | succ k => rw [trkDooBase, pm_DtooQ, insQ_ne]; rfl

theorem trkDooQ_ne (k : Nat) : (trkDooQ k).ne = 6 + 2 * k := trkDooBase_ne k

theorem trkDooBase_so (k v : Nat) (h : (trkDooBase k).so v = false) :
    (v < 7 ∧ ([true, false, true, false, false, false, false] : List Bool).getD v true = false) ∨
    (7 ≤ v ∧ (v - 7) % 2 = 0) := by
  cases k with
  | zero =>
    left
    change ([true, false, true, false, false, false, false] : List Bool).getD v true = false at h
    refine ⟨?_, h⟩
    refine Classical.byContradiction fun hv => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at h
    simp at h
  | succ k =>
    change (insQ wDtoo3Q 1 7 (k + 1)).so v = false at h
    simp only [insQ] at h
    split at h
    · exact Or.inl ⟨by omega, h⟩
    · right; refine ⟨by omega, ?_⟩; simp at h; omega

theorem trkDooBase_dim_le (k v : Nat) : (trkDooBase k).dim v ≤ trkDooDim v := by
  cases k with
  | zero =>
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | v + 7 => simp [trkDooBase, wDtoo3Q, mkQ]
  | succ k =>
    show (insQ wDtoo3Q 1 7 (k + 1)).dim v ≤ _
    simp only [insQ]
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | v + 7 =>
      simp only [show ¬ v + 7 < 7 by omega, if_false, Nat.add_sub_cancel, trkDooDim]
      have e1 : wDtoo3Q.dim (wDtoo3Q.esp 1) = 4 := by decide
      have e2 : wDtoo3Q.dim (wDtoo3Q.eso 1) = 4 := by decide
      rw [e1, e2]; split <;> omega

theorem trkDooQ_wf (k : Nat) : (trkDooQ k).WF := by
  have h := trkDooBase_wf k
  refine ⟨h.edge_types, fun v hv => ?_⟩
  change (trkDooBase k).so v = false at hv
  show trkDooDim v % 2 = 0
  rcases trkDooBase_so k v hv with ⟨h7, hv⟩ | ⟨h7, hv⟩
  · match v, h7, hv with
    | 0, _, hv => exact absurd hv (by decide)
    | 1, _, _ => decide
    | 2, _, hv => exact absurd hv (by decide)
    | 3, _, _ => decide
    | 4, _, _ => decide
    | 5, _, _ => decide
    | 6, _, _ => decide
  · match v, h7, hv with
    | v + 7, _, hv =>
      simp only [Nat.add_sub_cancel] at hv
      simp only [trkDooDim, if_pos hv]

def trkDooE (k : Nat) : Emb (trkDooBase k) (trkDooQ k) where
  φ := id
  ψ := id
  ψ_lt _ h := h
  ψ_inj _ _ _ _ h := h
  h_so _ _ := rfl
  h_sp _ _ := rfl
  φ_inj_so _ _ _ _ h := h
  φ_inj_sp _ _ _ _ h := h
  dim_le v := trkDooBase_dim_le k v

/-- **The `D̃` chain at actual ranks, every `k`.** -/
def trkDooW (k : Nat) : Witness GI (trkDooQ k) :=
  Witness.ofEmb (trkDooBase_wf k) (trkDooQ_wf k) (trkDooE k) (trkDooBaseW k)

/-! ## Edges of the chain quiver -/

theorem trkDoo_old (k : Nat) {e : Nat} (he : e < 6) :
    (trkDooQ k).eso e = ([0, 2, 0, 0, 2, 2] : List Nat).getD e 0 ∧
    (trkDooQ k).esp e = if e = 1 then (if k = 0 then 1 else 7) else
      ([1, 1, 3, 4, 5, 6] : List Nat).getD e 0 := by
  cases k with
  | zero =>
    match e, he with
    | 0, _ => exact ⟨rfl, rfl⟩ | 1, _ => exact ⟨rfl, rfl⟩ | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩ | 4, _ => exact ⟨rfl, rfl⟩ | 5, _ => exact ⟨rfl, rfl⟩
  | succ k =>
    have h6 : e < wDtoo3Q.ne := he
    refine ⟨insQ_eso_old wDtoo3Q 1 7 (k + 1) h6 |>.trans ?_, ?_⟩
    · match e, he with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    · by_cases h1 : e = 1
      · subst h1; rw [if_pos rfl, if_neg (by omega)]
        exact insQ_esp_e0 wDtoo3Q 1 7 (k + 1) (by decide)
      · rw [if_neg h1]
        refine (insQ_esp_old wDtoo3Q 1 7 (k + 1) h6 h1).trans ?_
        match e, he with
        | 0, _ => rfl | 1, _ => exact absurd rfl h1 | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
        | 5, _ => rfl

theorem trkDoo_new {k j : Nat} (hj : j < 2 * k) :
    (trkDooQ k).eso (6 + j) = 7 + (if j % 2 = 0 then j + 1 else j) ∧
    (trkDooQ k).esp (6 + j) = if j % 2 = 0 then 7 + j else
      (if j + 1 = 2 * k then 1 else 7 + j + 1) := by
  cases k with
  | zero => omega
  | succ k =>
    have a := insQ_eso_new wDtoo3Q 1 7 (k + 1) hj
    have b := insQ_esp_new wDtoo3Q 1 7 (k + 1) hj
    refine ⟨a.trans ?_, b.trans ?_⟩
    · rw [ie_fst]
    · rw [ie_snd]; rfl


/-! ## Placement on `trunk ea eb (2k + 1)` -/

/-- An `SO(8)` end with leaves `SU(2)` (node `1`, edge `0`) and `USp(4)` (node `2`, edge `1`). -/
structure TrkDEnd (x : Skeleton) : Prop where
  k0 : kindAt x 0 = .fac (.D 4)
  k1 : kindAt x 1 = .fac (.A 1)
  k2 : kindAt x 2 = .fac (.C 2)
  e0 : x.edges.getD 0 dE = ⟨0, 1, .V, .F, true⟩
  e1 : x.edges.getD 1 dE = ⟨0, 2, .V, .F, true⟩
  ne : 2 ≤ x.edges.length
  nn : 3 ≤ x.nodes.length

theorem trk_E1_DEnd : TrkDEnd trkE1 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
theorem trk_E4_DEnd : TrkDEnd trkE4 := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

def trkDooτ (n k : Nat) : Nat → Nat
  | 0 => 0 | 1 => n | 2 => n + 2 * k + 1 | 3 => 1 | 4 => 2 | 5 => n + 2 * k + 1 + 1
  | 6 => n + 2 * k + 1 + 2 | v + 7 => n + 2 * k - v

def trkDooσ (m k : Nat) : Nat → Nat
  | 0 => m + 0 | 1 => m + (2 * k + 1) | 2 => 0 | 3 => 1 | 4 => m + (2 * k + 1 + 1) + 0
  | 5 => m + (2 * k + 1 + 1) + 1 | e + 6 => m + (2 * k - e)

def trkDooFwd : Nat → Bool
  | 1 => false | e + 6 => e % 2 == 0 | _ => true

def trkDooρ : Nat → Role
  | 0 => .soV 8 | 1 => .uspF 3 | 2 => .soV 8 | 3 => .uspF 1 | 4 => .uspF 2 | 5 => .uspF 1
  | 6 => .uspF 2 | v + 7 => if v % 2 = 0 then .uspF 3 else .soV 8

def trkDooRep : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | v + 7 => v + 6

def trkDooKind : Nat → Kind
  | 0 => .fac (.D 4) | 1 => .fac (.C 3) | 2 => .fac (.D 4) | 3 => .fac (.A 1) | 4 => .fac (.C 2)
  | 5 => .fac (.A 1) | 6 => .fac (.C 2) | v + 7 => if v % 2 = 0 then .fac (.C 3) else .fac (.D 4)

theorem trk_lt_cases {k e : Nat} (he : e < 6 + 2 * k) : e < 6 ∨ ∃ j < 2 * k, e = j + 6 :=
  if h : e < 6 then Or.inl h else Or.inr ⟨e - 6, by omega, by omega⟩

section Place
variable {ea eb : Skeleton} (A : TrkDEnd ea) (B : TrkDEnd eb) (k : Nat)

include A B in
theorem trkDoo_kind {v : Nat} (hv : v < 7 + 2 * k) :
    kindAt (trunk ea eb (2 * k + 1)) (trkDooτ ea.nodes.length k v) = trkDooKind v := by
  have hn : 0 < ea.nodes.length := by have := A.nn; omega
  have hB0 : kindAt eb 0 = kc (2 * k + 1 + 1) := by
    rw [B.k0]; unfold kc; rw [if_pos (by omega)]
  have hch := fun (K : Nat) (hK : K ≤ 2 * k + 1 + 1) =>
    trk_kind_chain (ea := ea) (eb := eb) (L := 2 * k + 1) A.k0 hn hB0 hK
  match v, hv with
  | 0, _ => exact (trk_kind_left _ _ _ hn).trans A.k0
  | 1, _ =>
    show kindAt _ ea.nodes.length = .fac (.C 3); have := hch 1 (by omega); simpa [cpos, kc] using this
  | 2, _ =>
    have := trk_kind_right ea eb (2 * k + 1) 0
    rw [Nat.add_zero] at this; exact this.trans B.k0
  | 3, _ => show kindAt _ 1 = _; exact (trk_kind_left _ _ _ (by have := A.nn; omega)).trans A.k1
  | 4, _ => show kindAt _ 2 = _; exact (trk_kind_left _ _ _ (by have := A.nn; omega)).trans A.k2
  | 5, _ => exact (trk_kind_right ea eb (2 * k + 1) 1).trans B.k1
  | 6, _ => exact (trk_kind_right ea eb (2 * k + 1) 2).trans B.k2
  | v + 7, hv =>
    have := hch (2 * k + 1 - v) (by omega)
    have hc : cpos ea.nodes.length (2 * k + 1 - v) = ea.nodes.length + 2 * k - v := by
      unfold cpos; rw [if_neg (by omega)]; omega
    rw [hc] at this
    show kindAt _ (ea.nodes.length + 2 * k - v) = _
    rw [this]; simp only [trkDooKind]
    by_cases h : v % 2 = 0
    · rw [if_neg (by omega), if_pos h]
    · rw [if_pos (by omega), if_neg h]

/-- The skeleton edge of a pattern edge. -/
def trkDooEdge (n k : Nat) : Nat → Edge
  | 0 => ⟨0, n, .V, .F, true⟩
  | 1 => ⟨n + 2 * k, n + 2 * k + 1, .F, .V, true⟩
  | 2 => ⟨0, 1, .V, .F, true⟩
  | 3 => ⟨0, 2, .V, .F, true⟩
  | 4 => ⟨n + 2 * k + 1, n + 2 * k + 1 + 1, .V, .F, true⟩
  | 5 => ⟨n + 2 * k + 1, n + 2 * k + 1 + 2, .V, .F, true⟩
  | j + 6 => if j % 2 = 0 then ⟨n + 2 * k - j - 1, n + 2 * k - j, .V, .F, true⟩
    else ⟨n + 2 * k - j - 1, n + 2 * k - j, .F, .V, true⟩

include A B in
theorem trkDoo_sk {e : Nat} (he : e < 6 + 2 * k) :
    (trunk ea eb (2 * k + 1)).edges.getD (trkDooσ ea.edges.length k e) dE =
      trkDooEdge ea.nodes.length k e := by
  have hn : 0 < ea.nodes.length := by have := A.nn; omega
  rcases trk_lt_cases he with h6 | ⟨j, hj, rfl⟩
  · match e, h6 with
    | 0, _ =>
      show _ = (⟨0, ea.nodes.length, .V, .F, true⟩ : Edge)
      rw [trkDooσ, trk_edge_chain _ _ _ (by omega)]; rfl
    | 1, _ =>
      rw [trkDooσ, trk_edge_chain _ _ _ (by omega)]
      unfold chainE; rw [if_neg (by omega)]
      simp only [trkDooEdge, cpos]; rw [if_neg (by omega), if_neg (by omega)]
      congr 1 <;> omega
    | 2, _ => rw [trkDooσ, trk_edge_left _ _ _ (by have := A.ne; omega), A.e0]; rfl
    | 3, _ => rw [trkDooσ, trk_edge_left _ _ _ (by have := A.ne; omega), A.e1]; rfl
    | 4, _ =>
      rw [trkDooσ, trk_edge_right _ _ _ (by have := B.ne; omega), B.e0]
      simp only [shiftE, trkDooEdge]; congr 1 <;> omega
    | 5, _ =>
      rw [trkDooσ, trk_edge_right _ _ _ (by have := B.ne; omega), B.e1]
      simp only [shiftE, trkDooEdge]; congr 1 <;> omega
  · rw [trkDooσ, trk_edge_chain _ _ _ (by omega)]
    unfold chainE trkDooEdge
    simp only [cpos]
    rw [if_neg (by omega : ¬ 2 * k - j = 0), if_neg (by omega : ¬ 2 * k - j + 1 = 0)]
    by_cases h : j % 2 = 0
    · rw [if_pos (by omega), if_pos h]; congr 1 <;> omega
    · rw [if_neg (by omega), if_neg h]; congr 1 <;> omega

/-- Pattern ends at the skeleton ends `a`, `b` of the pattern edge `e`. -/
def trkDooPa (k e : Nat) : Nat := if trkDooFwd e then (trkDooQ k).eso e else (trkDooQ k).esp e
def trkDooPb (k e : Nat) : Nat := if trkDooFwd e then (trkDooQ k).esp e else (trkDooQ k).eso e

def trkDooPaV (k : Nat) : Nat → Nat
  | 0 => 0 | 1 => (if k = 0 then 1 else 7) | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 2
  | j + 6 => if j % 2 = 0 then j + 8 else (if j + 1 = 2 * k then 1 else j + 8)
def trkDooPbV : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | j + 6 => j + 7

theorem trkDoo_P {k e : Nat} (he : e < 6 + 2 * k) :
    trkDooPa k e = trkDooPaV k e ∧ trkDooPb k e = trkDooPbV e := by
  unfold trkDooPa trkDooPb
  rcases trk_lt_cases he with h6 | ⟨j, hj, rfl⟩
  · have ho := trkDoo_old k h6
    match e, h6 with
    | 0, _ => simp only [trkDooFwd, if_true] at ho ⊢; rw [ho.1, ho.2]; exact ⟨rfl, rfl⟩
    | 1, _ =>
      simp only [trkDooFwd, Bool.false_eq_true, if_false] at ho ⊢; rw [ho.1, ho.2]; exact ⟨rfl, rfl⟩
    | 2, _ => simp only [trkDooFwd, if_true] at ho ⊢; rw [ho.1, ho.2]; exact ⟨rfl, rfl⟩
    | 3, _ => simp only [trkDooFwd, if_true] at ho ⊢; rw [ho.1, ho.2]; exact ⟨rfl, rfl⟩
    | 4, _ => simp only [trkDooFwd, if_true] at ho ⊢; rw [ho.1, ho.2]; exact ⟨rfl, rfl⟩
    | 5, _ => simp only [trkDooFwd, if_true] at ho ⊢; rw [ho.1, ho.2]; exact ⟨rfl, rfl⟩
  · have hn := trkDoo_new (k := k) hj
    rw [show (6 + j) = j + 6 by omega] at hn
    simp only [trkDooFwd, trkDooPaV, trkDooPbV]
    by_cases h : j % 2 = 0
    · have : (j % 2 == 0) = true := by simp [h]
      simp only [this, if_true, hn.1, hn.2, if_pos h]
      exact ⟨by omega, by omega⟩
    · have : (j % 2 == 0) = false := by simp [h]
      simp only [this, Bool.false_eq_true, if_false, hn.1, hn.2, if_neg h]
      refine ⟨?_, by omega⟩
      split <;> omega

def trkDooSo : Nat → Bool
  | 0 => true | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | 6 => false
  | v + 7 => v % 2 == 1

theorem trkDooQ_so {v : Nat} (hv : v < 7 + 2 * k) : (trkDooQ k).so v = trkDooSo v := by
  cases k with
  | zero =>
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    | 6, _ => rfl
  | succ k =>
    show (insQ wDtoo3Q 1 7 (k + 1)).so v = _
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    | 6, _ => rfl
    | v + 7, _ => simp only [insQ, show ¬ (v + 7 < 7) by omega, if_false, trkDooSo]; simp

theorem trkDoo_sd {v : Nat} (hv : v < 7 + 2 * k) :
    cov_roleSD (trkDooρ v) = some ((trkDooQ k).so v, (trkDooQ k).dim v) := by
  rw [trkDooQ_so k hv]
  show _ = some (_, trkDooDim v)
  match v with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | v + 7 =>
    simp only [trkDooρ, trkDooSo, trkDooDim]
    by_cases h : v % 2 = 0
    · simp [h, cov_roleSD]
    · have : v % 2 = 1 := by omega
      simp [this, cov_roleSD]

theorem trkDoo_edge_facts {e : Nat} (he : e < 6 + 2 * k) (n : Nat) :
    (trkDooEdge n k e).half = true ∧
    (trkDooEdge n k e).a = trkDooτ n k (trkDooPaV k e) ∧
    (trkDooEdge n k e).b = trkDooτ n k (trkDooPbV e) ∧
    trkDooPaV k e < 7 + 2 * k ∧ trkDooPbV e < 7 + 2 * k ∧
    (∃ ρ', roleOf (trkDooKind (trkDooPaV k e)) (trkDooEdge n k e).ra = some ρ' ∧
      trk_orth ρ' = trkDooρ (trkDooPaV k e)) ∧
    (∃ ρ', roleOf (trkDooKind (trkDooPbV e)) (trkDooEdge n k e).rb = some ρ' ∧
      trk_orth ρ' = trkDooρ (trkDooPbV e)) := by
  rcases trk_lt_cases he with h6 | ⟨j, hj, rfl⟩
  · match e, h6 with
    | 0, _ => exact ⟨rfl, rfl, rfl, by simp only [trkDooPaV]; omega, by simp only [trkDooPbV]; omega, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    | 1, _ =>
      by_cases hk : k = 0
      · subst hk
        exact ⟨rfl, rfl, rfl, by decide, by decide, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
      · simp only [trkDooPaV, if_neg hk]
        refine ⟨rfl, ?_, rfl, by omega, by simp only [trkDooPbV]; omega, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
        rfl
    | 2, _ => exact ⟨rfl, rfl, rfl, by simp only [trkDooPaV]; omega, by simp only [trkDooPbV]; omega, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    | 3, _ => exact ⟨rfl, rfl, rfl, by simp only [trkDooPaV]; omega, by simp only [trkDooPbV]; omega, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    | 4, _ => exact ⟨rfl, rfl, rfl, by simp only [trkDooPaV]; omega, by simp only [trkDooPbV]; omega, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    | 5, _ => exact ⟨rfl, rfl, rfl, by simp only [trkDooPaV]; omega, by simp only [trkDooPbV]; omega, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  · dsimp only [trkDooEdge, trkDooPaV, trkDooPbV]
    by_cases h : j % 2 = 0
    · rw [if_pos h, if_pos h]
      refine ⟨rfl, ?_, ?_, by omega, by omega, ⟨.soV 8, ?_, ?_⟩, ⟨.uspF 3, ?_, ?_⟩⟩
      · show n + 2 * k - j - 1 = n + 2 * k - (j + 1); omega
      · rfl
      · simp only [trkDooKind]; rw [if_neg (by omega)]; rfl
      · simp only [trkDooρ]; rw [if_neg (by omega)]; rfl
      · simp only [trkDooKind]; rw [if_pos h]; rfl
      · simp only [trkDooρ]; rw [if_pos h]; rfl
    · rw [if_neg h, if_neg h]
      have hp : (j + 1) % 2 = 0 := by omega
      by_cases hl : j + 1 = 2 * k
      · rw [if_pos hl]
        refine ⟨rfl, ?_, rfl, by omega, by omega, ⟨.uspF 3, rfl, rfl⟩, ⟨.soV 8, ?_, ?_⟩⟩
        · show n + 2 * k - j - 1 = n; omega
        · simp only [trkDooKind]; rw [if_neg h]; rfl
        · simp only [trkDooρ]; rw [if_neg h]; rfl
      · rw [if_neg hl]
        refine ⟨rfl, ?_, rfl, by omega, by omega, ⟨.uspF 3, ?_, ?_⟩, ⟨.soV 8, ?_, ?_⟩⟩
        · show n + 2 * k - j - 1 = n + 2 * k - (j + 1); omega
        · simp only [trkDooKind]; rw [if_pos hp]; rfl
        · simp only [trkDooρ]; rw [if_pos hp]; rfl
        · simp only [trkDooKind]; rw [if_neg h]; rfl
        · simp only [trkDooρ]; rw [if_neg h]; rfl

theorem trkDoo_eso_mem {e : Nat} :
    (trkDooQ k).eso e = trkDooPa k e ∨ (trkDooQ k).eso e = trkDooPb k e := by
  unfold trkDooPa trkDooPb; cases trkDooFwd e <;> simp

theorem trkDoo_esp_mem {e : Nat} :
    (trkDooQ k).esp e = trkDooPa k e ∨ (trkDooQ k).esp e = trkDooPb k e := by
  unfold trkDooPa trkDooPb; cases trkDooFwd e <;> simp

theorem trkDoo_σ_lt {e : Nat} (he : e < 6 + 2 * k) (m : Nat) :
    trkDooσ m k e < m + (2 * k + 1 + 1) + 2 ∧ (e < 2 ∨ 2 ≤ e → True) := by
  refine ⟨?_, fun _ => trivial⟩
  rcases trk_lt_cases he with h6 | ⟨j, hj, rfl⟩
  · match e, h6 with
    | 0, _ => simp only [trkDooσ]; omega
    | 1, _ => simp only [trkDooσ]; omega
    | 2, _ => simp only [trkDooσ]; omega
    | 3, _ => simp only [trkDooσ]; omega
    | 4, _ => simp only [trkDooσ]; omega
    | 5, _ => simp only [trkDooσ]; omega
  · simp only [trkDooσ]; omega

include A B in
/-- **The `D̃` chain placed on the trunk.** -/
def trk_DooPat : TrkPat (trunk ea eb (2 * k + 1)) (trkDooQ k) where
  nV := 7 + 2 * k
  τ := trkDooτ ea.nodes.length k
  σ := trkDooσ ea.edges.length k
  fwd := trkDooFwd
  ρ := trkDooρ
  rep := trkDooRep
  wf := trkDooQ_wf k
  bnd e he := by
    rw [trkDooQ_ne] at he
    have hP := trkDoo_P he
    have hF := trkDoo_edge_facts k he 0
    have ha : trkDooPa k e < 7 + 2 * k := by rw [hP.1]; exact hF.2.2.2.1
    have hb : trkDooPb k e < 7 + 2 * k := by rw [hP.2]; exact hF.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · rcases trkDoo_eso_mem k (e := e) with h | h <;> rw [h] <;> assumption
    · rcases trkDoo_esp_mem k (e := e) with h | h <;> rw [h] <;> assumption
  nlt v hv := by
    rw [trk_nodes_len]
    have := B.nn
    rcases Nat.lt_or_ge v 7 with h7 | h7
    · match v, h7 with
      | 0, _ => simp only [trkDooτ]; omega
      | 1, _ => simp only [trkDooτ]; omega
      | 2, _ => simp only [trkDooτ]; omega
      | 3, _ => simp only [trkDooτ]; have := A.nn; omega
      | 4, _ => simp only [trkDooτ]; have := A.nn; omega
      | 5, _ => simp only [trkDooτ]; omega
      | 6, _ => simp only [trkDooτ]; omega
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 7 := ⟨v - 7, by omega⟩
      simp only [trkDooτ]; omega
  kind v hv := by
    rw [trkDoo_kind A B k hv]
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | w + 7 => simp only [trkDooKind]; split <;> decide
  sd v hv := trkDoo_sd k hv
  elt e he := by
    rw [trkDooQ_ne] at he
    rw [trk_edges_len]; have := B.ne; have := (trkDoo_σ_lt k he ea.edges.length).1; omega
  eh e he := by
    rw [trkDooQ_ne] at he
    rw [trkDoo_sk A B k he]; exact (trkDoo_edge_facts k he _).1
  ea e he := by
    rw [trkDooQ_ne] at he
    rw [trkDoo_sk A B k he, (trkDoo_edge_facts k he _).2.1, ← (trkDoo_P he).1]; rfl
  eb e he := by
    rw [trkDooQ_ne] at he
    rw [trkDoo_sk A B k he, (trkDoo_edge_facts k he _).2.2.1, ← (trkDoo_P he).2]; rfl
  ra e he := by
    rw [trkDooQ_ne] at he
    have hF := trkDoo_edge_facts k he ea.edges.length
    rw [trkDoo_sk A B k he, (trkDoo_edge_facts k he _).2.1, trkDoo_kind A B k hF.2.2.2.1]
    obtain ⟨ρ', h1, h2⟩ := (trkDoo_edge_facts k he ea.nodes.length).2.2.2.2.2.1
    refine ⟨ρ', h1, ?_⟩
    rw [h2, ← (trkDoo_P he).1]; rfl
  rb e he := by
    rw [trkDooQ_ne] at he
    have hF := trkDoo_edge_facts k he ea.edges.length
    rw [trkDoo_sk A B k he, (trkDoo_edge_facts k he _).2.2.1, trkDoo_kind A B k hF.2.2.2.2.1]
    obtain ⟨ρ', h1, h2⟩ := (trkDoo_edge_facts k he ea.nodes.length).2.2.2.2.2.2
    refine ⟨ρ', h1, ?_⟩
    rw [h2, ← (trkDoo_P he).2]; rfl
  inj e he e' he' h := by
    rw [trkDooQ_ne] at he he'
    have hm := A.ne
    rcases trk_lt_cases he with h6 | ⟨j, hj, rfl⟩ <;>
    rcases trk_lt_cases he' with h6' | ⟨j', hj', rfl⟩
    · match e, h6, e', h6' with
      | 0, _, 0, _ => rfl | 0, _, 1, _ => simp only [trkDooσ] at h; omega
      | 0, _, 2, _ => simp only [trkDooσ] at h; omega | 0, _, 3, _ => simp only [trkDooσ] at h; omega
      | 0, _, 4, _ => simp only [trkDooσ] at h; omega | 0, _, 5, _ => simp only [trkDooσ] at h; omega
      | 1, _, 0, _ => simp only [trkDooσ] at h; omega | 1, _, 1, _ => rfl
      | 1, _, 2, _ => simp only [trkDooσ] at h; omega | 1, _, 3, _ => simp only [trkDooσ] at h; omega
      | 1, _, 4, _ => simp only [trkDooσ] at h; omega | 1, _, 5, _ => simp only [trkDooσ] at h; omega
      | 2, _, 0, _ => simp only [trkDooσ] at h; omega | 2, _, 1, _ => simp only [trkDooσ] at h; omega
      | 2, _, 2, _ => rfl | 2, _, 3, _ => simp only [trkDooσ] at h; omega
      | 2, _, 4, _ => simp only [trkDooσ] at h; omega | 2, _, 5, _ => simp only [trkDooσ] at h; omega
      | 3, _, 0, _ => simp only [trkDooσ] at h; omega | 3, _, 1, _ => simp only [trkDooσ] at h; omega
      | 3, _, 2, _ => simp only [trkDooσ] at h; omega | 3, _, 3, _ => rfl
      | 3, _, 4, _ => simp only [trkDooσ] at h; omega | 3, _, 5, _ => simp only [trkDooσ] at h; omega
      | 4, _, 0, _ => simp only [trkDooσ] at h; omega | 4, _, 1, _ => simp only [trkDooσ] at h; omega
      | 4, _, 2, _ => simp only [trkDooσ] at h; omega | 4, _, 3, _ => simp only [trkDooσ] at h; omega
      | 4, _, 4, _ => rfl | 4, _, 5, _ => simp only [trkDooσ] at h; omega
      | 5, _, 0, _ => simp only [trkDooσ] at h; omega | 5, _, 1, _ => simp only [trkDooσ] at h; omega
      | 5, _, 2, _ => simp only [trkDooσ] at h; omega | 5, _, 3, _ => simp only [trkDooσ] at h; omega
      | 5, _, 4, _ => simp only [trkDooσ] at h; omega | 5, _, 5, _ => rfl
    · match e, h6 with
      | 0, _ => simp only [trkDooσ] at h; omega | 1, _ => simp only [trkDooσ] at h; omega
      | 2, _ => simp only [trkDooσ] at h; omega | 3, _ => simp only [trkDooσ] at h; omega
      | 4, _ => simp only [trkDooσ] at h; omega | 5, _ => simp only [trkDooσ] at h; omega
    · match e', h6' with
      | 0, _ => simp only [trkDooσ] at h; omega | 1, _ => simp only [trkDooσ] at h; omega
      | 2, _ => simp only [trkDooσ] at h; omega | 3, _ => simp only [trkDooσ] at h; omega
      | 4, _ => simp only [trkDooσ] at h; omega | 5, _ => simp only [trkDooσ] at h; omega
    · simp only [trkDooσ] at h; omega
  rep_lt v hv := by
    rw [trkDooQ_ne]
    rcases Nat.lt_or_ge v 7 with h7 | h7
    · have o := fun e (he : e < 6) => trkDoo_old k (e := e) he
      match v, h7 with
      | 0, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inl (o 0 (by omega)).1⟩
      | 1, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inr (o 0 (by omega)).2⟩
      | 2, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inl (o 1 (by omega)).1⟩
      | 3, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inr (o 2 (by omega)).2⟩
      | 4, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inr (o 3 (by omega)).2⟩
      | 5, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inr (o 4 (by omega)).2⟩
      | 6, _ => exact ⟨by simp only [trkDooRep]; omega, Or.inr (o 5 (by omega)).2⟩
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 7 := ⟨v - 7, by omega⟩
      have hw : w < 2 * k := by change w + 7 < 7 + 2 * k at hv; omega
      have hn := trkDoo_new (k := k) hw
      simp only [trkDooRep]
      rw [show w + 6 = 6 + w by omega]
      refine ⟨by omega, ?_⟩
      by_cases h : w % 2 = 0
      · right; rw [hn.2, if_pos h]; omega
      · left; rw [hn.1, if_neg h]; omega

/-- **Witness for the `SO(8) – SO(8)` trunks with `D̃` ends**, under local uniformity. -/
theorem trk_Doo_witness {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (D : RealData (trunk ea eb (2 * k + 1)) fs c)
    (hu : (trk_DooPat A B k).Uni D) : HasHiggsWitness fs c :=
  TrkPat.witness _ D hfs hff hu (trkDooW k)

end Place

end N2.HU
