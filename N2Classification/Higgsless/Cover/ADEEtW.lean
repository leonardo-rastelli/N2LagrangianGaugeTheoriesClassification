import N2Classification.Higgsless.Cover.ADETree
import N2Classification.Higgsless.Witness.E67
import N2Classification.Higgsless.Witness.E8

/-!
# The `Ẽ₆, Ẽ₇, Ẽ₈` witnesses on the pattern numbering (`ade_`)

`patQ P (etT par b) (etD P)` for `P = e6t, e7t, e8t`: types alternate from the centre (`b` at the
centre, `par` the parity of the distance to it), dimensions `2δ`.  Witnesses by relabelling
(`Emb`, kernel-checked) the certificates `wE6o/u`, `wE7o/u`, `wE8o/u` (`Witness/E67.lean`,
`Witness/E8.lean`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- Parities of the distance to the centre. -/
def e6Par : List Nat := [0, 1, 0, 1, 0, 1, 0]
def e7Par : List Nat := [0, 1, 1, 0, 1, 1, 0, 1]
def e8Par : List Nat := [0, 1, 1, 0, 1, 0, 1, 0, 1]

/-- Types alternating from the centre (type `b`). -/
def etT (par : List Nat) (b : Bool) (a : Nat) : Bool := if par.getD a 0 = 0 then b else !b
/-- Dimensions `2δ`. -/
def etD (P : Pattern) (a : Nat) : Nat := 2 * P.δ a

theorem etD_even (P : Pattern) (par : List Nat) (b : Bool) (v : Nat)
    (_ : etT par b v = false) : etD P v % 2 = 0 := by unfold etD; omega

/-- A relabelling embedding, all conditions kernel-checked on the finite range `n`. -/
def ade_finEmb (P Γ : OSQ) (φ ψ : Nat → Nat) (n : Nat)
    (h1 : ∀ e < P.ne, ψ e < Γ.ne) (h2 : ∀ e < P.ne, ∀ e' < P.ne, ψ e = ψ e' → e = e')
    (h3 : ∀ e < P.ne, Γ.eso (ψ e) = φ (P.eso e)) (h4 : ∀ e < P.ne, Γ.esp (ψ e) = φ (P.esp e))
    (h5 : ∀ e < P.ne, ∀ e' < P.ne, φ (P.eso e) = φ (P.eso e') → P.eso e = P.eso e')
    (h6 : ∀ e < P.ne, ∀ e' < P.ne, φ (P.esp e) = φ (P.esp e') → P.esp e = P.esp e')
    (h7 : ∀ v < n, P.dim v ≤ Γ.dim (φ v)) (h8 : ∀ v, n ≤ v → P.dim v = 0) : Emb P Γ where
  φ := φ
  ψ := ψ
  ψ_lt := h1
  ψ_inj := h2
  h_so := h3
  h_sp := h4
  φ_inj_so := h5
  φ_inj_sp := h6
  dim_le v := by
    by_cases hv : v < n
    · exact h7 v hv
    · rw [h8 v (by omega)]; exact Nat.zero_le _

theorem mkQ_dim_out (types : List Bool) (dims : List Nat) (edges : List (Nat × Nat)) (v : Nat)
    (h : dims.length ≤ v) : (mkQ types dims edges).dim v = 0 := by
  show dims.getD v 0 = 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

def etPerm (l : List Nat) (v : Nat) : Nat := l.getD v v

/-! ## `Ẽ₆` -/

def e6Emb (b : Bool) : Emb (if b then wE6oQ else wE6uQ) (patQ e6t (etT e6Par b) (etD e6t)) := by
  cases b
  · exact ade_finEmb _ _ id id 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun v h => mkQ_dim_out _ _ _ v (by simpa using h))
  · exact ade_finEmb _ _ id id 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun v h => mkQ_dim_out _ _ _ v (by simpa using h))

theorem et_wf (P : Pattern) (par : List Nat) (b : Bool)
    (halt : ∀ e < P.edges.length, etT par b (pE P e).1 ≠ etT par b (pE P e).2) :
    (patQ P (etT par b) (etD P)).WF := patQ_wf _ _ _ halt (etD_even P par b)

def e6W (b : Bool) : Witness GI (patQ e6t (etT e6Par b) (etD e6t)) :=
  Witness.ofEmb (by cases b <;> first | exact wE6o_wf | exact wE6u_wf)
    (et_wf _ _ _ (by cases b <;> decide)) (e6Emb b)
    (by cases b <;> first | exact wE6o | exact wE6u)

/-! ## `Ẽ₇` -/

def e7Emb (b : Bool) : Emb (if b then wE7oQ else wE7uQ) (patQ e7t (etT e7Par b) (etD e7t)) := by
  cases b
  · exact ade_finEmb _ _ (etPerm [0, 2, 3, 4, 1, 5, 6, 7]) (etPerm [1, 2, 3, 0, 4, 5, 6]) 8
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun v h => mkQ_dim_out _ _ _ v (by simpa using h))
  · exact ade_finEmb _ _ (etPerm [0, 2, 3, 4, 1, 5, 6, 7]) (etPerm [1, 2, 3, 0, 4, 5, 6]) 8
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun v h => mkQ_dim_out _ _ _ v (by simpa using h))

def e7W (b : Bool) : Witness GI (patQ e7t (etT e7Par b) (etD e7t)) :=
  Witness.ofEmb (by cases b <;> first | exact wE7o_wf | exact wE7u_wf)
    (et_wf _ _ _ (by cases b <;> decide)) (e7Emb b)
    (by cases b <;> first | exact wE7o | exact wE7u)

/-! ## `Ẽ₈` -/

def e8Emb (b : Bool) : Emb (if b then wE8oQ else wE8uQ) (patQ e8t (etT e8Par b) (etD e8t)) := by
  cases b
  · exact ade_finEmb _ _ (etPerm [0, 2, 3, 1, 4, 5, 6, 7, 8]) (etPerm [1, 2, 0, 3, 4, 5, 6, 7]) 9
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun v h => mkQ_dim_out _ _ _ v (by simpa using h))
  · exact ade_finEmb _ _ (etPerm [0, 2, 3, 1, 4, 5, 6, 7, 8]) (etPerm [1, 2, 0, 3, 4, 5, 6, 7]) 9
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun v h => mkQ_dim_out _ _ _ v (by simpa using h))

def e8W (b : Bool) : Witness GI (patQ e8t (etT e8Par b) (etD e8t)) :=
  Witness.ofEmb (by cases b <;> first | exact wE8o_wf | exact wE8u_wf)
    (et_wf _ _ _ (by cases b <;> decide)) (e8Emb b)
    (by cases b <;> first | exact wE8o | exact wE8u)

end N2.HU
