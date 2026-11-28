import N2Classification.Higgsless.Mixed.SplitEx
import N2Classification.Higgsless.Cover.So4Pat

/-!
# Splitting the `SO(8)` nodes of a pattern with `SO(4)` nodes (`th3_`)

The `LPat4` analogue of `LPat.mx_selSplit` (`Mixed/SplitEx.lean`).  For `L : LPat4 s Γ`:

* `LPat4.sQ`: every ordinary edge at a real `soV 8` node moves to a private copy
  `P.nV + e` (the old `SO(8)` node becomes an isolated virtual node of dimension `1`), and the
  `SO(4)`/extra nodes move up by `n₀` (so that they stay after the ordinary nodes);
* `LPat4.split`: the placement of the split quiver, again an `LPat4`; every `SO(8)` factor now
  carries single-edge copies only, so the realisation is locally uniform (`split_uni`);
* `LPat4.exWitnessMix`: the `ExWitness` adapter with mixed `SO(8)` copies (label-dependent
  generators `ml_so8Gen`, condition `hmix` factor by factor);
* `LPat4.mx_split4`: an `ExWitness` on the unsplit `Γ` with standard `soV 8` nodes and per-edge
  transports gives a Higgs witness of every realisation.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

namespace LPat4
variable {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ)

/-- Ordinary edges at real `soV 8` nodes. -/
def s8 (e : Nat) : Bool := decide (e < L.n₀) && L.P.is8 (Γ.eso e)

/-- Shift of the `SO(4)` and extra nodes. -/
def shN (x : Nat) : Nat := if x < L.P.nV then x else x + L.n₀

/-- The split quiver. -/
def sQ : OSQ where
  so v := if v < L.P.nV then Γ.so v else if v < L.P.nV + L.n₀ then true else Γ.so (v - L.n₀)
  dim v := if v < L.P.nV then (if L.P.is8 v then 1 else Γ.dim v)
    else if v < L.P.nV + L.n₀ then (if L.s8 (v - L.P.nV) then 8 else 1) else Γ.dim (v - L.n₀)
  edges := (List.range Γ.ne).map fun e =>
    if e < L.n₀ then (if L.s8 e then L.P.nV + e else Γ.eso e, Γ.esp e)
    else (Γ.eso e + L.n₀, L.shN (Γ.esp e))

theorem sQ_ne : L.sQ.ne = Γ.ne := by simp [sQ, OSQ.ne]

theorem sQ_edge {e : Nat} (he : e < Γ.ne) :
    L.sQ.eso e = (if e < L.n₀ then (if L.s8 e then L.P.nV + e else Γ.eso e) else Γ.eso e + L.n₀) ∧
    L.sQ.esp e = (if e < L.n₀ then Γ.esp e else L.shN (Γ.esp e)) := by
  have : L.sQ.edges.getD e (0, 0) = (if e < L.n₀ then (if L.s8 e then L.P.nV + e else Γ.eso e, Γ.esp e)
      else (Γ.eso e + L.n₀, L.shN (Γ.esp e))) := by
    simp [sQ, List.getD_eq_getElem?_getD, he]
  constructor
  · show (L.sQ.edges.getD e (0, 0)).1 = _; rw [this]; split <;> rfl
  · show (L.sQ.edges.getD e (0, 0)).2 = _; rw [this]; split <;> rfl

theorem take_lt {e : Nat} (he : e < L.n₀) : e < Γ.ne := by have := L.n₀_le; omega

theorem P_bnd {e : Nat} (he : e < L.n₀) : Γ.eso e < L.P.nV ∧ Γ.esp e < L.P.nV := by
  have := L.P.bnd e (by rw [OSQ.take_ne L.n₀_le]; exact he)
  rw [OSQ.take_eso he, OSQ.take_esp he] at this; exact this

theorem sQ_ord {e : Nat} (he : e < L.n₀) :
    L.sQ.eso e = (if L.s8 e then L.P.nV + e else Γ.eso e) ∧ L.sQ.esp e = Γ.esp e := by
  have h := L.sQ_edge (L.take_lt he)
  rw [if_pos he, if_pos he] at h; exact h

theorem sQ_four {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    L.sQ.eso e = Γ.eso e + L.n₀ ∧ L.sQ.esp e = L.shN (Γ.esp e) := by
  have h := L.sQ_edge he
  rw [if_neg (by omega), if_neg (by omega)] at h; exact h

theorem sQ_old {v : Nat} (hv : v < L.P.nV) :
    L.sQ.so v = Γ.so v ∧ L.sQ.dim v = (if L.P.is8 v then 1 else Γ.dim v) := by
  simp [sQ, hv]

theorem sQ_copy (e : Nat) (he : e < L.n₀) :
    L.sQ.so (L.P.nV + e) = true ∧ L.sQ.dim (L.P.nV + e) = (if L.s8 e then 8 else 1) := by
  simp [sQ, show ¬ (L.P.nV + e < L.P.nV) by omega, he]

theorem sQ_hi {v : Nat} (hv : L.P.nV ≤ v) :
    L.sQ.so (v + L.n₀) = Γ.so v ∧ L.sQ.dim (v + L.n₀) = Γ.dim v := by
  simp [sQ, show ¬ (v + L.n₀ < L.P.nV) by omega, show ¬ (v + L.n₀ < L.P.nV + L.n₀) by omega]

theorem shN_so_dim {x : Nat} : L.sQ.so (L.shN x) = Γ.so x ∧
    ((x < L.P.nV → L.P.is8 x = false) → L.sQ.dim (L.shN x) = Γ.dim x) := by
  unfold shN
  split
  · rename_i h; rw [(L.sQ_old h).1, (L.sQ_old h).2]
    exact ⟨rfl, fun h8 => by rw [h8 h]; rfl⟩
  · rename_i h; exact ⟨(L.sQ_hi (by omega)).1, fun _ => (L.sQ_hi (by omega)).2⟩

theorem is8_so {v : Nat} (hv : v < L.P.nV) (h8 : L.P.is8 v = true) : Γ.so v = true ∧ Γ.dim v = 8 :=
  L.P.is8_so hv h8

theorem s8_true {e : Nat} (h : L.s8 e = true) : e < L.n₀ ∧ L.P.is8 (Γ.eso e) = true := by
  unfold s8 at h; simp at h; exact h

theorem s8_of {e : Nat} (he : e < L.n₀) : L.s8 e = L.P.is8 (Γ.eso e) := by
  simp [s8, he]

/-- The ordinary `USp` ends are never `soV 8` nodes. -/
theorem esp_not8 {e : Nat} (he : e < Γ.ne) (hesp : Γ.esp e < L.P.nV) : L.P.is8 (Γ.esp e) = false := by
  cases h : L.P.is8 (Γ.esp e)
  · rfl
  · have h1 := (L.is8_so hesp h).1
    have h2 := (L.wf.edge_types e he).2
    rw [h1] at h2; exact absurd h2 (by decide)

theorem sQ_wf : L.sQ.WF := by
  constructor
  · intro e he
    rw [sQ_ne] at he
    by_cases h0 : e < L.n₀
    · obtain ⟨h1, h2⟩ := L.sQ_ord h0
      have hb := L.P_bnd h0
      rw [h1, h2, (L.sQ_old hb.2).1]
      refine ⟨?_, (L.wf.edge_types e he).2⟩
      split
      · exact (L.sQ_copy e h0).1
      · rw [(L.sQ_old hb.1).1]; exact (L.wf.edge_types e he).1
    · obtain ⟨h1, h2⟩ := L.sQ_four he (by omega)
      rw [h1, h2, (L.shN_so_dim).1]
      have := L.e_so e he (by omega)
      rw [(L.sQ_hi this.1).1]
      exact L.wf.edge_types e he
  · intro v hv
    by_cases h1 : v < L.P.nV
    · rw [(L.sQ_old h1).1] at hv
      rw [(L.sQ_old h1).2]
      split
      · rename_i h8; rw [(L.is8_so h1 h8).1] at hv; exact absurd hv (by decide)
      · exact L.wf.usp_even v hv
    · by_cases h2 : v < L.P.nV + L.n₀
      · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
        rw [(L.sQ_copy e (by omega)).1] at hv; exact absurd hv (by decide)
      · obtain ⟨w, rfl⟩ : ∃ w, v = w + L.n₀ := ⟨v - L.n₀, by omega⟩
        rw [(L.sQ_hi (by omega)).1] at hv; rw [(L.sQ_hi (by omega)).2]
        exact L.wf.usp_even w hv

/-! ## The split placement -/

def τS (v : Nat) : Nat := if v < L.P.nV then L.P.τ v else L.P.τ (Γ.eso (v - L.P.nV))
def vS (v : Nat) : Bool := if v < L.P.nV then (L.P.virt v || L.P.is8 v) else !L.s8 (v - L.P.nV)
def ρS (v : Nat) : Role := if v < L.P.nV then L.P.ρ v else .soV 8
def repS (v : Nat) : Nat := if v < L.P.nV then L.P.rep v else v - L.P.nV

theorem takeS_eso {e : Nat} (he : e < L.n₀) : (L.sQ.take L.n₀).eso e = L.sQ.eso e := OSQ.take_eso he
theorem takeS_esp {e : Nat} (he : e < L.n₀) : (L.sQ.take L.n₀).esp e = L.sQ.esp e := OSQ.take_esp he
theorem takeS_ne : (L.sQ.take L.n₀).ne = L.n₀ := OSQ.take_ne (by rw [sQ_ne]; exact L.n₀_le)
theorem takeP_ne : (Γ.take L.n₀).ne = L.n₀ := OSQ.take_ne L.n₀_le

theorem P_virt_of_is8 {v : Nat} (h : L.P.is8 v = true) : L.P.virt v = false := (L.P.is8_true h).1

theorem eso_data {e : Nat} (he : e < L.n₀) :
    L.vS (L.sQ.eso e) = L.P.virt (Γ.eso e) ∧ L.τS (L.sQ.eso e) = L.P.τ (Γ.eso e) ∧
    (L.P.virt (Γ.eso e) = false → L.ρS (L.sQ.eso e) = L.P.ρ (Γ.eso e)) := by
  rw [(L.sQ_ord he).1]
  have hb := (L.P_bnd he).1
  cases hs : L.s8 e
  · simp only [Bool.false_eq_true, if_false, vS, τS, ρS, hb, if_true]
    rw [L.s8_of he] at hs; rw [hs]; simp
  · simp only [if_true, vS, τS, ρS, show ¬ (L.P.nV + e < L.P.nV) by omega, if_false,
      Nat.add_sub_cancel_left, hs]
    obtain ⟨_, h8⟩ := L.s8_true hs
    exact ⟨(L.P_virt_of_is8 h8).symm, trivial, fun _ => (L.P.is8_true h8).2.symm⟩

theorem esp_data {e : Nat} (he : e < L.n₀) :
    L.vS (L.sQ.esp e) = L.P.virt (Γ.esp e) ∧ L.τS (L.sQ.esp e) = L.P.τ (Γ.esp e) ∧
    L.ρS (L.sQ.esp e) = L.P.ρ (Γ.esp e) := by
  rw [(L.sQ_ord he).2]
  have hb := (L.P_bnd he).2
  simp only [vS, τS, ρS, hb, if_true, L.esp_not8 (L.take_lt he) hb, Bool.or_false]
  exact ⟨trivial, trivial, trivial⟩

/-- The split ordinary placement. -/
def splitP : LPat s (L.sQ.take L.n₀) where
  nV := L.P.nV + L.n₀
  τ := L.τS
  virt := L.vS
  σ := L.P.σ
  fwd := L.P.fwd
  ρ := L.ρS
  rep := L.repS
  wf := by
    have h := L.sQ_wf
    refine ⟨fun e he => ?_, fun v hv => h.usp_even v hv⟩
    rw [takeS_ne] at he
    rw [takeS_eso L he, takeS_esp L he]
    exact h.edge_types e (by rw [sQ_ne]; exact L.take_lt he)
  bnd e he := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, takeS_esp L he, (L.sQ_ord he).1, (L.sQ_ord he).2]
    have := L.P_bnd he
    refine ⟨?_, by omega⟩
    split <;> omega
  vdim v hv h := by
    show L.sQ.dim v = 1 ∧ L.sQ.so v = true
    by_cases hl : v < L.P.nV
    · simp only [vS, hl, if_true, Bool.or_eq_true] at h
      rw [(L.sQ_old hl).1, (L.sQ_old hl).2]
      rcases h with h | h
      · have h8 : L.P.is8 v = false := by unfold LPat.is8; rw [h]; rfl
        rw [h8]; simp only [Bool.false_eq_true, if_false]; exact L.P.vdim v hl h
      · rw [h]; exact ⟨rfl, (L.is8_so hl h).1⟩
    · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
      have he : e < L.n₀ := by omega
      simp only [vS, hl, if_false, Nat.add_sub_cancel_left, Bool.not_eq_true'] at h
      rw [(L.sQ_copy e he).1, (L.sQ_copy e he).2, h]; exact ⟨rfl, rfl⟩
  nlt v hv hr := by
    by_cases hl : v < L.P.nV
    · simp only [vS, hl, if_true, Bool.or_eq_false_iff] at hr
      simp only [τS, hl, if_true]; exact L.P.nlt v hl hr.1
    · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
      simp only [vS, hl, if_false, Nat.add_sub_cancel_left, Bool.not_eq_false'] at hr
      simp only [τS, hl, if_false, Nat.add_sub_cancel_left]
      obtain ⟨he, h8⟩ := L.s8_true hr
      exact L.P.nlt _ (L.P_bnd he).1 (L.P_virt_of_is8 h8)
  kind v hv hr := by
    by_cases hl : v < L.P.nV
    · simp only [vS, hl, if_true, Bool.or_eq_false_iff] at hr
      simp only [τS, hl, if_true]; exact L.P.kind v hl hr.1
    · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
      simp only [vS, hl, if_false, Nat.add_sub_cancel_left, Bool.not_eq_false'] at hr
      simp only [τS, hl, if_false, Nat.add_sub_cancel_left]
      obtain ⟨he, h8⟩ := L.s8_true hr
      exact L.P.kind _ (L.P_bnd he).1 (L.P_virt_of_is8 h8)
  sd v hv hr := by
    show cov_roleSD (L.ρS v) = some (L.sQ.so v, L.sQ.dim v)
    by_cases hl : v < L.P.nV
    · simp only [vS, hl, if_true, Bool.or_eq_false_iff] at hr
      simp only [ρS, hl, if_true]
      rw [(L.sQ_old hl).1, (L.sQ_old hl).2, hr.2]
      exact L.P.sd v hl hr.1
    · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
      simp only [vS, hl, if_false, Nat.add_sub_cancel_left, Bool.not_eq_false'] at hr
      simp only [ρS, hl, if_false]
      have he := (L.s8_true hr).1
      rw [(L.sQ_copy e he).1, (L.sQ_copy e he).2, hr]; rfl
  elt e he hr := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    exact L.P.elt e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hr)
  eh e he hr := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    exact L.P.eh e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hr)
  ea e he hr := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    have h := L.P.ea e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hr)
    rw [OSQ.take_eso he, OSQ.take_esp he] at h
    rw [h, takeS_eso L he, takeS_esp L he]
    split
    · exact (L.eso_data he).2.1.symm
    · exact (L.esp_data he).2.1.symm
  eb e he hr := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    have h := L.P.eb e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hr)
    rw [OSQ.take_eso he, OSQ.take_esp he] at h
    rw [h, takeS_eso L he, takeS_esp L he]
    split
    · exact (L.esp_data he).2.1.symm
    · exact (L.eso_data he).2.1.symm
  ra e he hr := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    have h := L.P.ra e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hr)
    rw [OSQ.take_eso he, OSQ.take_esp he] at h
    rw [takeS_eso L he, takeS_esp L he]
    obtain ⟨ρ', h1, h2⟩ := h
    refine ⟨ρ', h1, ?_⟩
    rw [h2]
    split
    · exact ((L.eso_data he).2.2 hr).symm
    · exact (L.esp_data he).2.2.symm
  rb e he hr := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    have h := L.P.rb e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hr)
    rw [OSQ.take_eso he, OSQ.take_esp he] at h
    rw [takeS_eso L he, takeS_esp L he]
    obtain ⟨ρ', h1, h2⟩ := h
    refine ⟨ρ', h1, ?_⟩
    rw [h2]
    split
    · exact (L.esp_data he).2.2.symm
    · exact ((L.eso_data he).2.2 hr).symm
  inj e he e' he' hr hr' h := by
    rw [takeS_ne] at he he'
    rw [takeS_eso L he, (L.eso_data he).1] at hr
    rw [takeS_eso L he', (L.eso_data he').1] at hr'
    exact L.P.inj e (by rw [takeP_ne]; exact he) e' (by rw [takeP_ne]; exact he')
      (by rw [OSQ.take_eso he]; exact hr) (by rw [OSQ.take_eso he']; exact hr') h
  leaf e he hv := by
    rw [takeS_ne] at he
    rw [takeS_eso L he, (L.eso_data he).1] at hv
    have h := L.P.leaf e (by rw [takeP_ne]; exact he) (by rw [OSQ.take_eso he]; exact hv)
    rw [OSQ.take_esp he] at h
    rw [takeS_esp L he, (L.esp_data he).2.1, (L.esp_data he).2.2]
    exact h
  leaf_inj e he e' he' hv hv' h := by
    rw [takeS_ne] at he he'
    rw [takeS_eso L he, (L.eso_data he).1] at hv
    rw [takeS_eso L he', (L.eso_data he').1] at hv'
    rw [takeS_esp L he, takeS_esp L he', (L.esp_data he).2.1, (L.esp_data he').2.1] at h
    exact L.P.leaf_inj e (by rw [takeP_ne]; exact he) e' (by rw [takeP_ne]; exact he')
      (by rw [OSQ.take_eso he]; exact hv) (by rw [OSQ.take_eso he']; exact hv')
      (by rw [OSQ.take_esp he, OSQ.take_esp he']; exact h)
  rep_lt v hv hr := by
    rw [takeS_ne]
    by_cases hl : v < L.P.nV
    · simp only [vS, hl, if_true, Bool.or_eq_false_iff] at hr
      simp only [repS, hl, if_true]
      obtain ⟨h1, h2, h3⟩ := L.P.rep_lt v hl hr.1
      rw [takeP_ne] at h1
      rw [OSQ.take_eso h1] at h2
      rw [OSQ.take_eso h1, OSQ.take_esp h1] at h3
      refine ⟨h1, ?_, ?_⟩
      · rw [takeS_eso L h1, (L.eso_data h1).1]; exact h2
      · rw [takeS_eso L h1, takeS_esp L h1, (L.sQ_ord h1).1, (L.sQ_ord h1).2]
        rcases h3 with h3 | h3
        · left
          have : L.s8 (L.P.rep v) = false := by rw [L.s8_of h1, h3]; exact hr.2
          rw [this]; simpa using h3
        · exact Or.inr h3
    · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
      simp only [vS, hl, if_false, Nat.add_sub_cancel_left, Bool.not_eq_false'] at hr
      simp only [repS, hl, if_false, Nat.add_sub_cancel_left]
      have he := (L.s8_true hr).1
      refine ⟨he, ?_, Or.inl ?_⟩
      · rw [takeS_eso L he, (L.eso_data he).1]
        exact L.P_virt_of_is8 (L.s8_true hr).2
      · rw [takeS_eso L he, (L.sQ_ord he).1, hr]; rfl

/-- **The split pattern with its `SO(4)` nodes.** -/
def split : LPat4 s L.sQ where
  n₀ := L.n₀
  P := L.splitP
  nV := L.nV + L.n₀
  isF v := L.isF (v - L.n₀)
  τ4 v := L.τ4 (v - L.n₀)
  σ4 := L.σ4
  rep4 v := L.rep4 (v - L.n₀)
  wf := L.sQ_wf
  n₀_le := by rw [sQ_ne]; exact L.n₀_le
  nV_le := by show L.P.nV + L.n₀ ≤ L.nV + L.n₀; have := L.nV_le; omega
  e_so e he h0 := by
    rw [sQ_ne] at he
    rw [(L.sQ_four he h0).1]
    obtain ⟨h1, h2, h3⟩ := L.e_so e he h0
    refine ⟨by show L.P.nV + L.n₀ ≤ _; omega, by omega, ?_⟩
    show L.isF (Γ.eso e + L.n₀ - L.n₀) = false; rw [Nat.add_sub_cancel]; exact h3
  e_sp e he h0 := by
    rw [sQ_ne] at he
    rw [(L.sQ_four he h0).2]
    obtain ⟨h1, h2, h3⟩ := L.e_sp e he h0
    unfold shN
    by_cases hl : Γ.esp e < L.P.nV
    · rw [if_pos hl]
      obtain ⟨hv, hρ⟩ := h2 hl
      refine ⟨by show _ < L.nV + L.n₀; omega, fun _ => ?_, fun h => ?_⟩
      · have h8 : L.P.is8 (Γ.esp e) = false := by unfold LPat.is8; rw [hρ]; simp
        show L.vS (Γ.esp e) = false ∧ L.ρS (Γ.esp e) = .uspF 2
        simp only [vS, ρS, hl, if_true, hv, h8, Bool.or_false]; exact ⟨trivial, hρ⟩
      · change L.P.nV + L.n₀ ≤ Γ.esp e at h; omega
    · rw [if_neg hl]
      refine ⟨by show _ < L.nV + L.n₀; omega, fun h => ?_, fun _ => ?_⟩
      · change Γ.esp e + L.n₀ < L.P.nV + L.n₀ at h; omega
      · show L.isF (Γ.esp e + L.n₀ - L.n₀) = true; rw [Nat.add_sub_cancel]; exact h3 (by omega)
  e_sk e he h0 := by
    rw [sQ_ne] at he
    obtain ⟨h1, h2, h3, h4⟩ := L.e_sk e he h0
    rw [(L.sQ_four he h0).1, (L.sQ_four he h0).2]
    refine ⟨h1, h2, by show _ = L.τ4 (Γ.eso e + L.n₀ - L.n₀); rw [Nat.add_sub_cancel]; exact h3, ?_⟩
    rw [h4]
    unfold shN
    by_cases hl : Γ.esp e < L.P.nV
    · rw [if_pos hl, if_pos hl, if_pos (show Γ.esp e < L.splitP.nV from
        show Γ.esp e < L.P.nV + L.n₀ by omega)]
      show _ = L.τS (Γ.esp e); simp [τS, hl]
    · rw [if_neg hl, if_neg hl, if_neg (show ¬ (Γ.esp e + L.n₀ < L.splitP.nV) from
        show ¬ (Γ.esp e + L.n₀ < L.P.nV + L.n₀) by omega), Nat.add_sub_cancel]
  σ4_inj e he e' he' h0 h0' h := by
    rw [sQ_ne] at he he'; exact L.σ4_inj e he e' he' h0 h0' h
  n_4 v hv h0 hF := by
    change v < L.nV + L.n₀ at hv
    change L.P.nV + L.n₀ ≤ v at h0
    change L.isF (v - L.n₀) = false at hF
    exact L.n_4 (v - L.n₀) (by omega) (by omega) hF
  n_F v hv h0 hF := by
    change v < L.nV + L.n₀ at hv
    change L.P.nV + L.n₀ ≤ v at h0
    change L.isF (v - L.n₀) = true at hF
    obtain ⟨h1, h2, h3, h4⟩ := L.n_F (v - L.n₀) (by omega) (by omega) hF
    refine ⟨h1, by rw [sQ_ne]; exact h2, h3, ?_⟩
    show L.sQ.esp (L.rep4 (v - L.n₀)) = v
    rw [(L.sQ_four h2 h3).2, h4]; unfold shN; rw [if_neg (by omega)]; omega
  n_sd v hv h0 := by
    change v < L.nV + L.n₀ at hv
    change L.P.nV + L.n₀ ≤ v at h0
    obtain ⟨w, rfl⟩ : ∃ w, v = w + L.n₀ := ⟨v - L.n₀, by omega⟩
    rw [(L.sQ_hi (by omega)).1, (L.sQ_hi (by omega)).2]
    show Γ.so w = !L.isF (w + L.n₀ - L.n₀) ∧ Γ.dim w = 4
    rw [Nat.add_sub_cancel]; exact L.n_sd w (by omega) (by omega)

theorem split_P : L.split.P = L.splitP := rfl

/-- **The split pattern is locally uniform at every `SO(8)` factor.** -/
theorem split_uni {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) : L.split.P.Uni D := by
  intro e he e' he' hr hr' v hv hv' h4
  change L.splitP.virt ((L.sQ.take L.n₀).eso e) = false at hr
  change L.splitP.virt ((L.sQ.take L.n₀).eso e') = false at hr'
  have m := (L.splitP.at_end D hfs he hr hv).2
  change fs.getD (D.φ (L.τS v)) .G2 = .D 4 at h4
  change L.ρS v ∈ roles (fs.getD (D.φ (L.τS v)) .G2) _ at m
  rw [h4] at m
  have hρ := th3_role_D4 m
  have hvr := L.splitP.end_real he hr hv
  change L.vS v = false at hvr
  change e < (L.sQ.take L.n₀).ne at he
  change e' < (L.sQ.take L.n₀).ne at he'
  rw [takeS_ne] at he he'
  -- `v` is a copy
  have hcopy : ∀ {x : Nat}, x < L.n₀ → TrkPat.IsEnd (Γ := L.sQ.take L.n₀) x v → L.P.nV ≤ v ∧
      x = v - L.P.nV := by
    intro x hx hxv
    by_cases hl : v < L.P.nV
    · exfalso
      simp only [vS, hl, if_true, Bool.or_eq_false_iff] at hvr
      simp only [ρS, hl, if_true] at hρ
      have : L.P.is8 v = true := by unfold LPat.is8; rw [hvr.1, hρ]; rfl
      rw [hvr.2] at this; exact absurd this (by decide)
    · refine ⟨by omega, ?_⟩
      rcases hxv with h | h
      · rw [takeS_eso L hx, (L.sQ_ord hx).1] at h
        split at h
        · omega
        · have := (L.P_bnd hx).1; omega
      · rw [takeS_esp L hx, (L.sQ_ord hx).2] at h
        have := (L.P_bnd hx).2; omega
  have h1 := hcopy he hv
  have h2 := hcopy he' hv'
  have : e = e' := by omega
  subst this; rfl

/-! ## The `ExWitness` adapter with mixed `SO(8)` nodes -/

theorem real_not_D4 {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) {v : Nat} (hv : v < L.nV) (hr : L.real v = true)
    (hρ : L.ρ' v ≠ .soV 8) : fs.getD (D.φ (L.τ' v)) .G2 ≠ .D 4 := by
  intro h4
  have m := L.real_role D hfs hv hr
  rw [h4] at m; exact hρ (th3_role_D4 m)

/-- **Mixed `ExWitness` adapter**: the non-standard nodes are copies of the special nodes `sns`
or real `soV 8` nodes, whose F-terms (with the generators of the `8` each one uses) vanish
factor by factor (`hmix`). -/
theorem exWitnessMix {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : L.P.Uni D)
    {std : Nat → Bool} {sns : List SNode} (Q : Config GI) {e₀ : Nat} (he₀ : e₀ < Γ.ne)
    (hinv : wtrace Γ Q ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ≠ 0)
    (hstd : ∀ v < L.nV, std v = true → ∀ r < Γ.dim v, ∀ t < Γ.dim v, mom Γ Q v r t = 0)
    (hsflat : ∀ sn ∈ sns, ∀ k < sn.ng, sn.F Γ Q k = 0)
    (hsn : ∀ sn ∈ sns, L.SnOK4 std sn)
    (hcov : ∀ v < L.nV, L.real v = true → std v = false →
      (∃ sn ∈ sns, v ∈ sn.cs) ∨ (v < L.P.nV ∧ L.P.ρ v = .soV 8))
    (h4std : ∀ v < L.nV, L.P.nV ≤ v → L.isF v = false → std v = true)
    (hmix : ∀ a < fs.length, ∀ A < 64, fsum L.nV (fun v =>
      if (L.real v = true ∧ std v = false ∧ v < L.P.nV ∧ L.P.ρ v = .soV 8) ∧ D.φ (L.τ' v) = a then
        tr 8 (mmul 8 (ml_so8Gen (mx_lab (L.wQ D v)) A) (mom Γ Q v)) else 0) = 0) :
    HasHiggsWitness fs c := by
  let M := L.qmodel D hfs hff hD hu
  have hslot : ∀ v, M.slot v = L.slotQ D hfs hff hD hu v := fun _ => rfl
  have hnV : M.nV = L.nV := rfl
  have hw : ∀ v, M.w v = L.wQ D v := fun _ => rfl
  refine M.hasWitness Q ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩]
    ⟨he₀, fun t ht => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> exact he₀⟩ (mx_closed1 _ _) hinv
    (M.nodeFlat_of_tr std (fun v hv h4 => by
      obtain ⟨h0, hF⟩ := L.s4Q_true h4; exact h4std v hv h0 hF) hstd ?_)
  intro a ha A hA
  by_cases hex : ∃ sn ∈ sns, D.φ (L.τ' (sn.c 0)) = a
  · obtain ⟨sn, hm, hsa⟩ := hex
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem' sn hne
    have hc0r := (hiff _ (hlt _ hc0)).mp hc0
    have hc0n := L.τ'_lt (hlt _ hc0) (L.real_hr hc0r.1)
    have hng' : ng (fs.getD a .G2) ≤ sn.ng := by
      rw [← hsa]; exact hng _ (mem_kindFacs (D.kind _ hc0n _ (self_mem_nodeFacs _)))
    have e1 : (fsum M.nV fun v => if M.slot v = a ∧ std v = false then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) =
        fsum M.nV (fun v => if v ∈ sn.cs then
          tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) := by
      refine fsum_congr _ fun v hv => ?_
      have hiv : (M.slot v = a ∧ std v = false) ↔ v ∈ sn.cs := by
        rw [hslot]
        constructor
        · rintro ⟨hsl, hs⟩
          rcases L.slot_cases D hfs hff hD hu hv with ⟨hr, he, hn⟩ | ⟨_, he⟩ | ⟨h0, hF⟩
          · exact (hiff v hv).mpr ⟨hr, hs, D.φ_inj hn hc0n (by rw [← he, hsl, hsa])⟩
          · rw [he] at hsl; omega
          · rw [h4std v hv h0 hF] at hs; exact absurd hs (by decide)
        · intro hvm
          obtain ⟨hr, hs, hτ⟩ := (hiff v (hlt v hvm)).mp hvm
          exact ⟨by rw [L.slotQ_real D hfs hff hD hu (L.real_hr hr), hτ, hsa], hs⟩
      by_cases h : M.slot v = a ∧ std v = false
      · rw [if_pos h, if_pos (hiv.mp h)]
      · rw [if_neg h, if_neg (fun hm => h (hiv.mpr hm))]
    rw [e1, QModel.fsum_mem_list _ sn.cs M.nV hnd (fun x hx => hlt x hx)]
    rw [← hsflat sn hm A (by omega)]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    have hcl := hlt _ hci
    have hcr := ((hiff _ hcl).mp hci).1
    have hg := hgen i hi
    have hrole := L.real_role D hfs hcl hcr
    refine tr_congr (mmul_congr ?_ (MEq.refl _ _ _))
    revert hg
    cases hMr : roleM (L.ρ' (sn.c i)) with
    | none => intro hg; exact hg.elim
    | some Mo =>
      intro hg
      have hirr := tk_irrep_role hrole hMr
      have hN : nodeM fs (M.slot (sn.c i)) (M.w (sn.c i)) = Mo := by
        rw [hslot, hw, L.slotQ_real D hfs hff hD hu (L.real_hr hcr)]
        unfold nodeM
        rw [if_pos (D.φ_lt (L.τ'_lt hcl (L.real_hr hcr))), hirr]; rfl
      have hgA : MEq (Γ.dim (sn.c i)) (Γ.dim (sn.c i)) (Mo.gen A) (sn.gen i A) :=
        fun r hr t ht => (hg A (by omega) r hr t ht).symm
      unfold QModel4.Pi SNode.pi
      rw [hN]
      cases Γ.so (sn.c i)
      · simp only [Bool.false_eq_true, if_false]
        exact mmul_congr (fun r hr t ht => hgA t ht r hr) (MEq.refl _ _ _)
      · simp only [if_true]; exact hgA
  · -- only `soV 8` nodes are non-standard at `a`
    have hterm : ∀ v < M.nV, (if M.slot v = a ∧ std v = false then
        tr (Γ.dim v) (mmul (Γ.dim v) (M.Pi v A) (mom Γ Q v)) else 0) =
        if (L.real v = true ∧ std v = false ∧ v < L.P.nV ∧ L.P.ρ v = .soV 8) ∧
          D.φ (L.τ' v) = a then
          tr 8 (mmul 8 (ml_so8Gen (mx_lab (L.wQ D v)) A) (mom Γ Q v)) else 0 := by
      intro v hv
      rw [hslot]
      by_cases hc : (L.real v = true ∧ std v = false ∧ v < L.P.nV ∧ L.P.ρ v = .soV 8) ∧
          D.φ (L.τ' v) = a
      · obtain ⟨⟨hr, hs, hP, hρ⟩, hfa⟩ := hc
        have hsl := L.slotQ_real D hfs hff hD hu (L.real_hr hr)
        rw [if_pos ⟨by rw [hsl, hfa], hs⟩, if_pos ⟨⟨hr, hs, hP, hρ⟩, hfa⟩]
        have hn := L.τ'_lt hv (L.real_hr hr)
        have hρ' : L.ρ' v = .soV 8 := by unfold ρ'; rw [if_pos hP]; exact hρ
        have m := L.real_role D hfs hv hr
        rw [hρ'] at m
        have h4 := (mx_soV8 m).1
        have hA64 : A < 64 := by rw [← hfa, h4] at hA; exact hA
        have hsd := L.P.sd v hP (L.real_hr hr hP)
        rw [hρ] at hsd
        simp only [cov_roleSD, Option.some.injEq, Prod.mk.injEq] at hsd
        have hso : Γ.so v = true := hsd.1.symm
        have hd8 : Γ.dim v = 8 := hsd.2.symm
        rw [hd8]
        refine tr_congr (mmul_congr ?_ (MEq.refl _ _ _))
        unfold QModel4.Pi
        rw [if_pos hso, hslot, hsl, hw]
        rw [h4] at m
        exact mx_gen (D.φ_lt hn) h4 m A
      · rw [if_neg hc]
        refine if_neg ?_
        rintro ⟨hsl, hs⟩
        rcases L.slot_cases D hfs hff hD hu hv with ⟨hr, he, _⟩ | ⟨_, he⟩ | ⟨h0, hF⟩
        · rcases hcov v hv hr hs with ⟨sn, hm, hvm⟩ | ⟨hP, hρ⟩
          · obtain ⟨_, _, _, hiff, _, _⟩ := hsn sn hm
            have hτ := ((hiff v hv).mp hvm).2.2
            exact hex ⟨sn, hm, by rw [← hτ, ← he, hsl]⟩
          · exact hc ⟨⟨hr, hs, hP, hρ⟩, by rw [← he, hsl]⟩
        · rw [he] at hsl; omega
        · rw [h4std v hv h0 hF] at hs; exact absurd hs (by decide)
    rw [fsum_congr _ hterm]
    by_cases h64 : A < 64
    · exact hmix a ha A h64
    · refine fsum_eq_zero _ fun v hv => if_neg ?_
      rintro ⟨⟨hr, _, hP, hρ⟩, hfa⟩
      have hρ' : L.ρ' v = .soV 8 := by unfold ρ'; rw [if_pos hP]; exact hρ
      have m := L.real_role D hfs hv hr
      rw [hρ'] at m
      have h4 := (mx_soV8 m).1
      rw [← hfa, h4] at hA; exact h64 hA

/-! ## Moment maps of the split quiver -/

section MomS
variable {Q Q0 : Config GI}

theorem shN_eq {x v : Nat} (hv : v < L.P.nV) : L.shN x = v ↔ x = v := by
  unfold shN; split <;> omega

theorem sQ_mom_sp (hQ : ∀ e < Γ.ne, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC (L.sQ.dim (L.sQ.eso e)) (Q e) a b = spC (Γ.dim (Γ.eso e)) (Q0 e) a b)
    {v : Nat} (hv : v < L.P.nV) (hso : Γ.so v = false) {a b : Nat} (ha : a < Γ.dim v)
    (hb : b < Γ.dim v) : mom L.sQ Q v a b = mom Γ Q0 v a b := by
  have hso' : L.sQ.so v = false := by rw [(L.sQ_old hv).1]; exact hso
  rw [mx_mom_sp L.sQ_wf Q hso', mx_mom_sp L.wf Q0 hso, sQ_ne]
  refine fsum_congr _ fun e he => ?_
  have hesp : L.sQ.esp e = v ↔ Γ.esp e = v := by
    rw [(L.sQ_edge he).2]; split
    · exact Iff.rfl
    · exact L.shN_eq hv
  by_cases h : Γ.esp e = v
  · rw [if_pos (hesp.mpr h), if_pos h]; subst h; exact hQ e he a ha b hb
  · rw [if_neg (fun h' => h (hesp.mp h')), if_neg h]

theorem sQ_mom_so (hQ : ∀ e < Γ.ne, L.s8 e = false → Q e = Q0 e)
    {v : Nat} (hv : v < L.P.nV) (hso : Γ.so v = true) (h8 : L.P.is8 v = false) (a b : Nat) :
    mom L.sQ Q v a b = mom Γ Q0 v a b := by
  have hso' : L.sQ.so v = true := by rw [(L.sQ_old hv).1]; exact hso
  rw [mx_mom_so L.sQ_wf Q hso', mx_mom_so L.wf Q0 hso, sQ_ne]
  refine fsum_congr _ fun e he => ?_
  by_cases h0 : e < L.n₀
  · rw [(L.sQ_ord h0).1, (L.sQ_ord h0).2]
    have hb := L.P_bnd h0
    have hd : L.sQ.dim (Γ.esp e) = Γ.dim (Γ.esp e) := by
      rw [(L.sQ_old hb.2).2, L.esp_not8 he hb.2]; rfl
    cases hs : L.s8 e
    · simp only [Bool.false_eq_true, if_false]; rw [hd, hQ e he hs]
    · have : Γ.eso e ≠ v := fun h => by
        rw [L.s8_of h0, h, h8] at hs; exact absurd hs (by decide)
      rw [if_pos rfl, if_neg (by omega), if_neg this]
  · rw [(L.sQ_four he (by omega)).1]
    have := (L.e_so e he (by omega)).1
    rw [if_neg (by omega), if_neg (by omega)]

theorem sQ_mom_8 {v : Nat} (hv : v < L.P.nV) (h8 : L.P.is8 v = true) (a b : Nat) :
    mom L.sQ Q v a b = 0 := by
  have hso' : L.sQ.so v = true := by rw [(L.sQ_old hv).1]; exact (L.is8_so hv h8).1
  rw [mx_mom_so L.sQ_wf Q hso', sQ_ne]
  refine fsum_eq_zero _ fun e he => ?_
  by_cases h0 : e < L.n₀
  · rw [(L.sQ_ord h0).1]
    cases hs : L.s8 e
    · have : Γ.eso e ≠ v := fun h => by
        rw [L.s8_of h0, h, h8] at hs; exact absurd hs (by decide)
      simp only [Bool.false_eq_true, if_false, this]
    · rw [if_pos rfl, if_neg (by omega)]
  · rw [(L.sQ_four he (by omega)).1]
    have := (L.e_so e he (by omega)).1
    rw [if_neg (by omega)]

theorem sQ_mom_copy {e : Nat} (he : e < L.n₀) (a b : Nat) :
    mom L.sQ Q (L.P.nV + e) a b = if L.s8 e then soC (Γ.dim (Γ.esp e)) (Q e) a b else 0 := by
  rw [mx_mom_so L.sQ_wf Q (L.sQ_copy e he).1, sQ_ne]
  have key : ∀ e' < Γ.ne, (if L.sQ.eso e' = L.P.nV + e then
      soC (L.sQ.dim (L.sQ.esp e')) (Q e') a b else 0) =
      if e' = e then (if L.s8 e then soC (Γ.dim (Γ.esp e)) (Q e) a b else 0) else 0 := by
    intro e' he'
    by_cases h0 : e' < L.n₀
    · rw [(L.sQ_ord h0).1, (L.sQ_ord h0).2]
      have hb := L.P_bnd h0
      have hd : L.sQ.dim (Γ.esp e') = Γ.dim (Γ.esp e') := by
        rw [(L.sQ_old hb.2).2, L.esp_not8 he' hb.2]; rfl
      rw [hd]
      by_cases h : e' = e
      · subst h; rw [if_pos rfl]
        cases L.s8 e'
        · simp only [Bool.false_eq_true, if_false]; rw [if_neg (by omega)]
        · simp
      · rw [if_neg h]
        cases L.s8 e'
        · simp only [Bool.false_eq_true, if_false]; rw [if_neg (by omega)]
        · simp only [if_true]; rw [if_neg (by omega)]
    · rw [(L.sQ_four he' (by omega)).1]
      have := (L.e_so e' he' (by omega)).1
      rw [if_neg (by omega), if_neg (by omega)]
  rw [fsum_congr _ key, fsum_single (L.take_lt he) (fun e' _ h => if_neg h), if_pos rfl]

theorem sQ_mom_hi (hQ : ∀ e < Γ.ne, L.s8 e = false → Q e = Q0 e) {w : Nat} (hw : L.P.nV ≤ w)
    {a b : Nat} : mom L.sQ Q (w + L.n₀) a b = mom Γ Q0 w a b := by
  unfold mom
  rw [sQ_ne]
  refine fsum_congr _ fun e he => ?_
  rw [emom_eq, emom_eq]
  by_cases h0 : e < L.n₀
  · rw [(L.sQ_ord h0).1, (L.sQ_ord h0).2]
    have hb := L.P_bnd h0
    have e1 : (if L.s8 e then L.P.nV + e else Γ.eso e) ≠ w + L.n₀ := by split <;> omega
    rw [if_neg e1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [(L.sQ_four he (by omega)).1, (L.sQ_four he (by omega)).2]
    have hs : L.s8 e = false := by simp [s8, h0]
    rw [hQ e he hs]
    have hesp : L.shN (Γ.esp e) = w + L.n₀ ↔ Γ.esp e = w := by unfold shN; split <;> omega
    have hsp4 := L.e_sp e he (by omega)
    have hso4 := L.e_so e he (by omega)
    have hdesp : L.sQ.dim (L.shN (Γ.esp e)) = Γ.dim (Γ.esp e) := by
      exact (L.shN_so_dim).2 (fun hl => L.esp_not8 he hl)
    have hdeso : L.sQ.dim (Γ.eso e + L.n₀) = Γ.dim (Γ.eso e) := (L.sQ_hi hso4.1).2
    rw [hdesp, hdeso]
    congr 1
    · by_cases h : Γ.eso e = w
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    · by_cases h : Γ.esp e = w
      · rw [if_pos (hesp.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hesp.mp h')), if_neg h]

end MomS

/-! ## The split witness for patterns with `SO(4)` nodes -/

theorem snOK4_not8 {std : Nat → Bool} {sn : SNode} (h : L.SnOK4 std sn) {i : Nat}
    (hi : i < sn.cs.length) : L.ρ' (sn.c i) ≠ .soV 8 := by
  intro h8
  have hg := h.2.2.2.2.2 i hi
  rw [h8] at hg; exact hg

theorem snOK4_mem_not8 {std : Nat → Bool} {sn : SNode} (h : L.SnOK4 std sn) {v : Nat}
    (hv : v ∈ sn.cs) : L.ρ' v ≠ .soV 8 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := L.snOK4_not8 h hi
  have e : sn.c i = sn.cs[i] := by
    show sn.cs.getD i 0 = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rwa [e] at this

theorem is8_false_of_ρ {v : Nat} (hv : v < L.P.nV) (h : L.ρ' v ≠ .soV 8) : L.P.is8 v = false := by
  cases h8 : L.P.is8 v
  · rfl
  · exact absurd (by unfold ρ'; rw [if_pos hv]; exact (L.P.is8_true h8).2) h

/-- **Split witness with `SO(4)` nodes.** -/
theorem mx_split4 {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq)
    {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hsn : ∀ sn ∈ sns, L.SnOK4 std sn) (hcsN : ∀ sn ∈ sns, ∀ v ∈ sn.cs, v < L.P.nV)
    (hcov : ∀ v < L.nV, L.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < L.P.nV, L.P.is8 v = true → std v = true)
    (h4std : ∀ v < L.nV, L.P.nV ≤ v → L.isF v = false → std v = true)
    (T : Nat → Nat → Mat GI)
    (htr : ∀ e < Γ.ne, L.s8 e = true → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (Γ.dim (Γ.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))))
    (hsp : ∀ e < Γ.ne, L.s8 e = true → ∀ l, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC 8 (T e l) a b = spC 8 (W.Q e) a b)
    (hT : ∀ e < Γ.ne, L.s8 e = false → ∀ l, T e l = W.Q e)
    {e₀ : Nat} (he₀ : e₀ < L.n₀) (hT₀ : ∀ l, T e₀ l = W.Q e₀)
    (hinv : wtrace Γ W.Q ⟨e₀, true⟩ [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩] ≠ 0) :
    HasHiggsWitness fs c := by
  let lab : Nat → Nat := fun e => mx_lab (wAt (D.hyp (L.P.σ e)) (D.φ (L.P.τ (Γ.eso e))))
  let Q : Config GI := fun e => T e (lab e)
  let std' : Nat → Bool := fun v => if v < L.P.nV then std v
    else if v < L.P.nV + L.n₀ then !L.s8 (v - L.P.nV) else std (v - L.n₀)
  have hQ1 : ∀ e < Γ.ne, L.s8 e = false → Q e = W.Q e := fun e he hs => hT e he hs _
  have hQsp : ∀ e < Γ.ne, ∀ a < Γ.dim (Γ.esp e), ∀ b < Γ.dim (Γ.esp e),
      spC (L.sQ.dim (L.sQ.eso e)) (Q e) a b = spC (Γ.dim (Γ.eso e)) (W.Q e) a b := by
    intro e he a ha b hb
    by_cases h0 : e < L.n₀
    · rw [(L.sQ_ord h0).1]
      cases hs : L.s8 e
      · simp only [Bool.false_eq_true, if_false]
        have h8' : L.P.is8 (Γ.eso e) = false := by rw [← L.s8_of h0]; exact hs
        rw [(L.sQ_old (L.P_bnd h0).1).2, h8', hQ1 e he hs]; rfl
      · simp only [if_true]
        rw [(L.sQ_copy e h0).2, hs, (L.is8_so (L.P_bnd h0).1 (L.s8_true hs).2).2]
        exact hsp e he hs _ a ha b hb
    · rw [(L.sQ_four he (by omega)).1, (L.sQ_hi (L.e_so e he (by omega)).1).2,
        hQ1 e he (by simp [s8, h0])]
  have hsP : L.split.P.nV = L.P.nV + L.n₀ := rfl
  have hreal : ∀ v, L.split.real v = if v < L.P.nV + L.n₀ then !L.vS v else L.isF (v - L.n₀) :=
    fun _ => rfl
  have hτ' : ∀ v, L.split.τ' v = if v < L.P.nV + L.n₀ then L.τS v else L.τ4 (v - L.n₀) :=
    fun _ => rfl
  refine L.split.exWitnessMix D hfs hff hD (L.split_uni D hfs) (std := std') (sns := sns) Q
    (e₀ := e₀) (by rw [sQ_ne]; exact L.take_lt he₀) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the invariant
    have hq : Q e₀ = W.Q e₀ := hT₀ _
    have hb := L.P_bnd he₀
    have ty := L.wf.edge_types e₀ (L.take_lt he₀)
    have d1 : L.sQ.dim (L.sQ.eso e₀) = Γ.dim (Γ.eso e₀) ∧ L.sQ.so (L.sQ.eso e₀) = Γ.so (Γ.eso e₀) := by
      rw [(L.sQ_ord he₀).1]
      cases hs : L.s8 e₀
      · have h8' : L.P.is8 (Γ.eso e₀) = false := by rw [← L.s8_of he₀]; exact hs
        simp only [Bool.false_eq_true, if_false]
        rw [(L.sQ_old hb.1).2, (L.sQ_old hb.1).1, h8']; exact ⟨rfl, rfl⟩
      · simp only [if_true]
        rw [(L.sQ_copy e₀ he₀).1, (L.sQ_copy e₀ he₀).2, hs,
          (L.is8_so hb.1 (L.s8_true hs).2).2, ty.1]; exact ⟨rfl, rfl⟩
    have d2 : L.sQ.dim (L.sQ.esp e₀) = Γ.dim (Γ.esp e₀) ∧ L.sQ.so (L.sQ.esp e₀) = Γ.so (Γ.esp e₀) := by
      rw [(L.sQ_ord he₀).2, (L.sQ_old hb.2).2, (L.sQ_old hb.2).1,
        L.esp_not8 (L.take_lt he₀) hb.2]; exact ⟨rfl, rfl⟩
    have hag : ∀ t ∈ (⟨e₀, true⟩ : Step) :: [⟨e₀, false⟩, ⟨e₀, true⟩, ⟨e₀, false⟩],
        StepAgree L.sQ Γ Q W.Q t := by
      intro t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact ⟨hq, by simp only [Step.src, Step.tgt, if_true, Bool.false_eq_true, if_false,
          d1.1, d1.2, d2.1, d2.2, and_self]⟩
    rw [wtrace_congr2 _ _ _ _ _ _ hag]
    exact hinv
  · -- standard nodes
    intro v hv hs r hr t ht
    change v < L.nV + L.n₀ at hv
    by_cases hl : v < L.P.nV
    · have hs' : std v = true := by simpa [std', hl] using hs
      rw [(L.sQ_old hl).2] at hr ht
      cases h8v : L.P.is8 v
      · rw [h8v] at hr ht
        simp only [Bool.false_eq_true, if_false] at hr ht
        cases hso : Γ.so v
        · rw [L.sQ_mom_sp hQsp hl hso hr ht]; exact W.flat v hs' r hr t ht
        · rw [L.sQ_mom_so hQ1 hl hso h8v]; exact W.flat v hs' r hr t ht
      · exact L.sQ_mom_8 hl h8v r t
    · by_cases hl2 : v < L.P.nV + L.n₀
      · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
        have he : e < L.n₀ := by omega
        have hs' : L.s8 e = false := by simpa [std', hl, hl2] using hs
        rw [L.sQ_mom_copy he, hs']; rfl
      · obtain ⟨w, rfl⟩ : ∃ w, v = w + L.n₀ := ⟨v - L.n₀, by omega⟩
        have hs' : std w = true := by
          have : std' (w + L.n₀) = std w := by simp [std', hl, hl2]
          rw [← this]; exact hs
        rw [(L.sQ_hi (by omega)).2] at hr ht
        rw [L.sQ_mom_hi hQ1 (by omega)]
        exact W.flat w hs' r hr t ht
  · -- special nodes
    intro sn hm k hk
    rw [← W.sflat sn hm k hk]
    unfold SNode.F
    refine fsum_congr _ fun i hi => ?_
    have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    have hcl := hcsN sn hm _ hci
    have h8i := L.is8_false_of_ρ hcl (L.snOK4_not8 (hsn sn hm) hi)
    have hd : L.sQ.dim (sn.c i) = Γ.dim (sn.c i) := by rw [(L.sQ_old hcl).2, h8i]; rfl
    have hso : L.sQ.so (sn.c i) = Γ.so (sn.c i) := (L.sQ_old hcl).1
    have hpi : sn.pi L.sQ i k = sn.pi Γ i k := by unfold SNode.pi; rw [hso, hd]
    rw [hd, hpi]
    refine tr_congr (mmul_congr (MEq.refl _ _ _) ?_)
    intro r hr t ht
    cases hs : Γ.so (sn.c i)
    · exact L.sQ_mom_sp hQsp hcl hs hr ht
    · exact L.sQ_mom_so hQ1 hcl hs h8i r t
  · -- `SnOK4` for the split
    intro sn hm
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem' sn hne
    have hc0l := hcsN sn hm _ hc0
    have hτ0 : L.split.τ' (sn.c 0) = L.τ' (sn.c 0) := by
      rw [hτ', if_pos (by omega)]; unfold τS τ'; rw [if_pos hc0l, if_pos hc0l]
    refine ⟨hne, hnd, fun v hv => by have := hlt v hv; change v < L.nV + L.n₀; omega,
      fun v hv => ?_, by rw [hτ0]; exact hng, fun i hi => ?_⟩
    · change v < L.nV + L.n₀ at hv
      rw [hτ0]
      by_cases hl : v < L.P.nV
      · have hr : L.split.real v = (!(L.P.virt v || L.P.is8 v)) := by
          rw [hreal, if_pos (by omega)]; simp [vS, hl]
        have ht : L.split.τ' v = L.τ' v := by rw [hτ', if_pos (by omega)]; simp [τS, τ', hl]
        have hs : std' v = std v := by simp [std', hl]
        have hLr : L.real v = !L.P.virt v := by simp [real, hl]
        rw [hr, ht, hs, hiff v (by have := L.nV_le; omega), hLr]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          have hvm : v ∈ sn.cs := (hiff v (by have := L.nV_le; omega)).mpr
            ⟨by rw [hLr]; exact h1, h2, h3⟩
          rw [L.is8_false_of_ρ hl (L.snOK4_mem_not8 (hsn sn hm) hvm)]
          simpa using h1
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          revert h1; cases L.P.virt v <;> simp
      · constructor
        · intro hvm; exact absurd (hcsN sn hm v hvm) hl
        · rintro ⟨h1, h2, h3⟩
          exfalso
          by_cases hl2 : v < L.P.nV + L.n₀
          · rw [hreal, if_pos hl2] at h1
            simp only [vS, hl, if_false, Bool.not_not] at h1
            rw [hτ', if_pos hl2] at h3
            simp only [τS, hl, if_false] at h3
            obtain ⟨he, h8e⟩ := L.s8_true h1
            have hb := (L.P_bnd he).1
            have m := L.P.wt_role D hfs hb (L.P_virt_of_is8 h8e)
            rw [(L.P.is8_true h8e).2] at m
            have h4 := (mx_soV8 m).1
            have hc0r := ((hiff _ (hlt _ hc0)).mp hc0).1
            have hn4 := L.real_not_D4 D hfs (hlt _ hc0) hc0r
              (L.snOK4_not8 (hsn sn hm) (List.length_pos_iff.mpr hne))
            have : L.τ' (sn.c 0) = L.P.τ (sn.c 0) := by unfold τ'; rw [if_pos hc0l]
            rw [h3, this] at h4
            exact hn4 (by unfold τ'; rw [if_pos hc0l]; exact h4)
          · rw [hreal, if_neg hl2] at h1
            have hs : std' v = std (v - L.n₀) := by simp [std', hl, hl2]
            rw [hs] at h2
            rw [hτ', if_neg hl2] at h3
            have hw : v - L.n₀ < L.nV := by omega
            have hLr : L.real (v - L.n₀) = true := by
              simp only [real, show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]; exact h1
            have hLt : L.τ' (v - L.n₀) = L.τ4 (v - L.n₀) := by
              simp [τ', show ¬ (v - L.n₀ < L.P.nV) by omega]
            have := (hiff (v - L.n₀) hw).mpr ⟨hLr, h2, by rw [hLt, h3]⟩
            have := hcsN sn hm _ this
            omega
    · have hci : sn.c i ∈ sn.cs := by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
      have hcl := hcsN sn hm _ hci
      have h8i := L.is8_false_of_ρ hcl (L.snOK4_not8 (hsn sn hm) hi)
      have e1 : L.split.ρ' (sn.c i) = L.ρ' (sn.c i) := by
        show (if sn.c i < L.P.nV + L.n₀ then L.ρS (sn.c i) else .uspF 2) = _
        rw [if_pos (by omega)]; unfold ρS ρ'; rw [if_pos hcl, if_pos hcl]
      have e2 : L.sQ.dim (sn.c i) = Γ.dim (sn.c i) := by rw [(L.sQ_old hcl).2, h8i]; rfl
      have hg := hgen i hi
      show match roleM (L.split.ρ' (sn.c i)) with
        | some M => ∀ A < sn.ng, ∀ r < L.sQ.dim (sn.c i), ∀ t < L.sQ.dim (sn.c i),
            sn.gen i A r t = M.gen A r t
        | none => False
      rw [e1, e2]; exact hg
  · -- coverage
    intro v hv hr hs
    change v < L.nV + L.n₀ at hv
    by_cases hl : v < L.P.nV
    · rw [hreal, if_pos (by omega)] at hr
      simp only [vS, hl, if_true, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at hr
      have hs' : std v = false := by simpa [std', hl] using hs
      exact Or.inl (hcov v (by have := L.nV_le; omega) (by simp [real, hl, hr.1]) hs')
    · by_cases hl2 : v < L.P.nV + L.n₀
      · rw [hreal, if_pos hl2] at hr
        right
        refine ⟨by rw [hsP]; exact hl2, ?_⟩
        show L.ρS v = .soV 8
        simp [ρS, hl]
      · exfalso
        rw [hreal, if_neg hl2] at hr
        have hs' : std (v - L.n₀) = false := by
          have : std' v = std (v - L.n₀) := by simp [std', hl, hl2]
          rw [← this]; exact hs
        obtain ⟨sn, hm, hvm⟩ := hcov (v - L.n₀) (by omega)
          (by simp only [real, show ¬ (v - L.n₀ < L.P.nV) by omega, if_false]; exact hr) hs'
        have := hcsN sn hm _ hvm
        omega
  · -- `SO(4)` nodes
    intro v hv h0 hF
    change v < L.nV + L.n₀ at hv
    change L.P.nV + L.n₀ ≤ v at h0
    change L.isF (v - L.n₀) = false at hF
    have : std' v = std (v - L.n₀) := by
      simp [std', show ¬ (v < L.P.nV) by omega, show ¬ (v < L.P.nV + L.n₀) by omega]
    rw [this]; exact h4std (v - L.n₀) (by omega) (by omega) hF
  · -- the mixed `SO(8)` F-terms
    intro a ha A hA
    let h : Nat → GI := fun e => if L.s8 e = true ∧ D.φ (L.P.τ (Γ.eso e)) = a then
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (Γ.dim (Γ.esp e)) (W.Q e))) else 0
    have step1 : ∀ v < L.split.nV, (if (L.split.real v = true ∧ std' v = false ∧
        v < L.split.P.nV ∧ L.split.P.ρ v = .soV 8) ∧ D.φ (L.split.τ' v) = a then
        tr 8 (mmul 8 (ml_so8Gen (mx_lab (L.split.wQ D v)) A) (mom L.sQ Q v)) else 0) =
        fsum Γ.ne (fun e => if v = L.P.nV + e then h e else 0) := by
      intro v _
      by_cases hl : v < L.P.nV
      · rw [if_neg]
        · exact (fsum_eq_zero _ fun e _ => if_neg (by omega)).symm
        rintro ⟨⟨h1, _, _, h4⟩, _⟩
        rw [hreal, if_pos (by omega)] at h1
        simp only [vS, hl, if_true, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
        change L.ρS v = .soV 8 at h4
        simp only [ρS, hl, if_true] at h4
        have : L.P.is8 v = true := by unfold LPat.is8; rw [h1.1, h4]; rfl
        rw [h1.2] at this; exact absurd this (by decide)
      · by_cases hl2 : v < L.P.nV + L.n₀
        · obtain ⟨e, rfl⟩ : ∃ e, v = L.P.nV + e := ⟨v - L.P.nV, by omega⟩
          have he : e < L.n₀ := by omega
          rw [fsum_single (L.take_lt he) (fun e' _ h' => if_neg (by omega)), if_pos rfl]
          have hr : L.split.real (L.P.nV + e) = L.s8 e := by
            rw [hreal, if_pos hl2]; simp [vS, hl]
          have hs : std' (L.P.nV + e) = !L.s8 e := by simp [std', hl, hl2]
          have ht : L.split.τ' (L.P.nV + e) = L.P.τ (Γ.eso e) := by
            rw [hτ', if_pos hl2]; simp [τS, hl]
          have hρ : L.split.P.ρ (L.P.nV + e) = .soV 8 := by
            show L.ρS _ = _; simp [ρS, hl]
          have hw : L.split.wQ D (L.P.nV + e) = wAt (D.hyp (L.P.σ e)) (D.φ (L.P.τ (Γ.eso e))) := by
            show (if L.P.nV + e < L.P.nV + L.n₀ then L.splitP.wt D (L.P.nV + e) else _) = _
            rw [if_pos hl2]
            show wAt (D.hyp (L.P.σ (L.repS (L.P.nV + e)))) (D.φ (L.τS (L.P.nV + e))) = _
            simp [repS, τS, hl]
          rw [hr, hs, ht, hρ, hw]
          cases hse : L.s8 e
          · simp [h, hse]
          · simp only [Bool.not_true, true_and, and_true]
            show _ = h e
            simp only [h, hse, true_and]
            by_cases hfa : D.φ (L.P.τ (Γ.eso e)) = a
            · rw [if_pos ⟨hl2, hfa⟩, if_pos hfa]
              have hmc : mom L.sQ Q (L.P.nV + e) = soC (Γ.dim (Γ.esp e)) (Q e) := by
                funext r t; rw [L.sQ_mom_copy he, hse]; rfl
              rw [hmc]
              exact htr e (L.take_lt he) hse _ A hA
            · rw [if_neg (fun h' => hfa h'.2), if_neg hfa]
        · rw [if_neg]
          · refine (fsum_eq_zero _ fun e he => ?_).symm
            by_cases hv : v = L.P.nV + e
            · rw [if_pos hv]
              show (if L.s8 e = true ∧ _ then _ else _) = 0
              rw [if_neg]; rintro ⟨hs, _⟩; have := (L.s8_true hs).1; omega
            · rw [if_neg hv]
          rintro ⟨⟨_, _, h3, _⟩, _⟩
          rw [hsP] at h3; exact hl2 h3
    rw [fsum_congr _ step1, fsum_comm]
    have step2 : ∀ e < Γ.ne, fsum L.split.nV (fun v => if v = L.P.nV + e then h e else 0) = h e := by
      intro e he
      by_cases hlt : L.P.nV + e < L.split.nV
      · rw [fsum_single hlt (fun v _ hv => if_neg hv), if_pos rfl]
      · rw [fsum_eq_zero _ fun v hv => if_neg (by omega)]
        show 0 = (if L.s8 e = true ∧ _ then _ else _)
        rw [if_neg]
        rintro ⟨hs, _⟩
        have := (L.s8_true hs).1
        change ¬ (L.P.nV + e < L.nV + L.n₀) at hlt
        have := L.nV_le; omega
    rw [fsum_congr _ step2]
    have hz : fsum Γ.ne h = tr 8 (mmul 8 (ml_so8Gen 0 A) (fun r t => fsum Γ.ne (fun e =>
        (if L.s8 e = true ∧ D.φ (L.P.τ (Γ.eso e)) = a then soC (Γ.dim (Γ.esp e)) (W.Q e)
          else fun _ _ => 0) r t))) := by
      rw [mx_tr_fsum]
      refine fsum_congr _ fun e _ => ?_
      show (if _ then _ else _) = _
      split
      · rfl
      · rw [mx_tr_zero _ _ _ (fun _ _ _ _ => rfl)]
    rw [hz]
    refine mx_tr_zero _ _ _ (fun r hr t ht => ?_)
    have step3 : ∀ e < Γ.ne, (if L.s8 e = true ∧ D.φ (L.P.τ (Γ.eso e)) = a then
        soC (Γ.dim (Γ.esp e)) (W.Q e) else fun _ _ => (0 : GI)) r t =
        fsum L.P.nV (fun u => if Γ.eso e = u ∧ (L.P.is8 u = true ∧ D.φ (L.P.τ u) = a) then
          soC (Γ.dim (Γ.esp e)) (W.Q e) r t else 0) := by
      intro e he
      by_cases h0 : e < L.n₀
      · rw [fsum_single (p := Γ.eso e) (L.P_bnd h0).1 (fun u _ hu => if_neg
          (fun (h' : Γ.eso e = u ∧ _) => hu h'.1.symm))]
        rw [L.s8_of h0]
        by_cases hh : L.P.is8 (Γ.eso e) = true ∧ D.φ (L.P.τ (Γ.eso e)) = a
        · rw [if_pos hh, if_pos ⟨rfl, hh⟩]
        · rw [if_neg hh, if_neg (fun h' => hh h'.2)]
      · rw [if_neg (fun h' => by have := (L.s8_true h'.1).1; omega)]
        refine (fsum_eq_zero _ fun u hu => if_neg ?_).symm
        rintro ⟨hu', _⟩
        have := (L.e_so e he (by omega)).1; omega
    rw [fsum_congr _ step3, fsum_comm]
    refine fsum_eq_zero _ fun u hu => ?_
    by_cases hc : L.P.is8 u = true ∧ D.φ (L.P.τ u) = a
    · obtain ⟨hso, hd⟩ := L.is8_so hu hc.1
      have hm := W.flat u (h8 u hu hc.1) r (by rw [hd]; exact hr) t (by rw [hd]; exact ht)
      rw [mx_mom_so L.wf W.Q hso] at hm
      refine Eq.trans ?_ hm
      refine fsum_congr _ fun e _ => ?_
      by_cases hh : Γ.eso e = u
      · rw [if_pos ⟨hh, hc⟩, if_pos hh]
      · rw [if_neg (fun h' => hh h'.1), if_neg hh]
    · exact fsum_eq_zero _ fun e _ => if_neg (fun h' => hc h'.2)

end LPat4

end N2.HU
