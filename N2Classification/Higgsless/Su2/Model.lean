import N2Classification.Higgsless.Su2.Nodes
import N2Classification.Higgsless.Su2.Data

/-!
# The `SU(2)` world as a `QModel4` (`su2_`)

Every hyper `k` of a flavor-free `SU(2)`-world content is one edge `(2k, 2k+1)` of the quiver
`s2Γ`: a trifundamental at `p < q < r` is `SO(4)_{q,r} – USp(2)_p`, a `½(2_p, 3_t)` is
`SO(3)_t – USp(2)_p`, a `½(2_p)` is `SO(1) – USp(2)_p` (virtual `SO(1)`).  `s2M` is the
`QModel4` (`Upper/So4/Bridge4.lean`, branch `ub-so4`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

section
variable (fs : List Factor) (c : List SHyper)

def s2Dl (k : Nat) : List Nat := su2Dl fs.length (hy c k)
def s2Tl (k : Nat) : List Nat := su2Tl fs.length (hy c k)
/-- Trifundamental. -/
def s2T (k : Nat) : Bool := (s2Tl fs c k).isEmpty && ((s2Dl fs c k).length == 3)
/-- `½(2,3)`. -/
def s2M (k : Nat) : Bool := (s2Tl fs c k).length == 1
def s2p (k : Nat) : Nat := (s2Dl fs c k).getD 0 0
def s2q (k : Nat) : Nat := (s2Dl fs c k).getD 1 0
def s2r (k : Nat) : Nat := (s2Dl fs c k).getD 2 0
def s2t (k : Nat) : Nat := (s2Tl fs c k).getD 0 0

/-- The quiver. -/
def s2Γ : OSQ :=
  ⟨fun v => v % 2 == 0,
   fun v => if v % 2 = 1 then 2 else if s2T fs c (v / 2) then 4 else if s2M fs c (v / 2) then 3 else 1,
   (List.range c.length).map fun k => (2 * k, 2 * k + 1)⟩

def s2slot (v : Nat) : Nat :=
  if v % 2 = 1 then s2p fs c (v / 2) else if s2T fs c (v / 2) then s2q fs c (v / 2)
  else if s2M fs c (v / 2) then s2t fs c (v / 2) else fs.length

def s2s4 (v : Nat) : Bool := v % 2 == 0 && s2T fs c (v / 2)

end

theorem s2Γ_ne (fs : List Factor) (c : List SHyper) : (s2Γ fs c).ne = c.length := by
  simp [s2Γ, OSQ.ne]

theorem s2Γ_eso (fs : List Factor) (c : List SHyper) {e : Nat} (he : e < c.length) :
    (s2Γ fs c).eso e = 2 * e := by
  simp [s2Γ, OSQ.eso, List.getD_eq_getElem?_getD, he]

theorem s2Γ_esp (fs : List Factor) (c : List SHyper) {e : Nat} (he : e < c.length) :
    (s2Γ fs c).esp e = 2 * e + 1 := by
  simp [s2Γ, OSQ.esp, List.getD_eq_getElem?_getD, he]

/-! ## The three cases of a hyper -/

section
variable {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c)
include C

theorem s2_hy_mem {k : Nat} (hk : k < c.length) : hy c k ∈ c := by
  show c.getD k dH ∈ c
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _

/-- **Case data of hyper `k`.** -/
theorem s2_cases {k : Nat} (hk : k < c.length) :
    (s2T fs c k = false ∧ s2M fs c k = false ∧ s2Tl fs c k = [] ∧ s2Dl fs c k = [s2p fs c k]) ∨
    (s2T fs c k = true ∧ s2M fs c k = false ∧ s2Tl fs c k = [] ∧
      s2Dl fs c k = [s2p fs c k, s2q fs c k, s2r fs c k]) ∨
    (s2T fs c k = false ∧ s2M fs c k = true ∧ s2Tl fs c k = [s2t fs c k] ∧
      s2Dl fs c k = [s2p fs c k]) := by
  rcases C.typed (s2_hy_mem C hk) with ⟨hT, a, hD⟩ | ⟨hT, a, b, d, hD⟩ | ⟨t, a, hT, hD⟩
  · left; simp only [s2T, s2M, s2p, s2Tl, s2Dl]; rw [hT, hD]; simp
  · right; left; simp only [s2T, s2M, s2p, s2q, s2r, s2Tl, s2Dl]; rw [hT, hD]; simp
  · right; right; simp only [s2T, s2M, s2p, s2t, s2Tl, s2Dl]; rw [hT, hD]; simp

theorem s2_w_mem {k : Nat} (hk : k < c.length) {x : Nat} (hx : x ∈ s2Dl fs c k) :
    x < fs.length ∧ wAt (hy c k) x = [1] := su2_mem_Dl.mp hx

theorem s2_wt_mem {k : Nat} (hk : k < c.length) {x : Nat} (hx : x ∈ s2Tl fs c k) :
    x < fs.length ∧ wAt (hy c k) x = [2] := su2_mem_Tl.mp hx

theorem s2_zero {k : Nat} (hk : k < c.length) {x : Nat} (hx : x < fs.length)
    (hd : x ∉ s2Dl fs c k) (ht : x ∉ s2Tl fs c k) : wAt (hy c k) x = [0] :=
  su2_zero_of (C.hw _ (s2_hy_mem C hk)) hx hd ht

theorem s2_triv {k : Nat} (hk : k < c.length) {x : Nat} (hx : x < fs.length)
    (hd : x ∉ s2Dl fs c k) (ht : x ∉ s2Tl fs c k) : TrivAt (gaugeOf fs) (hy c k) x := by
  unfold TrivAt; rw [s2_zero C hk hx hd ht, fac_gaugeOf fs hx, getD_A1 C.hA hx]; rfl

theorem s2_p_lt {k : Nat} (hk : k < c.length) : s2p fs c k < fs.length := by
  rcases s2_cases C hk with ⟨_, _, _, hD⟩ | ⟨_, _, _, hD⟩ | ⟨_, _, _, hD⟩ <;>
    exact (s2_w_mem C hk (by rw [hD]; simp)).1

theorem s2_A1 {x : Nat} (hx : x < fs.length) : fs.getD x .G2 = .A 1 := getD_A1 C.hA hx

end

/-! ## The configuration -/

section
variable (fs : List Factor) (c : List SHyper)

/-- The first trifundamental with a leg at `a`. -/
def s2first (a : Nat) : Option Nat :=
  (List.range c.length).find? fun k => s2T fs c k && decide (a ∈ s2Dl fs c k)

/-- The sign of the leg of `k` at `a`: `+1` for the first trifundamental at `a`. -/
def s2σ (k a : Nat) : Bool := s2first fs c a == some k

/-- **The configuration.** -/
def s2Q : Config GI := fun k =>
  if s2T fs c k then su2Qt (s2σ fs c k (s2p fs c k)) (s2σ fs c k (s2q fs c k)) (s2σ fs c k (s2r fs c k))
  else if s2M fs c k then su2Qm else su2Qd

end

/-! ## Node facts -/

section
variable {fs : List Factor} {c : List SHyper}

theorem s2_odd (k : Nat) : (2 * k + 1) % 2 = 1 := by omega
theorem s2_even (k : Nat) : (2 * k) % 2 = 0 := by omega
theorem s2_div_odd (k : Nat) : (2 * k + 1) / 2 = k := by omega
theorem s2_div_even (k : Nat) : (2 * k) / 2 = k := by omega

theorem s2_so_even (k : Nat) : (s2Γ fs c).so (2 * k) = true := by simp [s2Γ]
theorem s2_so_odd (k : Nat) : (s2Γ fs c).so (2 * k + 1) = false := by simp [s2Γ]
theorem s2_dim_odd (k : Nat) : (s2Γ fs c).dim (2 * k + 1) = 2 := by
  simp only [s2Γ]; rw [if_pos (s2_odd k)]
theorem s2_dim_even (k : Nat) : (s2Γ fs c).dim (2 * k) =
    if s2T fs c k then 4 else if s2M fs c k then 3 else 1 := by
  simp only [s2Γ]; rw [if_neg (by omega), s2_div_even]
theorem s2_slot_odd (k : Nat) : s2slot fs c (2 * k + 1) = s2p fs c k := by
  simp only [s2slot]; rw [if_pos (s2_odd k), s2_div_odd]
theorem s2_slot_even (k : Nat) : s2slot fs c (2 * k) =
    if s2T fs c k then s2q fs c k else if s2M fs c k then s2t fs c k else fs.length := by
  simp only [s2slot]; rw [if_neg (by omega), s2_div_even]
theorem s2_s4_odd (k : Nat) : s2s4 fs c (2 * k + 1) = false := by
  simp only [s2s4]; simp
theorem s2_s4_even (k : Nat) : s2s4 fs c (2 * k) = s2T fs c k := by
  simp only [s2s4, s2_div_even]; simp

/-- `v = 2k` or `v = 2k + 1`. -/
theorem s2_split (v : Nat) : v = 2 * (v / 2) ∨ v = 2 * (v / 2) + 1 := by omega

end

/-! ## Weights by case -/

section
variable {fs : List Factor} {c : List SHyper} (C : Su2Ctx fs c)
include C

theorem s2_T_facts {k : Nat} (hk : k < c.length) (hT : s2T fs c k = true) :
    s2Tl fs c k = [] ∧ s2Dl fs c k = [s2p fs c k, s2q fs c k, s2r fs c k] ∧
    s2p fs c k < s2q fs c k ∧ s2q fs c k < s2r fs c k ∧ s2r fs c k < fs.length ∧
    wAt (hy c k) (s2p fs c k) = [1] ∧ wAt (hy c k) (s2q fs c k) = [1] ∧
    wAt (hy c k) (s2r fs c k) = [1] := by
  rcases s2_cases C hk with ⟨h1, _⟩ | ⟨_, _, hTl, hD⟩ | ⟨h1, _⟩
  · rw [h1] at hT; cases hT
  · have hs := (su2_Dl_pairwise (n := fs.length) (h := hy c k))
    rw [show su2Dl fs.length (hy c k) = s2Dl fs c k from rfl, hD] at hs
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hs
    refine ⟨hTl, hD, hs.1.1, hs.2.1, (s2_w_mem C hk (by rw [hD]; simp)).1,
      (s2_w_mem C hk (by rw [hD]; simp)).2, (s2_w_mem C hk (by rw [hD]; simp)).2,
      (s2_w_mem C hk (by rw [hD]; simp)).2⟩
  · rw [h1] at hT; cases hT

theorem s2_M_facts {k : Nat} (hk : k < c.length) (hT : s2T fs c k = false)
    (hM : s2M fs c k = true) :
    s2Tl fs c k = [s2t fs c k] ∧ s2Dl fs c k = [s2p fs c k] ∧ s2t fs c k < fs.length ∧
    s2p fs c k ≠ s2t fs c k ∧ wAt (hy c k) (s2p fs c k) = [1] ∧ wAt (hy c k) (s2t fs c k) = [2] := by
  rcases s2_cases C hk with ⟨_, h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, hTl, hD⟩
  · rw [h1] at hM; cases hM
  · rw [h1] at hT; cases hT
  · have wp := s2_w_mem C hk (x := s2p fs c k) (by rw [hD]; simp)
    have wt := s2_wt_mem C hk (x := s2t fs c k) (by rw [hTl]; simp)
    refine ⟨hTl, hD, wt.1, fun e => ?_, wp.2, wt.2⟩
    rw [e, wt.2] at wp; exact absurd wp.2 (by decide)

theorem s2_D_facts {k : Nat} (hk : k < c.length) (hT : s2T fs c k = false)
    (hM : s2M fs c k = false) :
    s2Tl fs c k = [] ∧ s2Dl fs c k = [s2p fs c k] ∧ wAt (hy c k) (s2p fs c k) = [1] := by
  rcases s2_cases C hk with ⟨_, _, hTl, hD⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
  · exact ⟨hTl, hD, (s2_w_mem C hk (x := s2p fs c k) (by rw [hD]; simp)).2⟩
  · rw [h1] at hT; cases hT
  · rw [h1] at hM; cases hM

end

end N2.HU
