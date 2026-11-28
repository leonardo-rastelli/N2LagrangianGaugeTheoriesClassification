import N2Classification.Higgsless.Cover.ETBasic
import N2Classification.Higgsless.Upper.So4.Main

/-!
# Skeleton patterns with `SO(4)` nodes: `LPat4` (`so4_`)

`LPat4 s Γ` places an orthosymplectic quiver `Γ` with `SO(4)` nodes on a skeleton `s`:
* its first `n₀` edges form `Γ.take n₀`, placed by an ordinary `LPat` (`P`, nodes `< P.nV`);
* the remaining edges are `SO(4)` edges: `eso e` is an `SO(4)` node (`P.nV ≤ eso e`,
  `isF = false`) at an `so4` skeleton node (`τ4`), `esp e` a `USp(4)` node acting through `□`
  (a node of `P` with role `uspF 2`, or an extra node `isF = true` at a `C₂` skeleton node), and
  the hyper is the half-hyper of the `so4` skeleton edge `σ4 e`.

`LPat4.qmodel`: the `QModel4` of a realisation; `LPat4.exWitness`: an `ExWitness` on `Γ` whose
`SO(4)` nodes are standard gives `HasHiggsWitness`.
-/

namespace N2.HW.OSQ

/-- The quiver with its first `n₀` edges. -/
def take (Γ : OSQ) (n₀ : Nat) : OSQ := ⟨Γ.so, Γ.dim, Γ.edges.take n₀⟩

theorem take_ne {Γ : OSQ} {n₀ : Nat} (h : n₀ ≤ Γ.ne) : (Γ.take n₀).ne = n₀ := by
  unfold take OSQ.ne; simp only [List.length_take]; unfold OSQ.ne at h; omega

theorem take_get {Γ : OSQ} {n₀ e : Nat} (he : e < n₀) :
    (Γ.take n₀).edges.getD e (0, 0) = Γ.edges.getD e (0, 0) := by
  unfold take
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos he]

theorem take_eso {Γ : OSQ} {n₀ e : Nat} (he : e < n₀) : (Γ.take n₀).eso e = Γ.eso e := by
  unfold OSQ.eso; rw [take_get he]
theorem take_esp {Γ : OSQ} {n₀ e : Nat} (he : e < n₀) : (Γ.take n₀).esp e = Γ.esp e := by
  unfold OSQ.esp; rw [take_get he]

end N2.HW.OSQ

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- **A pattern with `SO(4)` nodes on a skeleton.** -/
structure LPat4 (s : Skeleton) (Γ : OSQ) where
  n₀ : Nat
  P : LPat s (Γ.take n₀)
  nV : Nat
  isF : Nat → Bool
  τ4 : Nat → Nat
  σ4 : Nat → Nat
  rep4 : Nat → Nat
  wf : Γ.WF
  n₀_le : n₀ ≤ Γ.ne
  nV_le : P.nV ≤ nV
  e_so : ∀ e < Γ.ne, n₀ ≤ e → P.nV ≤ Γ.eso e ∧ Γ.eso e < nV ∧ isF (Γ.eso e) = false
  e_sp : ∀ e < Γ.ne, n₀ ≤ e → Γ.esp e < nV ∧
    (Γ.esp e < P.nV → P.virt (Γ.esp e) = false ∧ P.ρ (Γ.esp e) = .uspF 2) ∧
    (P.nV ≤ Γ.esp e → isF (Γ.esp e) = true)
  e_sk : ∀ e < Γ.ne, n₀ ≤ e → σ4 e < s.edges.length ∧ (s.edges.getD (σ4 e) dE).half = true ∧
    (s.edges.getD (σ4 e) dE).b = τ4 (Γ.eso e) ∧
    (s.edges.getD (σ4 e) dE).a = (if Γ.esp e < P.nV then P.τ (Γ.esp e) else τ4 (Γ.esp e))
  σ4_inj : ∀ e < Γ.ne, ∀ e' < Γ.ne, n₀ ≤ e → n₀ ≤ e' → σ4 e = σ4 e' → e = e'
  n_4 : ∀ v < nV, P.nV ≤ v → isF v = false → τ4 v < s.nodes.length ∧ kindAt s (τ4 v) = .so4
  n_F : ∀ v < nV, P.nV ≤ v → isF v = true → τ4 v < s.nodes.length ∧
    rep4 v < Γ.ne ∧ n₀ ≤ rep4 v ∧ Γ.esp (rep4 v) = v
  n_sd : ∀ v < nV, P.nV ≤ v → Γ.so v = !isF v ∧ Γ.dim v = 4

theorem ssum_add' (n : Nat) (f g : Nat → Nat) :
    ssum n (fun b => f b + g b) = ssum n f + ssum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ssum_succ, ssum_succ, ssum_succ, ih]; omega

theorem ssum_three {n x y z : Nat} {f : Nat → Nat} (hx : x < n) (hy : y < n) (hz : z < n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ b < n, b ≠ x → b ≠ y → b ≠ z → f b = 0) : ssum n f = f x + f y + f z := by
  have e : ssum n f = ssum n (fun b => ((if b = x then f x else 0) + (if b = y then f y else 0)) +
      (if b = z then f z else 0)) := by
    unfold ssum
    congr 1
    apply List.map_congr_left
    intro b hb
    have hb' := List.mem_range.mp hb
    by_cases h1 : b = x
    · subst h1; simp [hxy, hxz]
    · by_cases h2 : b = y
      · subst h2; simp [h1, hyz]
      · by_cases h3 : b = z
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3, h b hb' h1 h2 h3]
  rw [e, ssum_add', ssum_add', ssum_single hx (fun b _ hb => by simp [hb]),
    ssum_single hy (fun b _ hb => by simp [hb]), ssum_single hz (fun b _ hb => by simp [hb])]
  simp

namespace LPat4
variable {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ) {fs : List Factor} {c : List SHyper}
  (D : RealData s fs c)

/-- The skeleton node of a pattern node. -/
def τ' (v : Nat) : Nat := if v < L.P.nV then L.P.τ v else L.τ4 v

theorem τ'_lt {v : Nat} (hv : v < L.nV) (hr : v < L.P.nV → L.P.virt v = false) :
    L.τ' v < s.nodes.length := by
  unfold τ'
  split
  · exact L.P.nlt v ‹_› (hr ‹_›)
  · cases h : L.isF v
    · exact (L.n_4 v hv (by omega) h).1
    · exact (L.n_F v hv (by omega) h).1

/-! ### The `SO(4)` edges -/

theorem e4_edge {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    kindAt s (s.edges.getD (L.σ4 e) dE).b = .so4 := by
  obtain ⟨_, _, hb, _⟩ := L.e_sk e he h0
  obtain ⟨h1, h2, h3⟩ := L.e_so e he h0
  rw [hb]; exact (L.n_4 _ h2 h1 h3).2

/-- The `so4` branch of `EdgeHyp` for an `SO(4)` edge. -/
theorem e4_hyp {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    Valid (gaugeOf fs) (D.hyp (L.σ4 e)) ∧ (D.hyp (L.σ4 e)).half = true ∧
    Charged3 (gaugeOf fs) (D.hyp (L.σ4 e)) (D.φ (L.τ' (Γ.esp e))) (D.φ (L.τ4 (Γ.eso e)))
      (D.ψ (L.τ4 (Γ.eso e))) ∧
    Role.uspF 2 ∈ roles (fs.getD (D.φ (L.τ' (Γ.esp e))) .G2)
      (wAt (D.hyp (L.σ4 e)) (D.φ (L.τ' (Γ.esp e)))) ∧
    wAt (D.hyp (L.σ4 e)) (D.φ (L.τ4 (Γ.eso e))) = [1] ∧
    wAt (D.hyp (L.σ4 e)) (D.ψ (L.τ4 (Γ.eso e))) = [1] ∧
    kindAt s (L.τ' (Γ.esp e)) = .fac (.C 2) := by
  obtain ⟨hk, hh, hb, ha⟩ := L.e_sk e he h0
  obtain ⟨_, hE⟩ := D.half_edge hk hh
  have h4 := L.e4_edge he h0
  obtain ⟨hv, hE⟩ := hE
  rw [if_pos h4] at hE
  obtain ⟨hka, _, _, _, hhalf, h3, hrole, w1, w2⟩ := hE
  rw [hb] at h3 w1 w2
  have ha' : (s.edges.getD (L.σ4 e) dE).a = L.τ' (Γ.esp e) := by rw [ha]; rfl
  rw [ha'] at h3 hrole hka
  exact ⟨hv, hhalf, h3, hrole, w1, w2, hka⟩

theorem e4_A1 {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    fs.getD (D.φ (L.τ4 (Γ.eso e))) .G2 = .A 1 ∧ fs.getD (D.ψ (L.τ4 (Γ.eso e))) .G2 = .A 1 := by
  obtain ⟨h1, h2, h3⟩ := L.e_so e he h0
  obtain ⟨hn, hk⟩ := L.n_4 _ h2 h1 h3
  have k1 := D.kind _ hn _ (self_mem_nodeFacs (s := s) (ψ := D.ψ) _)
  have k2 := D.kind _ hn _ (psi_mem_nodeFacs (φ := D.φ) hk)
  rw [hk] at k1 k2
  exact ⟨k1, k2⟩

/-- The weight of an extra `USp(4)` node. -/
def wF (v : Nat) : List Nat := wAt (D.hyp (L.σ4 (L.rep4 v))) (D.φ (L.τ4 v))

theorem esp4_real {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    Γ.esp e < L.P.nV → L.P.virt (Γ.esp e) = false := fun h => ((L.e_sp e he h0).2.1 h).1

theorem n4_facts {v : Nat} (hv : v < L.nV) (h0 : L.P.nV ≤ v) (hF : L.isF v = false) :
    Γ.so v = true ∧ Γ.dim v = 4 ∧ D.φ (L.τ4 v) < fs.length ∧ D.ψ (L.τ4 v) < fs.length ∧
    D.φ (L.τ4 v) ≠ D.ψ (L.τ4 v) ∧ fs.getD (D.φ (L.τ4 v)) .G2 = .A 1 ∧
    fs.getD (D.ψ (L.τ4 v)) .G2 = .A 1 := by
  obtain ⟨hn, hk⟩ := L.n_4 v hv h0 hF
  have hsd := L.n_sd v hv h0
  rw [hF] at hsd
  have k1 := D.kind _ hn _ (self_mem_nodeFacs (s := s) (ψ := D.ψ) _)
  have k2 := D.kind _ hn _ (psi_mem_nodeFacs (φ := D.φ) hk)
  rw [hk] at k1 k2
  exact ⟨hsd.1, hsd.2, D.φ_lt hn, facs_lt D.perm hn (psi_mem_nodeFacs hk), so4_ne D.perm hn hk,
    k1, k2⟩

theorem F_role {v : Nat} (hv : v < L.nV) (h0 : L.P.nV ≤ v) (hF : L.isF v = true) :
    Role.uspF 2 ∈ roles (fs.getD (D.φ (L.τ4 v)) .G2) (L.wF D v) ∧
      kindAt s (L.τ4 v) = .fac (.C 2) := by
  obtain ⟨_, hr, hr0, hesp⟩ := L.n_F v hv h0 hF
  obtain ⟨_, _, _, hrole, _, _, hk⟩ := L.e4_hyp D hr hr0
  have : L.τ' (Γ.esp (L.rep4 v)) = L.τ4 v := by rw [hesp]; unfold τ'; rw [if_neg (by omega)]
  rw [this] at hrole hk
  exact ⟨hrole, hk⟩

theorem C2_ne4 (D : RealData s fs c) {i : Nat} (hi : i < s.nodes.length) (hk : kindAt s i = .fac (.C 2)) :
    fs.getD (D.φ i) .G2 ≠ .D 4 := by
  have k := D.kind _ hi _ (self_mem_nodeFacs (s := s) (ψ := D.ψ) _)
  rw [hk] at k
  obtain ⟨_, h | ⟨_, h⟩⟩ := k <;> rw [h] <;> decide

/-- The weight of the hyper of an `SO(4)` edge at its `USp(4)` end. -/
theorem w_sp4 (hfs : ∀ f ∈ fs, f.Adm) {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    wAt (D.hyp (L.σ4 e)) (D.φ (L.τ' (Γ.esp e))) =
      (if Γ.esp e < L.P.nV then L.P.wt D (Γ.esp e) else L.wF D (Γ.esp e)) := by
  obtain ⟨_, _, _, hrole, _, _, hk⟩ := L.e4_hyp D he h0
  obtain ⟨hsp, hP, hFn⟩ := L.e_sp e he h0
  have hn := L.τ'_lt hsp (L.esp4_real he h0)
  have h4 := C2_ne4 D hn hk
  split
  · rename_i hlt
    obtain ⟨hr, hρ⟩ := hP hlt
    have hw := L.P.wt_role D hfs hlt hr
    have : L.τ' (Γ.esp e) = L.P.τ (Γ.esp e) := by unfold τ'; rw [if_pos hlt]
    rw [this] at hrole h4 ⊢
    rw [hρ] at hw
    exact cov_role_uniq h4 hrole hw rfl
  · rename_i hlt
    have hF := hFn (by omega)
    have hw := (L.F_role D hsp (by omega) hF).1
    have : L.τ' (Γ.esp e) = L.τ4 (Γ.esp e) := by unfold τ'; rw [if_neg hlt]
    rw [this] at hrole h4 ⊢
    exact cov_role_uniq h4 hrole hw rfl

theorem modelled4 {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) : Modelled fs (D.hyp (L.σ4 e)) := by
  obtain ⟨hv, hh, h3, hrole, w1, w2, _⟩ := L.e4_hyp D he h0
  obtain ⟨hab, had, hbd, ha, hb, hd, _, _, _, htr⟩ := h3
  obtain ⟨hA1, hA2⟩ := L.e4_A1 D he h0
  rw [len_gaugeOf] at ha hb hd
  have hM := tk_irrep_role hrole (show roleM (.uspF 2) = some (spinM 5 4 gam5 1 Jm true) from rfl)
  have mtriv : ∀ b < fs.length, b ≠ D.φ (L.τ' (Γ.esp e)) → b ≠ D.φ (L.τ4 (Γ.eso e)) →
      b ≠ D.ψ (L.τ4 (Γ.eso e)) → mdl fs (D.hyp (L.σ4 e)) b = trivM := fun b hb h1 h2 h3 =>
    QModel.mdl_triv (htr b (by rw [len_gaugeOf]; exact hb) h1 h2 h3)
  refine ⟨hv, hh, fun b hb => ?_, ?_⟩
  · by_cases h1 : b = D.φ (L.τ' (Γ.esp e))
    · subst h1; unfold hmod; rw [hM]; rfl
    · by_cases h2 : b = D.φ (L.τ4 (Γ.eso e))
      · subst h2; unfold hmod; rw [w1, hA1]; rfl
      · by_cases h3 : b = D.ψ (L.τ4 (Γ.eso e))
        · subst h3; unfold hmod; rw [w2, hA2]; rfl
        · have ht := htr b (by rw [len_gaugeOf]; exact hb) h1 h2 h3
          unfold hmod
          unfold TrivAt at ht
          rw [ht, SimpleData.zeroW, QModel.trivM_of_zero _ (QModel.replicate_all _)]; rfl
  · unfold nAsym
    rw [ssum_three ha hb hd hab had hbd (fun b hb h1 h2 h3 => by rw [mtriv b hb h1 h2 h3]; rfl)]
    unfold mdl hmod
    rw [hM, w1, hA1, w2, hA2]; rfl

/-! ### The `QModel4` of a realisation -/

section
variable (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : L.P.Uni D)

/-- The placed ordinary part. -/
noncomputable abbrev M0 : QModel (Γ.take L.n₀) fs c := (L.P.cpat D hfs hff hD hu).toQModel


noncomputable def slotQ (v : Nat) : Nat := if v < L.P.nV then (L.M0 D hfs hff hD hu).slot v else D.φ (L.τ4 v)
def wQ (v : Nat) : List Nat := if v < L.P.nV then L.P.wt D v else L.wF D v
noncomputable def heQ (e : Nat) : Nat :=
  if e < L.n₀ then (L.M0 D hfs hff hD hu).he e else c.idxOf (D.hyp (L.σ4 e))
def s4Q (v : Nat) : Bool := decide (L.P.nV ≤ v) && !L.isF v

theorem M0_slot (v : Nat) : (L.M0 D hfs hff hD hu).slot v =
    if L.P.virt v then fs.length else D.φ (L.P.τ v) := rfl

theorem slotQ_real {v : Nat} (hr : v < L.P.nV → L.P.virt v = false) :
    L.slotQ D hfs hff hD hu v = D.φ (L.τ' v) := by
  unfold slotQ τ'
  split
  · rw [M0_slot, hr ‹_›]; rfl
  · rfl


theorem hy_he4 {e : Nat} (he : e < Γ.ne) (h0 : L.n₀ ≤ e) :
    hy c (L.heQ D hfs hff hD hu e) = D.hyp (L.σ4 e) := by
  unfold heQ; rw [if_neg (by omega)]
  obtain ⟨hk, hh, _⟩ := L.e_sk e he h0
  exact getD_idxOf dH c _ (D.mem_c_of_flat (D.hyp_mem_flat hk hh))

theorem hy_M0 {e : Nat} (he : e < L.n₀) :
    hy c ((L.M0 D hfs hff hD hu).he e) =
      L.P.skPat.hypOf D (L.P.leaves D hfs hff hD) e :=
  (L.P.cpat D hfs hff hD hu).hy_he (by rw [OSQ.take_ne L.n₀_le]; exact he)

theorem he_mixed {e e' : Nat} (he : e < L.n₀) (he' : e' < Γ.ne) (h0 : L.n₀ ≤ e') :
    hy c ((L.M0 D hfs hff hD hu).he e) ≠ D.hyp (L.σ4 e') := by
  rw [L.hy_M0 D hfs hff hD hu he]
  have he0 : e < (Γ.take L.n₀).ne := by rw [OSQ.take_ne L.n₀_le]; exact he
  obtain ⟨hk', hh', hb', _⟩ := L.e_sk e' he' h0
  intro heq
  cases hv : L.P.virt ((Γ.take L.n₀).eso e)
  · rw [L.P.skPat.hypOf_edge D _ hv] at heq
    have hk := L.P.elt e he0 hv
    have hh := L.P.eh e he0 hv
    have := D.hyp_inj hff.2 hk hk' hh hh' heq
    have h4 := L.e4_edge he' h0
    change L.P.σ e = L.σ4 e' at this
    rw [← this, L.P.eb e he0 hv] at h4
    split at h4
    · exact L.P.kind _ (L.P.bnd e he0).2 (L.P.esp_real he0) h4
    · exact L.P.kind _ (L.P.bnd e he0).1 hv h4
  · have hl := (L.P.skPat.hypOf_leaf D (L.P.leaves D hfs hff hD) he0 hv).1
    rw [heq] at hl
    exact D.flat_Lc_disj hff.2 (D.hyp_mem_flat hk' hh') hl

theorem hy_he0 {e : Nat} (he : e < L.n₀) :
    hy c (L.heQ D hfs hff hD hu e) = hy c ((L.M0 D hfs hff hD hu).he e) := by
  unfold heQ; rw [if_pos he]

theorem s4Q_lo {v : Nat} (hv : v < L.P.nV) : L.s4Q v = false := by
  unfold s4Q; simp; omega

theorem s4Q_true {v : Nat} (h : L.s4Q v = true) : L.P.nV ≤ v ∧ L.isF v = false := by
  unfold s4Q at h; simp at h; exact ⟨h.1, h.2⟩

theorem eso_lt0 {e : Nat} (he : e < L.n₀) :
    Γ.eso e < L.P.nV ∧ Γ.esp e < L.P.nV := by
  have he0 : e < (Γ.take L.n₀).ne := by rw [OSQ.take_ne L.n₀_le]; exact he
  have := L.P.bnd e he0
  rw [OSQ.take_eso he, OSQ.take_esp he] at this; exact this

theorem slotQ_lo {v : Nat} (hv : v < L.P.nV) :
    L.slotQ D hfs hff hD hu v = (L.M0 D hfs hff hD hu).slot v := by
  unfold slotQ; rw [if_pos hv]

theorem wQ_lo {v : Nat} (hv : v < L.P.nV) : L.wQ D v = (L.M0 D hfs hff hD hu).w v := by
  unfold wQ; rw [if_pos hv]; rfl

theorem slotQ_hi {v : Nat} (hv : L.P.nV ≤ v) : L.slotQ D hfs hff hD hu v = D.φ (L.τ4 v) := by
  unfold slotQ; rw [if_neg (by omega)]

theorem F_model (hfs : ∀ f ∈ fs, f.Adm) {v : Nat} (hv : v < L.nV) (h0 : L.P.nV ≤ v)
    (hF : L.isF v = true) :
    RoleModel (fs.getD (D.φ (L.τ4 v)) .G2) (L.wF D v) false 4 := by
  obtain ⟨hn, _⟩ := L.n_F v hv h0 hF
  exact cov_role_model (cov_adm hfs (D.φ_lt hn)) (L.F_role D hv h0 hF).1 rfl

/-- **The `QModel4` of a realisation.** -/
noncomputable def qmodel : QModel4 Γ fs c where
  nV := L.nV
  slot := L.slotQ D hfs hff hD hu
  slot2 v := D.ψ (L.τ4 v)
  s4 := L.s4Q
  w := L.wQ D
  he := L.heQ D hfs hff hD hu
  wf := L.wf
  bnd e he := by
    by_cases h0 : e < L.n₀
    · have := L.eso_lt0 h0; have := L.nV_le; omega
    · exact ⟨(L.e_so e he (by omega)).2.1, (L.e_sp e he (by omega)).1⟩
  slot_le v hv := by
    by_cases h0 : v < L.P.nV
    · rw [L.slotQ_lo D hfs hff hD hu h0]
      exact (L.M0 D hfs hff hD hu).slot_le v h0
    · rw [L.slotQ_hi D hfs hff hD hu (by omega)]
      cases hF : L.isF v
      · exact Nat.le_of_lt (D.φ_lt (L.n_4 v hv (by omega) hF).1)
      · exact Nat.le_of_lt (D.φ_lt (L.n_F v hv (by omega) hF).1)
  virt v hv hs := by
    by_cases h0 : v < L.P.nV
    · rw [L.slotQ_lo D hfs hff hD hu h0] at hs
      exact (L.M0 D hfs hff hD hu).virt v h0 hs
    · rw [L.slotQ_hi D hfs hff hD hu (by omega)] at hs
      exfalso
      cases hF : L.isF v
      · have := D.φ_lt (L.n_4 v hv (by omega) hF).1; omega
      · have := D.φ_lt (L.n_F v hv (by omega) hF).1; omega
  s4_ok v hv h4 := by
    obtain ⟨h0, hF⟩ := L.s4Q_true h4
    rw [L.slotQ_hi D hfs hff hD hu h0]
    exact L.n4_facts D hv h0 hF
  he_lt e he := by
    by_cases h0 : e < L.n₀
    · unfold heQ; rw [if_pos h0]
      exact (L.M0 D hfs hff hD hu).he_lt e (by rw [OSQ.take_ne L.n₀_le]; exact h0)
    · unfold heQ; rw [if_neg h0]
      obtain ⟨hk, hh, _⟩ := L.e_sk e he (by omega)
      exact idxOf_lt (D.mem_c_of_flat (D.hyp_mem_flat hk hh))
  he_inj e he e' he' h := by
    have hh := congrArg (hy c) h
    by_cases h0 : e < L.n₀ <;> by_cases h0' : e' < L.n₀
    · unfold heQ at h; rw [if_pos h0, if_pos h0'] at h
      exact (L.M0 D hfs hff hD hu).he_inj e (by rw [OSQ.take_ne L.n₀_le]; exact h0) e'
        (by rw [OSQ.take_ne L.n₀_le]; exact h0') h
    · rw [L.hy_he0 D hfs hff hD hu h0, L.hy_he4 D hfs hff hD hu he' (by omega)] at hh
      exact (L.he_mixed D hfs hff hD hu h0 he' (by omega) hh).elim
    · rw [L.hy_he0 D hfs hff hD hu h0', L.hy_he4 D hfs hff hD hu he (by omega)] at hh
      exact (L.he_mixed D hfs hff hD hu h0' he (by omega) hh.symm).elim
    · rw [L.hy_he4 D hfs hff hD hu he (by omega), L.hy_he4 D hfs hff hD hu he' (by omega)] at hh
      obtain ⟨hk, hh1, _⟩ := L.e_sk e he (by omega)
      obtain ⟨hk', hh1', _⟩ := L.e_sk e' he' (by omega)
      exact L.σ4_inj e he e' he' (by omega) (by omega) (D.hyp_inj hff.2 hk hk' hh1 hh1' hh)
  ends e he := by
    by_cases h0 : e < L.n₀
    · obtain ⟨h1, h2⟩ := L.eso_lt0 h0
      rw [L.slotQ_lo D hfs hff hD hu h1, L.slotQ_lo D hfs hff hD hu h2, ← OSQ.take_eso h0,
        ← OSQ.take_esp h0]
      exact (L.M0 D hfs hff hD hu).ends e (by rw [OSQ.take_ne L.n₀_le]; exact h0)
    · obtain ⟨h1, _⟩ := L.e_so e he (by omega)
      rw [L.slotQ_hi D hfs hff hD hu h1, L.slotQ_real D hfs hff hD hu (L.esp4_real he (by omega))]
      exact Ne.symm (L.e4_hyp D he (by omega)).2.2.1.1
  ends2 e he h4 := by
    by_cases h0 : e < L.n₀
    · rw [L.s4Q_lo (L.eso_lt0 h0).1] at h4; exact absurd h4 (by decide)
    · rw [L.slotQ_real D hfs hff hD hu (L.esp4_real he (by omega))]
      exact Ne.symm (L.e4_hyp D he (by omega)).2.2.1.2.1
  modl e he := by
    by_cases h0 : e < L.n₀
    · rw [L.hy_he0 D hfs hff hD hu h0]
      exact (L.M0 D hfs hff hD hu).modl e (by rw [OSQ.take_ne L.n₀_le]; exact h0)
    · rw [L.hy_he4 D hfs hff hD hu he (by omega)]; exact L.modelled4 D he (by omega)
  w_so e he h4 hs := by
    by_cases h0 : e < L.n₀
    · have h1 := (L.eso_lt0 h0).1
      rw [L.hy_he0 D hfs hff hD hu h0, L.slotQ_lo D hfs hff hD hu h1, L.wQ_lo D hfs hff hD hu h1]
      rw [L.slotQ_lo D hfs hff hD hu h1] at hs
      rw [← OSQ.take_eso h0] at hs ⊢
      exact (L.M0 D hfs hff hD hu).w_so e (by rw [OSQ.take_ne L.n₀_le]; exact h0) hs
    · obtain ⟨h1, _, h3⟩ := L.e_so e he (by omega)
      exfalso; unfold s4Q at h4; simp at h4; have := h4 h1; rw [h3] at this; exact absurd this (by decide)
  w_s4 e he h4 := by
    by_cases h0 : e < L.n₀
    · rw [L.s4Q_lo (L.eso_lt0 h0).1] at h4; exact absurd h4 (by decide)
    · obtain ⟨h1, _, _⟩ := L.e_so e he (by omega)
      rw [L.hy_he4 D hfs hff hD hu he (by omega), L.slotQ_hi D hfs hff hD hu h1]
      obtain ⟨_, _, _, _, w1, w2, _⟩ := L.e4_hyp D he (by omega)
      exact ⟨w1, w2⟩
  w_sp e he hs := by
    by_cases h0 : e < L.n₀
    · have h2 := (L.eso_lt0 h0).2
      rw [L.hy_he0 D hfs hff hD hu h0, L.slotQ_lo D hfs hff hD hu h2, L.wQ_lo D hfs hff hD hu h2]
      rw [L.slotQ_lo D hfs hff hD hu h2] at hs
      rw [← OSQ.take_esp h0] at hs ⊢
      exact (L.M0 D hfs hff hD hu).w_sp e (by rw [OSQ.take_ne L.n₀_le]; exact h0) hs
    · rw [L.hy_he4 D hfs hff hD hu he (by omega),
        L.slotQ_real D hfs hff hD hu (L.esp4_real he (by omega)), L.w_sp4 D hfs he (by omega)]
      rfl
  triv e he b hb h1 h2 h3 := by
    by_cases h0 : e < L.n₀
    · obtain ⟨g1, g2⟩ := L.eso_lt0 h0
      rw [L.hy_he0 D hfs hff hD hu h0]
      rw [L.slotQ_lo D hfs hff hD hu g1, ← OSQ.take_eso h0] at h1
      rw [L.slotQ_lo D hfs hff hD hu g2, ← OSQ.take_esp h0] at h2
      exact (L.M0 D hfs hff hD hu).triv e (by rw [OSQ.take_ne L.n₀_le]; exact h0) b hb h1 h2
    · obtain ⟨g1, _, g3⟩ := L.e_so e he (by omega)
      rw [L.hy_he4 D hfs hff hD hu he (by omega)]
      rw [L.slotQ_hi D hfs hff hD hu g1] at h1
      rw [L.slotQ_real D hfs hff hD hu (L.esp4_real he (by omega))] at h2
      have h3' := h3 (by unfold s4Q; simp; exact ⟨g1, g3⟩)
      exact (L.e4_hyp D he (by omega)).2.2.1.2.2.2.2.2.2.2.2.2 b (by rw [len_gaugeOf]; exact hb) h2 h1 h3'
  ndim v hv h4 := by
    by_cases h0 : v < L.P.nV
    · rw [L.slotQ_lo D hfs hff hD hu h0, L.wQ_lo D hfs hff hD hu h0]
      exact (L.M0 D hfs hff hD hu).ndim v h0
    · have hF : L.isF v = true := by unfold s4Q at h4; simp at h4; exact h4 (by omega)
      obtain ⟨M, hM, hd, _⟩ := L.F_model D hfs hv (by omega) hF
      rw [L.slotQ_hi D hfs hff hD hu (by omega)]
      unfold wQ; rw [if_neg h0]
      unfold nodeM; rw [if_pos (D.φ_lt (L.n_F v hv (by omega) hF).1), hM]
      rw [(L.n_sd v hv (by omega)).2]; exact hd
  nform v hv h4 := by
    by_cases h0 : v < L.P.nV
    · rw [L.slotQ_lo D hfs hff hD hu h0, L.wQ_lo D hfs hff hD hu h0]
      exact (L.M0 D hfs hff hD hu).nform v h0
    · have hF : L.isF v = true := by unfold s4Q at h4; simp at h4; exact h4 (by omega)
      obtain ⟨M, hM, _, _, hf, _⟩ := L.F_model D hfs hv (by omega) hF
      rw [L.slotQ_hi D hfs hff hD hu (by omega)]
      unfold wQ; rw [if_neg h0]
      unfold nodeM; rw [if_pos (D.φ_lt (L.n_F v hv (by omega) hF).1), hM]
      have hsd := L.n_sd v hv (by omega)
      rw [hF] at hsd
      have hP : (Pf Γ v : Mat GI) = nodeForm false := by simp [Pf, hsd.1, nodeForm]
      rw [hP, hsd.2]; exact hf
  npres v hv h4 hs A hA := by
    by_cases h0 : v < L.P.nV
    · rw [L.slotQ_lo D hfs hff hD hu h0, L.wQ_lo D hfs hff hD hu h0]
      rw [L.slotQ_lo D hfs hff hD hu h0] at hs hA
      exact (L.M0 D hfs hff hD hu).npres v h0 hs A hA
    · have hF : L.isF v = true := by unfold s4Q at h4; simp at h4; exact h4 (by omega)
      obtain ⟨M, hM, _, _, _, hp⟩ := L.F_model D hfs hv (by omega) hF
      rw [L.slotQ_hi D hfs hff hD hu (by omega)] at hA ⊢
      unfold wQ; rw [if_neg h0]
      unfold nodeM; rw [if_pos (D.φ_lt (L.n_F v hv (by omega) hF).1), hM]
      have hsd := L.n_sd v hv (by omega)
      rw [hF] at hsd
      have hP : (Pf Γ v : Mat GI) = nodeForm false := by simp [Pf, hsd.1, nodeForm]
      rw [hP, hsd.2]; exact hp A hA

end

/-! ### Special nodes and the `ExWitness` adapter -/

/-- Real pattern nodes other than the `SO(4)` nodes. -/
def real (v : Nat) : Bool := if v < L.P.nV then !L.P.virt v else L.isF v
/-- Their roles. -/
def ρ' (v : Nat) : Role := if v < L.P.nV then L.P.ρ v else .uspF 2

/-- Conditions on a special node (decidable). -/
def SnOK4 (std : Nat → Bool) (sn : SNode) : Prop :=
  sn.cs ≠ [] ∧ sn.cs.Nodup ∧ (∀ v ∈ sn.cs, v < L.nV) ∧
  (∀ v < L.nV, v ∈ sn.cs ↔ (L.real v = true ∧ std v = false ∧ L.τ' v = L.τ' (sn.c 0))) ∧
  (∀ f ∈ kindFacs (kindAt s (L.τ' (sn.c 0))), ng f ≤ sn.ng) ∧
  ∀ i < sn.cs.length, match roleM (L.ρ' (sn.c i)) with
    | some M => ∀ A < sn.ng, ∀ r < Γ.dim (sn.c i), ∀ t < Γ.dim (sn.c i), sn.gen i A r t = M.gen A r t
    | none => False

theorem real_hr {v : Nat} (h : L.real v = true) : v < L.P.nV → L.P.virt v = false := by
  intro hv; unfold real at h; rw [if_pos hv] at h; simpa using h

theorem real_F {v : Nat} (h : L.real v = true) (hv : L.P.nV ≤ v) : L.isF v = true := by
  unfold real at h; rw [if_neg (by omega)] at h; exact h

theorem real_role (hfs : ∀ f ∈ fs, f.Adm) {v : Nat} (hv : v < L.nV) (h : L.real v = true) :
    L.ρ' v ∈ roles (fs.getD (D.φ (L.τ' v)) .G2) (L.wQ D v) := by
  unfold ρ' τ' wQ
  by_cases h0 : v < L.P.nV
  · simp only [if_pos h0]; exact L.P.wt_role D hfs h0 (L.real_hr h h0)
  · simp only [if_neg h0]; exact (L.F_role D hv (by omega) (L.real_F h (by omega))).1

section
variable (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hD : D.ResEq) (hu : L.P.Uni D)

theorem slot_cases {v : Nat} (hv : v < L.nV) :
    (L.real v = true ∧ L.slotQ D hfs hff hD hu v = D.φ (L.τ' v) ∧ L.τ' v < s.nodes.length) ∨
    (v < L.P.nV ∧ L.slotQ D hfs hff hD hu v = fs.length) ∨
    (L.P.nV ≤ v ∧ L.isF v = false) := by
  by_cases h0 : v < L.P.nV
  · cases hr : L.P.virt v
    · have hre : L.real v = true := by unfold real; rw [if_pos h0, hr]; rfl
      exact Or.inl ⟨hre, L.slotQ_real D hfs hff hD hu (L.real_hr hre),
        L.τ'_lt hv (L.real_hr hre)⟩
    · refine Or.inr (Or.inl ⟨h0, ?_⟩)
      rw [L.slotQ_lo D hfs hff hD hu h0, M0_slot, hr]; rfl
  · by_cases hF : L.isF v = true
    · have hre : L.real v = true := by unfold real; rw [if_neg h0, hF]
      exact Or.inl ⟨hre, L.slotQ_real D hfs hff hD hu (L.real_hr hre),
        L.τ'_lt hv (L.real_hr hre)⟩
    · exact Or.inr (Or.inr ⟨by omega, by simpa using hF⟩)

theorem c0_mem' (sn : SNode) (h : sn.cs ≠ []) : sn.c 0 ∈ sn.cs := by
  show sn.cs.getD 0 0 ∈ sn.cs
  cases hc : sn.cs with
  | nil => exact absurd hc h
  | cons x l => simp

/-- **`ExWitness` adapter for patterns with `SO(4)` nodes.** -/
theorem exWitness (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hD : D.ResEq) (hu : L.P.Uni D) {std : Nat → Bool} {sns : List SNode} (W : ExWitness Γ std sns)
    (hsn : ∀ sn ∈ sns, L.SnOK4 std sn)
    (hcov : ∀ v < L.nV, L.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h4std : ∀ v < L.nV, L.P.nV ≤ v → L.isF v = false → std v = true) :
    HasHiggsWitness fs c := by
  let M := L.qmodel D hfs hff hD hu
  have hslot : ∀ v, M.slot v = L.slotQ D hfs hff hD hu v := fun _ => rfl
  have hnV : M.nV = L.nV := rfl
  have hw : ∀ v, M.w v = L.wQ D v := fun _ => rfl
  refine M.ofExWitness W (fun v hv h4 => ?_) ?_
  · obtain ⟨h0, hF⟩ := L.s4Q_true h4; exact h4std v hv h0 hF
  intro a ha
  by_cases hex : ∃ sn ∈ sns, D.φ (L.τ' (sn.c 0)) = a
  · obtain ⟨sn, hm, hsa⟩ := hex
    obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hsn sn hm
    have hc0 := c0_mem' sn hne
    have hc0r := (hiff _ (hlt _ hc0)).mp hc0
    have hc0n := L.τ'_lt (hlt _ hc0) (L.real_hr hc0r.1)
    have hng' : ng (fs.getD a .G2) ≤ sn.ng := by
      rw [← hsa]; exact hng _ (mem_kindFacs (D.kind _ hc0n _ (self_mem_nodeFacs _)))
    right
    refine ⟨sn, hm, hng', hnd, ?_, ?_⟩
    · intro v
      rw [hnV, hslot]
      constructor
      · intro hv
        obtain ⟨hr, hs, hτ⟩ := (hiff v (hlt v hv)).mp hv
        refine ⟨hlt v hv, ?_, hs⟩
        rw [L.slotQ_real D hfs hff hD hu (L.real_hr hr), hτ, hsa]
      · rintro ⟨hv, hsl, hs⟩
        rcases L.slot_cases D hfs hff hD hu hv with ⟨hr, he, hn⟩ | ⟨_, he⟩ | ⟨h0, hF⟩
        · refine (hiff v hv).mpr ⟨hr, hs, ?_⟩
          exact D.φ_inj hn hc0n (by rw [← he, hsl, hsa])
        · rw [he] at hsl; omega
        · rw [h4std v hv h0 hF] at hs; exact absurd hs (by decide)
    · intro i hi A hA
      have hci : sn.c i ∈ sn.cs := by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
      have hcl := hlt _ hci
      have hcr := ((hiff _ hcl).mp hci).1
      have hg := hgen i hi
      have hrole := L.real_role D hfs hcl hcr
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
        rw [hN]
        intro r hr t ht
        exact hg A (by omega) r hr t ht
  · left
    intro v hv hsl
    rw [hnV] at hv
    rw [hslot] at hsl
    cases hs : std v
    · rcases L.slot_cases D hfs hff hD hu hv with ⟨hr, he, _⟩ | ⟨_, he⟩ | ⟨h0, hF⟩
      · obtain ⟨sn, hm, hvm⟩ := hcov v hv hr hs
        obtain ⟨_, _, _, hiff, _, _⟩ := hsn sn hm
        have hτ := ((hiff v hv).mp hvm).2.2
        exact absurd ⟨sn, hm, by rw [← hτ, ← he, hsl]⟩ hex
      · rw [he] at hsl; omega
      · rw [h4std v hv h0 hF] at hs; exact absurd hs (by decide)
    · rfl

end

end LPat4

/-- `SnOK4` for a mixed `USp(4)` node: an `SO(5)` copy `a` and a `USp(4)` copy `b`. -/
theorem so4_sn5 {s : Skeleton} {Γ : OSQ} (L : LPat4 s Γ) {std : Nat → Bool} {a b : Nat}
    (ha : L.ρ' a = .soV 5) (hb : L.ρ' b = .uspF 2) (hda : Γ.dim a = 5) (hdb : Γ.dim b = 4)
    (h : ([a, b] : List Nat) ≠ [] ∧ [a, b].Nodup ∧ (∀ v ∈ [a, b], v < L.nV) ∧
      (∀ v < L.nV, v ∈ [a, b] ↔ (L.real v = true ∧ std v = false ∧ L.τ' v = L.τ' a)) ∧
      (∀ f ∈ kindFacs (kindAt s (L.τ' a)), ng f ≤ 25)) :
    L.SnOK4 std ⟨[a, b], 25, ex_spin5Gen⟩ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl
  · show match roleM (L.ρ' a) with | some M => _ | none => False
    rw [ha]; show ∀ A < 25, ∀ r < Γ.dim a, ∀ t < Γ.dim a, _ = _
    rw [hda]; exact tk_spin5_vec
  · show match roleM (L.ρ' b) with | some M => _ | none => False
    rw [hb]; show ∀ A < 25, ∀ r < Γ.dim b, ∀ t < Γ.dim b, _ = _
    rw [hdb]; exact tk_spin5_spin

/-- **Member witness with `SO(4)` nodes** (the analogue of `et_member`). -/
theorem so4_member {t : Skeleton} {Γ : OSQ} (L : LPat4 t Γ) {std : Nat → Bool}
    {sns : List SNode} (W : ExWitness Γ std sns) (hsn : ∀ sn ∈ sns, L.SnOK4 std sn)
    (hcov : ∀ v < L.nV, L.real v = true → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h4std : ∀ v < L.nV, L.P.nV ≤ v → L.isF v = false → std v = true)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hU : D4Uniform fs c) (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact L.exWitness D hfs hff hD (L.P.uni_of_D4Uniform D hfs hU) W hsn hcov h4std

end N2.HU
