import N2Classification.Semisimple.SUMulti
import N2Classification.Semisimple.Quiver

/-!
# Q7 for `SU` quivers: from a conformal content to (decorated) quiver data

Gauge algebra `⊕_{i<k} 𝔰𝔲(nsᵢ+1)` (`suG k ns`), all ranks and any number of factors.

**Hyper shapes** (`su_hyper_cases`). In a conformal content every valid hyper is charged under
one, two or three factors (`su_no_four_gons`); under two it is a 2-gon of [BT] Table 3
(`su_multi_charged_pair`), under three the `SU(2)³` trifundamental (`su_multi_charged_triple`),
under one it satisfies the single-factor bound `(1|2)·ind ≤ target`.

**Lifting.**
* `su_lift_baf`: a valid hyper which *is* a bifundamental, an adjoint or a fundamental
  (`BAF`) is `m.toHyper` for an `SUMatter` `m` (the half/full flag is forced by validity);
  hence `su_content_of_baf` and `su_quiver_classification_of_baf`: a conformal all-`SU`
  content made of bifundamentals, adjoints and fundamentals is finite ADE / affine ADE.
* Decorations: `SUDMatter` adds `Λ²`, `Λ²̄` (`asym`) and `S²`, `S²̄` (`sym`) to `SUMatter`.
  `sud_conformal_iff`: conformal iff the **shifted balance**
  `2 (A N)ᵢ + Fᵢ + 2(Nᵢ-2)·asᵢ + 2(Nᵢ+2)·syᵢ = 4Nᵢ` holds at every node (decoration counts
  `quivAs`, `quivSy`).
* `su_lift`: in a conformal content every hyper is an `SUDMatter` or is charged only under
  nodes of rank `≤ 12` (`N ≤ 13`); the latter are [BT]'s low-rank sporadic matter
  (`Λ³` of `SU(6), SU(7), SU(8)`, the `SU(2)³` trifundamental, `SU(4)`'s `Λ² ⊗ □`, `SU(3)`'s
  `adj ⊗ □` of `SU(3)×SU(2)`, …), enumerated by the fixed-rank tables.
  `su_lift_large`: if all nodes have `N ≥ 14`, the content is an `SUDMatter` list.
-/

namespace N2
namespace Semisimple

section
variable {k : Nat} {ns : Nat → Nat}

theorem suG_eq_gaugeOf (k : Nat) (ns : Nat → Nat) :
    suG k ns = gaugeOf ((List.range k).map fun i => .A (ns i)) := by
  simp [suG, gaugeOf, List.map_map]; intro _ _; rfl

theorem suFs_length (k : Nat) (ns : Nat → Nat) :
    ((List.range k).map fun i => Factor.A (ns i)).length = k := by simp

theorem suFs_getD {k : Nat} (ns : Nat → Nat) {b : Nat} (hb : b < k) :
    ((List.range k).map fun i => Factor.A (ns i)).getD b .G2 = .A (ns b) :=
  getD_map_range k _ _ hb

theorem wf_suG (ns : Nat → Nat) : ∀ b < (suG k ns).length, WF (fac (suG k ns) b) := by
  intro b hb; rw [suG_length] at hb; rw [fac_suG ns hb]; exact wf_A _

/-! ## Charged factors -/

theorem triv_of_not_mem {h : SHyper} {b : Nat} (hb : b < k) (hn : b ∉ charged (suG k ns) h) :
    wAt h b = List.replicate (ns b) 0 := by
  have : TrivAt (suG k ns) h b := Classical.byContradiction fun ht =>
    hn (mem_charged.mpr ⟨by rw [suG_length]; exact hb, ht⟩)
  exact su_triv (fac_suG ns hb) this

theorem charged_ne_nil {h : SHyper} (hv : Valid (suG k ns) h) : charged (suG k ns) h ≠ [] := by
  obtain ⟨a, ha, hnt⟩ := hv.2.2.1
  intro e
  have := mem_charged.mpr ⟨ha, hnt⟩
  rw [e] at this; simp at this

theorem charged_lt {h : SHyper} {b : Nat} (hb : b ∈ charged (suG k ns) h) : b < k := by
  have := (mem_charged.mp hb).1; rwa [suG_length] at this

theorem ws_eq (h : SHyper) (hl : h.ws.length = k) : h.ws = (List.range k).map (wAt h) := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp [wAt, List.getD_eq_getElem?_getD, h1]

theorem hyper_eq_of {h : SHyper} (hv : Valid (suG k ns) h) (F : Nat → List Nat)
    (hF : ∀ b < k, wAt h b = F b) : h = ⟨(List.range k).map F, h.half⟩ := by
  have hl : h.ws.length = k := by rw [hv.1, suG_length]
  cases h with
  | mk ws half =>
    simp only [SHyper.mk.injEq, and_true]
    rw [show ws = _ from ws_eq ⟨ws, half⟩ hl]
    exact List.map_congr_left fun b hb => hF b (List.mem_range.mp hb)

/-- `numPseudo` of a hyper charged at one node. -/
theorem numPseudo_single {h : SHyper} {p : Nat} (hp : p < k)
    (hz : ∀ b < k, b ≠ p → wAt h b = List.replicate (ns b) 0) :
    numPseudo (suG k ns) h = if (A (ns p)).pseudoreal (wAt h p) then 1 else 0 := by
  unfold numPseudo
  rw [suG_length, ssum_single hp, fac_suG ns hp]
  intro b hb hbp
  rw [fac_suG ns hb, hz b hb hbp, ← zeroW_A, pseudoreal_zeroW]; rfl

theorem half_false_single {h : SHyper} (hv : Valid (suG k ns) h) {p : Nat} (hp : p < k)
    (hz : ∀ b < k, b ≠ p → wAt h b = List.replicate (ns b) 0)
    (hpr : (A (ns p)).pseudoreal (wAt h p) = false) : h.half = false := by
  cases hh : h.half
  · rfl
  · have := (hv.2.2.2 hh).2
    rw [numPseudo_single hp hz, hpr] at this
    simp at this

/-! ## Bifundamentals, adjoints and fundamentals -/

/-- `h` is a bifundamental, an adjoint or a fundamental (of any half/full type). -/
def BAF (k : Nat) (ns : Nat → Nat) (h : SHyper) : Prop :=
  (∃ p, charged (suG k ns) h = [p] ∧
      (IsFund (ns p) (wAt h p) ∨ wAt h p = (A (ns p)).adjoint)) ∨
  (∃ p q, charged (suG k ns) h = [p, q] ∧ IsFund (ns p) (wAt h p) ∧ IsFund (ns q) (wAt h q))

theorem isFund_cases {n : Nat} {w : List Nat} (hw : IsFund n w) : ∃ s, w = fw n s := by
  rcases hw with e | e
  · exact ⟨false, e⟩
  · exact ⟨true, e⟩

theorem zero_of_charged_single {h : SHyper} {p : Nat} (hcp : charged (suG k ns) h = [p]) :
    ∀ b < k, b ≠ p → wAt h b = List.replicate (ns b) 0 := by
  intro b hb hbp
  exact triv_of_not_mem hb (by rw [hcp]; simp [hbp])

/-- **Lifting `BAF` hypers.** A valid bifundamental/adjoint/fundamental hyper of `⊕ 𝔰𝔲(nsᵢ+1)`
is `m.toHyper` for some `SUMatter` `m`. -/
theorem su_lift_baf (hns : ∀ b < k, 1 ≤ ns b) {h : SHyper} (hv : Valid (suG k ns) h)
    (hb : BAF k ns h) : ∃ m : SUMatter, m.WF k ∧ m.toHyper k ns = h := by
  rcases hb with ⟨p, hcp, hw⟩ | ⟨p, q, hcpq, hwp, hwq⟩
  · have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hz := zero_of_charged_single hcp
    rcases hw with hw | hw
    · obtain ⟨s, hs⟩ := isFund_cases hw
      refine ⟨.fund p s h.half, hp, ?_⟩
      rw [hyper_eq_of hv (fun b => if b = p then fw (ns b) s else List.replicate (ns b) 0)
        (fun b hb => by
          by_cases hbp : b = p
          · subst hbp; simp [hs]
          · simp [hbp, hz b hb hbp])]
      rfl
    · have hhalf := half_false_single hv hp hz (by rw [hw]; exact pseudoreal_adjoint_A _ (hns p hp))
      refine ⟨.adj p, hp, ?_⟩
      rw [hyper_eq_of hv (fun b => if b = p then (A (ns b)).adjoint else List.replicate (ns b) 0)
        (fun b hb => by
          by_cases hbp : b = p
          · subst hbp; simp [hw]
          · simp [hbp, hz b hb hbp]), hhalf]
      rfl
  · have hnd := nodup_charged (gs := suG k ns) h
    rw [hcpq] at hnd
    have hpq : p ≠ q := by simpa using hnd
    have hp : p < k := charged_lt (by rw [hcpq]; simp)
    have hq : q < k := charged_lt (by rw [hcpq]; simp)
    have hz : ∀ b < k, b ≠ p → b ≠ q → wAt h b = List.replicate (ns b) 0 :=
      fun b hb h1 h2 => triv_of_not_mem hb (by rw [hcpq]; simp [h1, h2])
    obtain ⟨s, hs⟩ := isFund_cases hwp
    obtain ⟨t, ht⟩ := isFund_cases hwq
    -- a bifundamental is never a half-hyper
    have hhalf : h.half = false := by
      by_cases h2p : 2 ≤ ns p
      · exact half_false_of_fund hv (by rw [suG_length]; exact hp) (fac_suG ns hp) h2p hwp
      by_cases h2q : 2 ≤ ns q
      · exact half_false_of_fund hv (by rw [suG_length]; exact hq) (fac_suG ns hq) h2q hwq
      cases hh : h.half
      · rfl
      · have := (hv.2.2.2 hh).2
        have e1 : ns p = 1 := by have := hns p hp; omega
        have e2 : ns q = 1 := by have := hns q hq; omega
        unfold numPseudo at this
        rw [suG_length, ssum_two hp hq hpq (fun b hb h1 h2 => by
          rw [fac_suG ns hb, hz b hb h1 h2, ← zeroW_A, pseudoreal_zeroW]; rfl),
          fac_suG ns hp, fac_suG ns hq, hs, ht, e1, e2, pseudoreal_fw_A1, pseudoreal_fw_A1] at this
        simp at this
    refine ⟨.edge p q s t, ⟨hpq, hp, hq⟩, ?_⟩
    rw [hyper_eq_of hv (fun b => if b = p then fw (ns b) s else if b = q then fw (ns b) t else
        List.replicate (ns b) 0) (fun b hb => by
          by_cases hbp : b = p
          · subst hbp; simp [hs]
          · by_cases hbq : b = q
            · subst hbq; simp [hbp, ht]
            · simp [hbp, hbq, hz b hb hbp hbq]), hhalf]
    rfl

/-- A content of valid `BAF` hypers is an `SUMatter` list. -/
theorem su_content_of_baf (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hb : ∀ h ∈ c, BAF k ns h) :
    ∃ ms : List SUMatter, (∀ m ∈ ms, m.WF k) ∧ ms.map (SUMatter.toHyper k ns) = c := by
  induction c with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons h c ih =>
    obtain ⟨ms, hms, he⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    obtain ⟨m, hm, hmh⟩ := su_lift_baf hns (hv h List.mem_cons_self) (hb h List.mem_cons_self)
    refine ⟨m :: ms, ?_, by simp [hmh, he]⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hm
    · exact hms x hx

/-- **Conformal `SU` contents of bifundamentals, adjoints and fundamentals** (all ranks, any
number of nodes): a connected such content is a finite ADE quiver (fundamentals filling the
deficits), or an affine ADE quiver with `N = tδ` and no fundamentals. -/
theorem su_quiver_classification_of_baf (hns : ∀ b < k, 1 ≤ ns b) (hk : 0 < k)
    (c : List SHyper) (hv : ∀ h ∈ c, Valid (suG k ns) h) (hb : ∀ h ∈ c, BAF k ns h)
    (hconf : Conformal (suG k ns) c) :
    ∃ ms : List SUMatter, (∀ m ∈ ms, m.WF k) ∧ ms.map (SUMatter.toHyper k ns) = c ∧
      (Quiver.Connected k (quivA ms) →
        (∃ P vs, Quiver.IsFiniteADE P ∧ Quiver.IsoTo k (quivA ms) P vs) ∨
        (∃ P vs, Quiver.IsAffineADE P ∧ Quiver.IsoTo k (quivA ms) P vs ∧
          (∃ t, 0 < t ∧ ∀ a < P.m, quivN ns (vs.getD a 0) = t * P.δ a) ∧
          ∀ i < k, quivF ms i = 0)) := by
  obtain ⟨ms, hwf, he⟩ := su_content_of_baf hns c hv hb
  refine ⟨ms, hwf, he, fun hconn => ?_⟩
  rw [← he] at hconf
  exact su_quiver_classification hns ms hwf hk hconn hconf

end

/-! ## Decorations: `Λ²` and `S²` -/

/-- `Λ²` (`s = false`) or `Λ²̄` (`s = true`) of `SU(n+1)`. -/
def asymW (n : Nat) (s : Bool) : List Nat := if s then w1 n (n - 2) 1 else w1 n 1 1

/-- `S²` (`s = false`) or `S²̄` (`s = true`) of `SU(n+1)`. -/
def symW (n : Nat) (s : Bool) : List Nat := if s then w1 n (n - 1) 2 else w1 n 0 2

theorem ind_asymW (n : Nat) (hn : 2 ≤ n) (s : Bool) :
    (A n).ind (asymW n s) = (n - 1) * uA n := by
  have hc := choose_two (n + 1)
  simp only [Nat.add_sub_cancel] at hc
  have hu := uA_eq n (by omega)
  cases s
  · simp only [asymW, Bool.false_eq_true, if_false]
    rw [ind_w1_one n 1 (by omega), hu]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega]
    have : 2 * (dd (m + 2) * choose (m + 2 + 1) (1 + 1) * ((1 + 1) * (m + 1) * (m + 2 + 2))) =
        2 * ((m + 1) * (dd (m + 2) * (m + 2 + 1) * (1 * (m + 2) * (m + 2 + 2)))) := by
      rw [show 1 + 1 = 2 from rfl]; grind
    omega
  · simp only [asymW, if_true]
    rw [ind_A n _ (w1_length _ _ _), casD_w1_one n (n - 2) (by omega), hu]
    have hd : dn (w1 n (n - 2) 1) = dd n * choose (n + 1) 2 := by
      have := dn_w1_rev n 1 1 (by omega)
      rw [show n - 1 - 1 = n - 2 by omega] at this
      rw [this, dn_w1_one n 1 (by omega)]
    rw [hd]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      show m + 2 - m = 2 by omega]
    have : 2 * (dd (m + 2) * choose (m + 2 + 1) 2 * ((m + 1) * 2 * (m + 2 + 2))) =
        2 * ((m + 1) * (dd (m + 2) * (m + 2 + 1) * (1 * (m + 2) * (m + 2 + 2)))) := by
      grind
    omega

theorem casD_w1_two (n p : Nat) (hp : p < n) :
    (A n).casD (w1 n p 2) = 2 * ((p + 1) * (n - p) * (n + 3)) := by
  have h := casD_w1 n p 2 hp
  rw [G_of_le (Nat.le_refl p)] at h
  generalize n - p = d at *
  grind

theorem ind_symW (n : Nat) (hn : 1 ≤ n) (s : Bool) :
    (A n).ind (symW n s) = (n + 3) * uA n := by
  have hu := uA_eq n hn
  have hD : dn (w1 n 0 2) * 2 = dd n * ((n + 1) * (n + 2)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := dn_D1 2 m
    rw [← w1_zero] at this
    simp only [rf, fact] at this
    rw [show m + 1 + 1 = m + 2 by omega]
    grind
  cases s
  · simp only [symW, Bool.false_eq_true, if_false]
    rw [ind_A n _ (w1_length _ _ _), casD_w1_two n 0 (by omega), hu]
    have : dn (w1 n 0 2) * (2 * ((0 + 1) * (n - 0) * (n + 3))) =
        (dn (w1 n 0 2) * 2) * (n * (n + 3)) := by simp only [Nat.sub_zero]; grind
    rw [this, hD]; grind
  · simp only [symW, if_true]
    rw [ind_A n _ (w1_length _ _ _), casD_w1_two n (n - 1) (by omega), hu]
    have hr : dn (w1 n (n - 1) 2) = dn (w1 n 0 2) := by
      have := dn_w1_rev n 0 2 (by omega); rwa [Nat.sub_zero] at this
    rw [hr, show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]
    have : dn (w1 n 0 2) * (2 * (n * 1 * (n + 3))) = (dn (w1 n 0 2) * 2) * (n * (n + 3)) := by
      grind
    rw [this, hD]; grind

/-- Decorated `SU` matter. -/
inductive SUDMatter
  | base (m : SUMatter)
  | asym (p : Nat) (s : Bool)
  | sym (p : Nat) (s : Bool)
deriving Repr, DecidableEq

namespace SUDMatter

/-- Nodes in range; `Λ²` only for `N ≥ 4` (for `SU(3)`, `Λ² = □̄`; for `SU(2)` it is trivial). -/
def WF (k : Nat) (ns : Nat → Nat) : SUDMatter → Prop
  | base m => m.WF k
  | asym p _ => p < k ∧ 3 ≤ ns p
  | sym p _ => p < k

def toHyper (k : Nat) (ns : Nat → Nat) : SUDMatter → SHyper
  | base m => m.toHyper k ns
  | asym p s => ⟨(List.range k).map fun b =>
      if b = p then asymW (ns b) s else List.replicate (ns b) 0, false⟩
  | sym p s => ⟨(List.range k).map fun b =>
      if b = p then symW (ns b) s else List.replicate (ns b) 0, false⟩

/-- Adjacency contribution (bifundamentals; adjoints count twice). -/
def e : SUDMatter → Nat → Nat → Nat
  | base m => m.e
  | _ => fun _ _ => 0

/-- Fundamental half-hypers. -/
def f : SUDMatter → Nat → Nat
  | base m => m.f
  | _ => fun _ => 0

/-- Number of `Λ²`/`Λ²̄` (full hypers) at `i`. -/
def as : SUDMatter → Nat → Nat
  | asym p _, i => if i = p then 1 else 0
  | _, _ => 0

/-- Number of `S²`/`S²̄` (full hypers) at `i`. -/
def sy : SUDMatter → Nat → Nat
  | sym p _, i => if i = p then 1 else 0
  | _, _ => 0

end SUDMatter

/-- The decorated quiver: adjacency, fundamentals (in half-hypers), `Λ²` and `S²` counts. -/
def quivAD (ms : List SUDMatter) (i j : Nat) : Nat := lsum (ms.map fun m => m.e i j)
def quivFD (ms : List SUDMatter) (i : Nat) : Nat := lsum (ms.map fun m => m.f i)
def quivAs (ms : List SUDMatter) (i : Nat) : Nat := lsum (ms.map fun m => m.as i)
def quivSy (ms : List SUDMatter) (i : Nat) : Nat := lsum (ms.map fun m => m.sy i)

section
variable {k : Nat} {ns : Nat → Nat}

theorem contrib_local (hns : ∀ b < k, 1 ≤ ns b) {i p : Nat} (hi : i < k) (w : Nat → List Nat)
    (hw : (A (ns p)).ind (w p) = 0 → False) :
    contribAt (suG k ns) i ⟨(List.range k).map fun b =>
        if b = p then w b else List.replicate (ns b) 0, false⟩ =
      if i = p then 2 * (A (ns i)).ind (w i) else 0 := by
  have _ := hns; have _ := hw
  have hwb : ∀ b < k, wAt ⟨(List.range k).map fun b =>
      if b = p then w b else List.replicate (ns b) 0, false⟩ b =
      if b = p then w b else List.replicate (ns b) 0 := fun b hb => getD_map_range k _ _ hb
  by_cases hip : i = p
  · subst hip
    have hd := dimExcept_one (ns := ns) (k := k) ⟨(List.range k).map fun b =>
      if b = i then w b else List.replicate (ns b) 0, false⟩
      (fun b hb h1 => by rw [hwb b hb, if_neg h1])
    unfold contribAt
    rw [hd, hwb i hi, if_pos rfl, fac_suG ns hi]
    simp [mulH]
  · rw [contrib_zero_of _ hi (by rw [hwb i hi, if_neg hip]), if_neg hip]

/-- Per-hyper load in units of `ind □ᵢ`. -/
theorem contrib_toHyperD (hns : ∀ b < k, 1 ≤ ns b) (m : SUDMatter) (hm : m.WF k ns) {i : Nat}
    (hi : i < k) :
    contribAt (suG k ns) i (m.toHyper k ns) =
      uA (ns i) * (2 * Quiver.fsum k (fun j => m.e i j * quivN ns j) + m.f i +
        2 * (ns i - 1) * m.as i + 2 * (ns i + 3) * m.sy i) := by
  cases m with
  | base m =>
    simp only [SUDMatter.toHyper, SUDMatter.e, SUDMatter.f, SUDMatter.as, SUDMatter.sy,
      Nat.mul_zero, Nat.add_zero]
    exact contrib_toHyper hns m hm hi
  | asym p s =>
    obtain ⟨hp, h3⟩ := hm
    simp only [SUDMatter.toHyper, SUDMatter.e, SUDMatter.f, SUDMatter.as, SUDMatter.sy]
    rw [contrib_local hns hi (fun b => asymW (ns b) s) (by
      rw [ind_asymW _ (by omega)]; have := uA_pos (ns p) (by omega)
      intro h; have := Nat.mul_eq_zero.mp h; omega)]
    rw [fsum_zero_of (fun j _ => by simp)]
    by_cases hip : i = p
    · subst hip; rw [if_pos rfl, if_pos rfl, ind_asymW _ (by omega)]; grind
    · simp [hip]
  | sym p s =>
    have hp : p < k := hm
    simp only [SUDMatter.toHyper, SUDMatter.e, SUDMatter.f, SUDMatter.as, SUDMatter.sy]
    rw [contrib_local hns hi (fun b => symW (ns b) s) (by
      rw [ind_symW _ (hns p hp)]; have := uA_pos (ns p) (hns p hp)
      intro h; have := Nat.mul_eq_zero.mp h; omega)]
    rw [fsum_zero_of (fun j _ => by simp)]
    by_cases hip : i = p
    · subst hip; rw [if_pos rfl, if_pos rfl, ind_symW _ (hns i hi)]; grind
    · simp [hip]

/-- The β-function of a decorated content at node `i`, in units of `ind □ᵢ`. -/
theorem sud_load (hns : ∀ b < k, 1 ≤ ns b) (ms : List SUDMatter) (hwf : ∀ m ∈ ms, m.WF k ns)
    {i : Nat} (hi : i < k) :
    lsum ((ms.map (SUDMatter.toHyper k ns)).map (contribAt (suG k ns) i)) =
      uA (ns i) * (2 * Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) + quivFD ms i +
        2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i) := by
  rw [List.map_map]
  have : ∀ m ∈ ms, (contribAt (suG k ns) i ∘ SUDMatter.toHyper k ns) m =
      uA (ns i) * (2 * Quiver.fsum k (fun j => m.e i j * quivN ns j) + m.f i +
        2 * (ns i - 1) * m.as i + 2 * (ns i + 3) * m.sy i) :=
    fun m hm => contrib_toHyperD hns m (hwf m hm) hi
  rw [Quiver.lsum_map_congr ms this, lsum_map_mul, Quiver.lsum_map_add, Quiver.lsum_map_add,
    Quiver.lsum_map_add, lsum_map_mul, lsum_map_mul, lsum_map_mul]
  congr 2
  unfold quivAD
  rw [← Quiver.fsum_lsum]
  congr 3
  apply Quiver.fsum_congr; intro j _
  rw [Quiver.lsum_map_mul_right]

/-- **Shifted balance.** A content of decorated `SU` matter is conformal iff at every node
`2 (A N)ᵢ + Fᵢ + 2(Nᵢ-2)·asᵢ + 2(Nᵢ+2)·syᵢ = 4Nᵢ` (`Nᵢ = nsᵢ+1`, `Fᵢ` in half-hypers,
`asᵢ`, `syᵢ` = numbers of `Λ²`, `S²` full hypers). -/
theorem sud_conformal_iff (hns : ∀ b < k, 1 ≤ ns b) (ms : List SUDMatter)
    (hwf : ∀ m ∈ ms, m.WF k ns) :
    Conformal (suG k ns) (ms.map (SUDMatter.toHyper k ns)) ↔
      ∀ i < k, 2 * Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) + quivFD ms i +
        2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i = 4 * quivN ns i := by
  have key := fun i (hi : i < k) => sud_load hns ms hwf hi
  unfold Conformal targetAt
  rw [suG_length]
  constructor
  · intro H i hi
    have h1 := H i hi
    rw [key i hi, fac_suG ns hi, target_A_uA _ (hns i hi)] at h1
    apply Nat.eq_of_mul_eq_mul_left (uA_pos _ (hns i hi))
    rw [h1, quivN]; grind
  · intro H i hi
    rw [key i hi, fac_suG ns hi, target_A_uA _ (hns i hi), H i hi, quivN]; grind

end

/-! ## Every hyper of a conformal all-`SU` content -/

section
variable {k : Nat} {ns : Nat → Nat}

theorem charged_shape {h : SHyper} (hv : Valid (suG k ns) h)
    (hle : (charged (suG k ns) h).length ≤ 3) :
    (∃ p, charged (suG k ns) h = [p]) ∨ (∃ p q, charged (suG k ns) h = [p, q]) ∨
      (∃ p q r, charged (suG k ns) h = [p, q, r]) := by
  have hne := charged_ne_nil hv
  generalize charged (suG k ns) h = L at hle hne
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _⟩⟩⟩⟩
  · exact absurd rfl hne
  · exact .inl ⟨a, rfl⟩
  · exact .inr (.inl ⟨a, b, rfl⟩)
  · exact .inr (.inr ⟨a, b, d, rfl⟩)
  · simp at hle

/-- **Shapes of hypers** (all ranks). In a conformal all-`SU` content a valid hyper is charged
under one factor, with `(1|2)·ind ≤ target`; or under two, as a 2-gon of [BT] Table 3; or under
three, as the `SU(2)³` trifundamental of [BT] Table 4. -/
theorem su_hyper_cases (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) {h : SHyper} (hh : h ∈ c) :
    (∃ p, charged (suG k ns) h = [p] ∧
        mulH h * (A (ns p)).ind (wAt h p) ≤ (A (ns p)).target) ∨
    (∃ p q, charged (suG k ns) h = [p, q] ∧
        btPairOK (.A (ns p)) (wAt h p) (.A (ns q)) (wAt h q) h.half = true) ∨
    (∃ p q r, charged (suG k ns) h = [p, q, r] ∧
        btTripleOK (.A (ns p)) (wAt h p) (.A (ns q)) (wAt h q) (.A (ns r)) (wAt h r)
          h.half = true) := by
  have hvh := hv h hh
  have hwf := wf_suG (k := k) ns
  have hsu : ∀ a < (suG k ns).length, ¬ TrivAt (suG k ns) h a →
      ∃ n, 1 ≤ n ∧ fac (suG k ns) a = A n := by
    intro a ha _; rw [suG_length] at ha; exact ⟨ns a, hns a ha, fac_suG ns ha⟩
  have h4 := su_no_four_gons hwf hc hh hvh hsu
  have hnd := nodup_charged (gs := suG k ns) h
  -- the same content, with named factors
  have eG := suG_eq_gaugeOf k ns
  have hlF := suFs_length k ns
  rcases charged_shape hvh h4 with ⟨p, hcp⟩ | ⟨p, q, hcp⟩ | ⟨p, q, r, hcp⟩
  · left
    refine ⟨p, hcp, ?_⟩
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have := contribAt_le_target hc hh (by rw [suG_length]; exact hp)
    unfold contribAt at this
    rw [dimExcept_one h (zero_of_charged_single hcp), fac_suG ns hp, Nat.mul_one] at this
    unfold targetAt at this; rw [fac_suG ns hp] at this
    exact this
  · right; left
    refine ⟨p, q, hcp, ?_⟩
    rw [hcp] at hnd
    have hpq : p ≠ q := by simpa using hnd
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    have hm : ∀ x, x ∈ charged (suG k ns) h → ¬ TrivAt (suG k ns) h x :=
      fun x hx => (mem_charged.mp hx).2
    have hnp := hm p (by rw [hcp]; simp)
    have hnq := hm q (by rw [hcp]; simp)
    have hrest : ∀ d < k, d ≠ p → d ≠ q → TrivAt (suG k ns) h d := by
      intro d hd h1 h2
      exact Classical.byContradiction fun ht => by
        have := mem_charged.mpr ⟨(by rw [suG_length]; exact hd : d < (suG k ns).length), ht⟩
        rw [hcp] at this; simp [h1, h2] at this
    rw [eG] at hc hwf hvh hnp hnq hrest
    have := su_multi_charged_pair _ c hwf hc hh hvh (by rw [hlF]; exact hp) (by rw [hlF]; exact hq)
      hpq (suFs_getD ns hp) (suFs_getD ns hq) (hns p hp) (hns q hq) hnp hnq
      (fun d hd => hrest d (by rw [hlF] at hd; exact hd))
    rwa [suFs_getD ns hp, suFs_getD ns hq] at this
  · right; right
    refine ⟨p, q, r, hcp, ?_⟩
    rw [hcp] at hnd
    have hpq : p ≠ q := fun e => by subst e; simp at hnd
    have hpr : p ≠ r := fun e => by subst e; simp at hnd
    have hqr : q ≠ r := fun e => by subst e; simp at hnd
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    have hr : r < k := charged_lt (by rw [hcp]; simp)
    have hm : ∀ x, x ∈ charged (suG k ns) h → ¬ TrivAt (suG k ns) h x :=
      fun x hx => (mem_charged.mp hx).2
    have hnp := hm p (by rw [hcp]; simp)
    have hnq := hm q (by rw [hcp]; simp)
    have hnr := hm r (by rw [hcp]; simp)
    rw [eG] at hc hwf hvh hnp hnq hnr
    have := su_multi_charged_triple _ c hwf hc hh hvh (by rw [hlF]; exact hp)
      (by rw [hlF]; exact hq) (by rw [hlF]; exact hr) hpq hpr hqr (suFs_getD ns hp)
      (suFs_getD ns hq) (suFs_getD ns hr) (hns p hp) (hns q hq) (hns r hr) hnp hnq hnr
    rwa [suFs_getD ns hp, suFs_getD ns hq, suFs_getD ns hr] at this

theorem single_eq {h : SHyper} (hv : Valid (suG k ns) h) {p : Nat}
    (hz : ∀ b < k, b ≠ p → wAt h b = List.replicate (ns b) 0) (G : Nat → List Nat)
    (hG : wAt h p = G (ns p)) :
    h = ⟨(List.range k).map fun b => if b = p then G (ns b) else List.replicate (ns b) 0,
      h.half⟩ :=
  hyper_eq_of hv _ fun b hb => by
    by_cases hbp : b = p
    · subst hbp; simp [hG]
    · simp [hbp, hz b hb hbp]

/-- **Lifting, all ranks.** In a conformal all-`SU` content, every hyper is decorated `SU`
matter (bifundamental, adjoint, fundamental, `Λ²`, `S²`, or conjugates), or it is charged only
under nodes of rank `≤ 12` (`N ≤ 13`): [BT]'s low-rank sporadic matter. -/
theorem su_lift (hns : ∀ b < k, 1 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) {h : SHyper} (hh : h ∈ c) :
    (∃ m : SUDMatter, m.WF k ns ∧ m.toHyper k ns = h) ∨
      ∀ p ∈ charged (suG k ns) h, ns p ≤ 12 := by
  have hvh := hv h hh
  have hwf := wf_suG (k := k) ns
  rcases su_hyper_cases hns c hv hc hh with ⟨p, hcp, hb⟩ | ⟨p, q, hcp, _⟩ | ⟨p, q, r, hcp, _⟩
  · have hp : p < k := charged_lt (by rw [hcp]; simp)
    by_cases hsmall : ns p ≤ 12
    · right; intro x hx; rw [hcp] at hx; simp at hx; subst hx; exact hsmall
    left
    have hz := zero_of_charged_single hcp
    obtain ⟨j, hj⟩ : ∃ j, ns p = j + 4 := ⟨ns p - 4, by omega⟩
    have hj9 : 9 ≤ j := by omega
    have hlen := su_len hvh (by rw [suG_length]; exact hp) (fac_suG ns hp)
    have hntp := (mem_charged.mp (show p ∈ charged (suG k ns) h by rw [hcp]; simp)).2
    have hne := su_ne (fac_suG ns hp) hntp
    rw [hj] at hb hlen hne
    have hle : (A (j + 4)).ind (wAt h p) ≤ (A (j + 4)).target :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (one_le_mulH h)) hb
    have hmem : wAt h p ∈ suIrrepsW j := Classical.byContradiction fun hn =>
      absurd hle (Nat.not_le.mpr (forb_SU j hj9 _ hlen (by rw [zeroW_A]; exact hne) hn))
    have hpr : ∀ w, wAt h p = w → (A (j + 4)).pseudoreal w = false → h.half = false :=
      fun w hw hpw => half_false_single hvh hp hz (by rw [hj, hw]; exact hpw)
    simp only [suIrrepsW, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e | e | e | e | e | e
    · refine ⟨.base (.fund p false h.half), hp, ?_⟩
      rw [single_eq hvh hz (fun n => fw n false) (by rw [hj, e]; exact (fw_false_eq _).symm)]; rfl
    · refine ⟨.base (.fund p true h.half), hp, ?_⟩
      rw [single_eq hvh hz (fun n => fw n true) (by rw [hj, e]; show _ = fw (j + 4) true; rw [fw_true_eq]; rfl)]; rfl
    · refine ⟨.asym p false, ⟨hp, by omega⟩, ?_⟩
      rw [single_eq hvh hz (fun n => asymW n false) (by rw [hj, e]; rfl),
        hpr _ e (pseudoreal_second j)]; rfl
    · refine ⟨.asym p true, ⟨hp, by omega⟩, ?_⟩
      rw [single_eq hvh hz (fun n => asymW n true) (by rw [hj, e]; rfl),
        hpr _ e (pseudoreal_penult j)]; rfl
    · refine ⟨.sym p false, hp, ?_⟩
      rw [single_eq hvh hz (fun n => symW n false) (by rw [hj, e]; rfl),
        hpr _ e (pseudoreal_first j 2 (by omega))]; rfl
    · refine ⟨.sym p true, hp, ?_⟩
      rw [single_eq hvh hz (fun n => symW n true) (by rw [hj, e]; rfl),
        hpr _ e (pseudoreal_last j 2 (by omega))]; rfl
    · refine ⟨.base (.adj p), hp, ?_⟩
      rw [single_eq hvh hz (fun n => (A n).adjoint)
          (by rw [hj, e]; show _ = (A (j + 4)).adjoint; rw [adjoint_A _ (by omega)]),
        hpr _ e (pseudoreal_adj j)]; rfl
  · have hnd := nodup_charged (gs := suG k ns) h
    rw [hcp] at hnd
    have hpq : p ≠ q := by simpa using hnd
    have hp : p < k := charged_lt (by rw [hcp]; simp)
    have hq : q < k := charged_lt (by rw [hcp]; simp)
    by_cases hsmall : ns p ≤ 12 ∧ ns q ≤ 12
    · right; intro x hx; rw [hcp] at hx; simp at hx
      rcases hx with rfl | rfl
      · exact hsmall.1
      · exact hsmall.2
    left
    have hnp := (mem_charged.mp (show p ∈ charged (suG k ns) h by rw [hcp]; simp)).2
    have hnq := (mem_charged.mp (show q ∈ charged (suG k ns) h by rw [hcp]; simp)).2
    have hl : ∀ x < k, x < (suG k ns).length := fun x hx => by rw [suG_length]; exact hx
    have hfund : IsFund (ns p) (wAt h p) ∧ IsFund (ns q) (wAt h q) := by
      by_cases h13 : 13 ≤ ns p
      · obtain ⟨f1, f2, _⟩ := su_pair_large hwf hc hh hvh (hl p hp) (hl q hq) hpq
          (fac_suG ns hp) (fac_suG ns hq) h13 (hns q hq) hnp hnq
        exact ⟨f1, f2⟩
      · obtain ⟨f1, f2, _⟩ := su_pair_large hwf hc hh hvh (hl q hq) (hl p hp) (Ne.symm hpq)
          (fac_suG ns hq) (fac_suG ns hp) (by omega) (hns p hp) hnq hnp
        exact ⟨f2, f1⟩
    obtain ⟨m, hm, hmh⟩ := su_lift_baf hns hvh (.inr ⟨p, q, hcp, hfund.1, hfund.2⟩)
    exact ⟨.base m, hm, hmh⟩
  · right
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
    obtain ⟨s1, s2, s3⟩ := su_triple_small hwf hc hh hvh (hl p hp) (hl q hq) (hl r hr) hpq hpr
      hqr (fac_suG ns hp) (fac_suG ns hq) (fac_suG ns hr) (hns p hp) (hns q hq) (hns r hr)
      (hnt p (by rw [hcp]; simp)) (hnt q (by rw [hcp]; simp)) (hnt r (by rw [hcp]; simp))
    intro x hx; rw [hcp] at hx; simp at hx
    rcases hx with rfl | rfl | rfl <;> omega

/-- **Large ranks.** If every node has `N ≥ 14`, a conformal all-`SU` content is a list of
decorated `SU` matter; by `sud_conformal_iff` it satisfies the shifted balance. -/
theorem su_content_large (hns : ∀ b < k, 13 ≤ ns b) (c : List SHyper)
    (hv : ∀ h ∈ c, Valid (suG k ns) h) (hc : Conformal (suG k ns) c) :
    ∃ ms : List SUDMatter, (∀ m ∈ ms, m.WF k ns) ∧ ms.map (SUDMatter.toHyper k ns) = c ∧
      ∀ i < k, 2 * Quiver.fsum k (fun j => quivAD ms i j * quivN ns j) + quivFD ms i +
        2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i = 4 * quivN ns i := by
  have hns1 : ∀ b < k, 1 ≤ ns b := fun b hb => by have := hns b hb; omega
  have hlift : ∀ h ∈ c, ∃ m : SUDMatter, m.WF k ns ∧ m.toHyper k ns = h := by
    intro h hh
    rcases su_lift hns1 c hv hc hh with H | H
    · exact H
    · exfalso
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (charged_ne_nil (hv h hh))
      have := H a ha; have := hns a (charged_lt ha); omega
  have : ∃ ms : List SUDMatter, (∀ m ∈ ms, m.WF k ns) ∧ ms.map (SUDMatter.toHyper k ns) = c := by
    clear hc hv
    induction c with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons h c ih =>
      obtain ⟨ms, hms, he⟩ := ih (fun x hx => hlift x (List.mem_cons_of_mem _ hx))
      obtain ⟨m, hm, hmh⟩ := hlift h List.mem_cons_self
      refine ⟨m :: ms, ?_, by simp [hmh, he]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact hms x hx
  obtain ⟨ms, hwf, he⟩ := this
  refine ⟨ms, hwf, he, ?_⟩
  rw [← he] at hc
  exact (sud_conformal_iff hns1 ms hwf).mp hc

end

/-! ## Decorated `SU` quivers are (finite or affine) Dynkin -/

section
variable {k : Nat} {ns : Nat → Nat}

/-- The undecorated part of a decorated content. -/
def baseOf : List SUDMatter → List SUMatter
  | [] => []
  | .base m :: ms => m :: baseOf ms
  | _ :: ms => baseOf ms

theorem quivAD_eq (ms : List SUDMatter) (i j : Nat) : quivAD ms i j = quivA (baseOf ms) i j := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [quivAD, quivA, baseOf, List.map_cons, lsum, SUDMatter.e] at ih ⊢ <;>
      omega

theorem quivFD_eq (ms : List SUDMatter) (i : Nat) : quivFD ms i = quivF (baseOf ms) i := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [quivFD, quivF, baseOf, List.map_cons, lsum, SUDMatter.f] at ih ⊢ <;>
      omega

theorem baseOf_wf (ms : List SUDMatter) (hwf : ∀ m ∈ ms, m.WF k ns) :
    ∀ m ∈ baseOf ms, m.WF k := by
  induction ms with
  | nil => simp [baseOf]
  | cons m ms ih =>
    have ih' := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))
    cases m with
    | base b =>
      intro x hx
      simp only [baseOf, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hwf _ List.mem_cons_self
      · exact ih' x hx
    | asym => exact ih'
    | sym => exact ih'

/-- `Λ²` sits only on nodes with `N ≥ 4`. -/
theorem quivAs_pos (ms : List SUDMatter) (hwf : ∀ m ∈ ms, m.WF k ns) {i : Nat}
    (h : 0 < quivAs ms i) : 3 ≤ ns i := by
  induction ms with
  | nil => simp [quivAs, lsum] at h
  | cons m ms ih =>
    have ih' := fun h' => ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) h'
    simp only [quivAs, List.map_cons, lsum] at h
    cases m with
    | asym p s =>
      by_cases hip : i = p
      · subst hip; exact (hwf _ List.mem_cons_self).2
      · simp only [SUDMatter.as, hip, if_false, Nat.zero_add] at h; exact ih' h
    | base => simp only [SUDMatter.as, Nat.zero_add] at h; exact ih' h
    | sym => simp only [SUDMatter.as, Nat.zero_add] at h; exact ih' h

/-- **Classification of decorated `SU` quivers** (bifundamentals, adjoints, fundamentals,
`Λ²`, `S²`; all ranks, any number of nodes). A connected conformal such content has a finite
ADE quiver, whose deficits `(2 - A)N` are filled by `F/2 + (N-2)·as + (N+2)·sy`, or an affine
ADE quiver with `N = tδ` and no fundamentals, `Λ²` or `S²` at all. (All decorations of an `SU`
node have non-negative shift, so the main subgraph is balanced and `classification_balanced`
applies; negative shifts only come from `SO`–`USp` nodes and trifundamentals.) -/
theorem sud_quiver_classification (hns : ∀ b < k, 1 ≤ ns b) (ms : List SUDMatter)
    (hwf : ∀ m ∈ ms, m.WF k ns) (hk : 0 < k) (hconn : Quiver.Connected k (quivAD ms))
    (hconf : Conformal (suG k ns) (ms.map (SUDMatter.toHyper k ns))) :
    (∃ P vs, Quiver.IsFiniteADE P ∧ Quiver.IsoTo k (quivAD ms) P vs) ∨
    (∃ P vs, Quiver.IsAffineADE P ∧ Quiver.IsoTo k (quivAD ms) P vs ∧
      (∃ t, 0 < t ∧ ∀ a < P.m, quivN ns (vs.getD a 0) = t * P.δ a) ∧
      ∀ i < k, quivFD ms i = 0 ∧ quivAs ms i = 0 ∧ quivSy ms i = 0) := by
  have hbal := (sud_conformal_iff hns ms hwf).mp hconf
  have hA : quivAD ms = quivA (baseOf ms) := funext fun i => funext fun j => quivAD_eq ms i j
  have hbw := baseOf_wf ms hwf
  rw [hA] at hconn ⊢
  rcases Quiver.classification_balanced k (quivA (baseOf ms)) (quivN ns) hk
      (quivA_symm _) (quivA_supported _ hbw) hconn (fun i _ => quivA_loop_even _ hbw i)
      (fun i _ => Nat.succ_pos _)
      (fun i hi => by have := hbal i hi; rw [hA] at this; omega) with h | ⟨P, vs, hP, hiso, hN, hex⟩
  · exact .inl h
  · refine .inr ⟨P, vs, hP, hiso, hN, fun i hi => ?_⟩
    have h1 := hbal i hi; have h2 := hex i hi
    rw [hA] at h1
    have hz : quivFD ms i + 2 * (ns i - 1) * quivAs ms i + 2 * (ns i + 3) * quivSy ms i = 0 := by
      unfold quivN at h1 h2; omega
    refine ⟨by omega, ?_, ?_⟩
    · refine Classical.byContradiction fun hne => ?_
      have h3 := quivAs_pos ms hwf (Nat.pos_of_ne_zero hne)
      have : 2 * (ns i - 1) * quivAs ms i ≥ 1 := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hne)
      omega
    · refine Classical.byContradiction fun hne => ?_
      have : 2 * (ns i + 3) * quivSy ms i ≥ 1 := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hne)
      omega

end

end Semisimple
end N2
