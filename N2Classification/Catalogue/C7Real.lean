import N2Classification.Catalogue.C7
import N2Classification.Catalogue.Sound

/-!
# Census C7: the realisation of a generic content by its own skeleton

For a generic content (`Generic`) we build a skeleton `c7b_sk fs c` whose nodes are the
factors that are not the second `SU(2)` leg `q` of a 3-gon `½(2,2,4)` (`c7b_reps`; the first leg
`p` becomes a virtual `so4` node with `φ = p`, `ψ = q`), with one edge per multi-charged hyper
(a 2-gon with the reps of its roles, or the `½(4,2,2)` edge `USp(4) → so4`), and residual
`budget − load` at every node.

* `c7b_realizes_setRes`: the residual equations of `Realizes` and `budgetOK` are automatic for a
  conformal content once everything else of a realisation is given (converse of
  `realizes_conformal`).
* **`c7b_realizes`**: `Generic fs c → Realizes (c7b_sk fs c) fs c ∧ budgetOK (c7b_sk fs c)`.
-/

namespace N2
namespace Catalogue

open Semisimple

/-! ## Setting the residuals -/

/-- The skeleton `s` with residual `budget − load` at every node. -/
def c7b_setRes (s : Skeleton) : Skeleton :=
  ⟨(List.range s.nodes.length).map fun i =>
    { s.nodes.getD i dfltNode with residual := budget (kindAt s i) - load s i }, s.edges⟩

theorem c7b_setRes_len (s : Skeleton) : (c7b_setRes s).nodes.length = s.nodes.length := by
  simp [c7b_setRes]

theorem c7b_setRes_getD (s : Skeleton) {i : Nat} (hi : i < s.nodes.length) :
    (c7b_setRes s).nodes.getD i dfltNode =
      { s.nodes.getD i dfltNode with residual := budget (kindAt s i) - load s i } := by
  simp [c7b_setRes, List.getD_eq_getElem?_getD, hi]

theorem c7b_setRes_kindAt (s : Skeleton) : kindAt (c7b_setRes s) = kindAt s := by
  funext i
  by_cases hi : i < s.nodes.length
  · unfold kindAt
    have := c7b_setRes_getD s hi
    unfold dfltNode at this
    rw [this]
  · unfold kindAt
    have h1 : ¬ i < (c7b_setRes s).nodes.length := by rw [c7b_setRes_len]; exact hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      List.getElem?_eq_none (Nat.le_of_not_lt h1), Option.getD_none]

theorem c7b_setRes_load (s : Skeleton) : load (c7b_setRes s) = load s := by
  funext i
  unfold load
  rw [c7b_setRes_kindAt]
  rfl

theorem c7b_nodeFacs_setRes (s : Skeleton) (φ ψ : Nat → Nat) :
    nodeFacs (c7b_setRes s) φ ψ = nodeFacs s φ ψ := by
  funext i; unfold nodeFacs; rw [c7b_setRes_kindAt]

theorem c7b_facList_setRes (s : Skeleton) (φ ψ : Nat → Nat) :
    facList (c7b_setRes s) φ ψ = facList s φ ψ := by
  unfold facList; rw [c7b_setRes_len, c7b_nodeFacs_setRes]

theorem c7b_edgeHyp_setRes {fs : List Factor} {φ ψ : Nat → Nat} {s : Skeleton} {e : Edge}
    {h : SHyper} : EdgeHyp fs φ ψ (c7b_setRes s) e h ↔ EdgeHyp fs φ ψ s e h := by
  unfold EdgeHyp; rw [c7b_setRes_kindAt]

theorem c7b_edgeReal_setRes {fs : List Factor} {φ ψ : Nat → Nat} {s : Skeleton} {e : Edge}
    {hs : List SHyper} : EdgeReal fs φ ψ (c7b_setRes s) e hs ↔ EdgeReal fs φ ψ s e hs := by
  unfold EdgeReal; simp only [c7b_edgeHyp_setRes]

/-- **The residual equations are automatic** for a conformal content: a pre-realisation of `s`
(everything of `Realizes` but the residual equations) gives a realisation of `c7b_setRes s`,
which is budget-balanced. -/
theorem c7b_realizes_setRes {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (hc : Conformal (gaugeOf fs) c) {s : Skeleton} {φ ψ : Nat → Nat}
    (hp : (facList s φ ψ).Perm (List.range fs.length))
    (hK : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2))
    (hE : ∀ e ∈ s.edges, e.a < s.nodes.length ∧ e.b < s.nodes.length)
    (R : List (Edge × List SHyper)) (Lc : List SHyper) (hR1 : R.map Prod.fst = s.edges)
    (hR2 : ∀ p ∈ R, EdgeReal fs φ ψ s p.1 p.2) (hcp : c.Perm ((R.flatMap Prod.snd) ++ Lc))
    (hL : ∀ h ∈ Lc, Valid (gaugeOf fs) h ∧ ∃ a, LocalAt (gaugeOf fs) h a) :
    Realizes (c7b_setRes s) fs c ∧ budgetOK (c7b_setRes s) = true := by
  have hl := len_gaugeOf fs
  -- the node equation at a factor of node `i`
  have key : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i,
      load s i ≤ budget (kindAt s i) ∧
      budget (kindAt s i) * lsum (Lc.map (contribAt (gaugeOf fs) a)) =
        (budget (kindAt s i) - load s i) * (fs.getD a .G2).data.target := by
    intro i hi a hai
    have haN : a < fs.length := facs_lt hp hi hai
    have hconf := hc a (hl ▸ haN)
    unfold targetAt at hconf
    rw [fac_gaugeOf fs haN] at hconf
    have hT : 0 < (fs.getD a .G2).data.target := target_pos (hfs _ (getD_mem haN))
    have e1 : budget (kindAt s i) * lsum (c.map (contribAt (gaugeOf fs) a)) =
        load s i * (fs.getD a .G2).data.target +
          budget (kindAt s i) * lsum (Lc.map (contribAt (gaugeOf fs) a)) := by
      rw [lsum_perm' _ hcp, List.map_append, lsum_app, Nat.mul_add, lsum_flatMap,
        ← lsum_mul_left']
      have hR' : lsum (R.map fun p => budget (kindAt s i) * lsum (p.2.map
          (contribAt (gaugeOf fs) a))) =
          lsum (R.map fun p => term s i p.1 * (fs.getD a .G2).data.target) :=
        lsum_congr' fun p hpR => edge_node hfs hp hK (hE p.1 (hR1 ▸ List.mem_map_of_mem hpR))
          (hR2 p hpR) hi hai
      rw [hR', lsum_mul_right', load_eq, ← hR1, List.map_map, lsum_eq_sum]
      rfl
    rw [hconf] at e1
    have hle : load s i ≤ budget (kindAt s i) := by
      have : load s i * (fs.getD a .G2).data.target ≤
          budget (kindAt s i) * (fs.getD a .G2).data.target := by omega
      exact Nat.le_of_mul_le_mul_right this hT
    refine ⟨hle, ?_⟩
    rw [Nat.sub_mul]
    omega
  refine ⟨⟨φ, ψ, ?_, ?_, ?_, R, Lc, ?_, ?_, hcp, hL, ?_⟩, ?_⟩
  · rw [c7b_facList_setRes]; exact hp
  · intro i hi a ha
    rw [c7b_setRes_len] at hi
    rw [c7b_nodeFacs_setRes] at ha
    rw [c7b_setRes_kindAt]; exact hK i hi a ha
  · intro e he
    rw [c7b_setRes_len]; exact hE e he
  · exact hR1
  · intro p hp'; exact c7b_edgeReal_setRes.mpr (hR2 p hp')
  · intro i hi a ha
    rw [c7b_setRes_len] at hi
    rw [c7b_nodeFacs_setRes] at ha
    rw [c7b_setRes_kindAt, c7b_setRes_getD s hi]
    exact (key i hi a ha).2
  · unfold budgetOK
    refine List.all_eq_true.mpr fun i hi => ?_
    rw [List.mem_range, c7b_setRes_len] at hi
    have hg := c7b_setRes_getD s hi
    unfold dfltNode at hg
    rw [c7b_setRes_load, hg, c7b_setRes_kindAt]
    have := (key i hi (φ i) (self_mem_nodeFacs i)).1
    simp only [beq_iff_eq]
    omega


/-! ## Positions in a list -/

/-- The position of `x` in `l` (`l.length` if absent). -/
def c7b_pos : List Nat → Nat → Nat
  | [], _ => 0
  | y :: l, x => if y = x then 0 else c7b_pos l x + 1

theorem c7b_pos_spec : ∀ {l : List Nat} {x : Nat}, x ∈ l →
    c7b_pos l x < l.length ∧ l.getD (c7b_pos l x) 0 = x
  | [], _, h => by simp at h
  | y :: l, x, h => by
    unfold c7b_pos
    by_cases e : y = x
    · rw [if_pos e]; simp [e]
    · rw [if_neg e]
      have hx : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨h1, h2⟩ := c7b_pos_spec hx
      exact ⟨by simp; omega, by simpa using h2⟩

theorem c7b_getD_mem : ∀ {l : List Nat} {i : Nat}, i < l.length → l.getD i 0 ∈ l
  | [], _, h => by simp at h
  | y :: l, 0, _ => by simp
  | y :: l, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (c7b_getD_mem (by simp at h; omega))

theorem c7b_getD_inj : ∀ {l : List Nat}, l.Nodup → ∀ {i j : Nat}, i < l.length → j < l.length →
    l.getD i 0 = l.getD j 0 → i = j
  | [], _, _, _, h, _, _ => by simp at h
  | y :: l, hn, i, j, hi, hj, e => by
    have hn' := List.nodup_cons.mp hn
    match i, j with
    | 0, 0 => rfl
    | 0, j + 1 =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e
      exact absurd (e ▸ c7b_getD_mem (by simp at hj; omega)) hn'.1
    | i + 1, 0 =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e
      exact absurd (e.symm ▸ c7b_getD_mem (by simp at hi; omega)) hn'.1
    | i + 1, j + 1 =>
      simp only [List.getD_cons_succ] at e
      have := c7b_getD_inj hn'.2 (by simp at hi; omega) (by simp at hj; omega) e
      omega

theorem c7b_perm_of_nodup_mem {l m : List Nat} (hl : l.Nodup) (hm : m.Nodup)
    (h : ∀ a, a ∈ l ↔ a ∈ m) : l.Perm m := by
  refine List.perm_iff_count.mpr fun a => ?_
  rw [hl.count, hm.count]
  by_cases ha : a ∈ l
  · rw [if_pos ha, if_pos ((h a).mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha ((h a).mpr hb))]

/-! ## The skeleton of a content -/

/-- The kind of a factor (`SO(5)` is written `USp(4)`). -/
def c7b_kindF (f : Factor) : Kind := if f = .B 2 then .fac (.C 2) else .fac f

/-- The irrep of the role `ρ` at the factor `f`. -/
def c7b_repOf (f : Factor) : Role → Rep
  | .suF _ => .F
  | .uspF _ => .F
  | .soV _ => if f = .A 1 then .adj else if f = .A 3 ∨ f = .C 2 ∨ f = .B 2 then .L2 else .V
  | .so7S => .S
  | .g2F => .seven
  | _ => .F

/-- The irrep of a weight (through its first role). -/
def c7b_rep (f : Factor) (w : List Nat) : Rep :=
  match (roles f w).head? with
  | some ρ => c7b_repOf f ρ
  | none => .F

/-- Every non-rare role at a factor is played by the irrep `c7b_repOf` at its kind. -/
theorem c7b_role_rep {f : Factor} {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    (h1 : ρ ≠ .su3Adj) (h2 : ρ ≠ .so9S) :
    ∃ ρ', roleOf (c7b_kindF f) (c7b_repOf f ρ) = some ρ' ∧ ρ' ∈ roles f w := by
  have ho := role_of_other hρ
  cases ρ with
  | suF N =>
    obtain ⟨n, rfl, rfl, -⟩ := role_of_suF hρ
    exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
  | uspF m =>
    rcases role_of_uspF hρ with ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
    · exact ⟨.suF 2, by simp [roleOf, c7b_kindF, c7b_repOf], by decide⟩
    · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
  | soV N =>
    rcases role_of_soV hρ with ⟨n, rfl, rfl, -⟩ | ⟨n, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · by_cases hn : n = 2
      · subst hn; exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
      · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf, hn], hρ⟩
    · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
    · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
    · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
    · exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
  | so7S => rw [ho.1 rfl] at hρ ⊢; exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
  | so9S => exact absurd rfl h2
  | g2F => rw [ho.2.2.1 rfl] at hρ ⊢; exact ⟨_, by simp [roleOf, c7b_kindF, c7b_repOf], hρ⟩
  | su3Adj => exact absurd rfl h1

/-- The irrep `c7b_rep` of a weight with a role, not a rare end. -/
theorem c7b_rep_role {f : Factor} {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    (h1 : ¬ (f = .A 2 ∧ w = [1, 1])) (h2 : ¬ (f = .B 4 ∧ w = [0, 0, 0, 1])) :
    ∃ ρ', roleOf (c7b_kindF f) (c7b_rep f w) = some ρ' ∧ ρ' ∈ roles f w := by
  unfold c7b_rep
  match e : (roles f w).head?, hρ with
  | none, hρ => simp at e; rw [e] at hρ; simp at hρ
  | some ρ₀, _ =>
    have hm : ρ₀ ∈ roles f w := List.mem_of_head? e
    have ho := role_of_other hm
    refine c7b_role_rep hm (fun h => ?_) (fun h => ?_)
    · subst h
      have := ho.2.2.2 rfl; subst this
      apply h1; refine ⟨rfl, ?_⟩
      simp only [roles, List.mem_append] at hm
      rcases hm with (((h | h) | h) | h) | h <;> split at h <;> simp_all
    · subst h
      have := ho.2.1 rfl; subst this
      apply h2; refine ⟨rfl, ?_⟩
      simp only [roles, List.mem_append] at hm
      rcases hm with ((h | h) | h) | h <;> split at h <;> simp_all

theorem c7b_kindOK {f : Factor} (hf : f.Adm) (hne : f ∉ [Factor.F4, .E6, .E7, .E8]) :
    KindOK (c7b_kindF f) f := by
  cases f with
  | A n => simp only [c7b_kindF, KindOK, budget]; simp
  | B n =>
    simp only [Factor.Adm] at hf
    by_cases hn : n = 2
    · subst hn; simp [c7b_kindF, KindOK, budget]
    · simp only [c7b_kindF, KindOK, budget]; simp [hn]; omega
  | C n => simp only [c7b_kindF, KindOK, budget]; simp
  | D n => simp only [Factor.Adm] at hf; simp only [c7b_kindF, KindOK, budget]; simp; omega
  | G2 => simp [c7b_kindF, KindOK, budget]
  | F4 => simp at hne
  | E6 => simp at hne
  | E7 => simp at hne
  | E8 => simp at hne

section Build
variable (fs : List Factor) (c : List SHyper)

/-- `x` is the second `SU(2)` leg of a 3-gon. -/
def c7b_IsQ (x : Nat) : Prop := ∃ h ∈ c, ∃ p u, T3 fs h p x u

/-- `x` is the first `SU(2)` leg (the virtual node) of a 3-gon. -/
def c7b_IsP (x : Nat) : Prop := ∃ h ∈ c, ∃ q u, T3 fs h x q u

open Classical in
/-- The factors standing for nodes. -/
noncomputable def c7b_reps : List Nat :=
  (List.range fs.length).filter fun x => !decide (c7b_IsQ fs c x)

/-- The node of a factor. -/
noncomputable def c7b_idx (x : Nat) : Nat := c7b_pos (c7b_reps fs c) x

open Classical in
/-- The second leg of a virtual node. -/
noncomputable def c7b_partner (x : Nat) : Nat :=
  if hx : ∃ q, ∃ h ∈ c, ∃ u, T3 fs h x q u then hx.choose else 0

open Classical in
/-- The kind of the node of the factor `x`. -/
noncomputable def c7b_kind (x : Nat) : Kind :=
  if c7b_IsP fs c x then .so4 else c7b_kindF (fs.getD x .G2)

/-- `h` is node-local. -/
def c7b_Loc (h : SHyper) : Prop := ∃ a, LocalAt (gaugeOf fs) h a

open Classical in
/-- The edge of a multi-charged hyper. -/
noncomputable def c7b_edge (h : SHyper) : Edge :=
  if ht : ∃ p q u, T3 fs h p q u then
    ⟨c7b_idx fs c ht.choose_spec.choose_spec.choose, c7b_idx fs c ht.choose, .F, .V, true⟩
  else if hg : ∃ a b, Gon2 (gaugeOf fs) h a b then
    ⟨c7b_idx fs c hg.choose, c7b_idx fs c hg.choose_spec.choose,
      c7b_rep (fs.getD hg.choose .G2) (wAt h hg.choose),
      c7b_rep (fs.getD hg.choose_spec.choose .G2) (wAt h hg.choose_spec.choose), h.half⟩
  else ⟨0, 0, .F, .F, true⟩

open Classical in
/-- The multi-charged hypers. -/
noncomputable def c7b_multi : List SHyper := c.filter fun h => !decide (c7b_Loc fs h)

open Classical in
/-- The node-local hypers. -/
noncomputable def c7b_Lc : List SHyper := c.filter fun h => decide (c7b_Loc fs h)

/-- The skeleton before setting the residuals. -/
noncomputable def c7b_sk0 : Skeleton :=
  ⟨(c7b_reps fs c).map fun x => ⟨c7b_kind fs c x, 0, 0⟩, (c7b_multi fs c).map (c7b_edge fs c)⟩

/-- **The skeleton of the content.** -/
noncomputable def c7b_sk : Skeleton := c7b_setRes (c7b_sk0 fs c)

/-- The node-to-factor maps. -/
noncomputable def c7b_φ (i : Nat) : Nat := (c7b_reps fs c).getD i 0
noncomputable def c7b_ψ (i : Nat) : Nat := c7b_partner fs c (c7b_φ fs c i)

theorem c7b_reps_nodup : (c7b_reps fs c).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem c7b_mem_reps {x : Nat} : x ∈ c7b_reps fs c ↔ x < fs.length ∧ ¬ c7b_IsQ fs c x := by
  unfold c7b_reps; simp [List.mem_filter]

theorem c7b_sk0_len : (c7b_sk0 fs c).nodes.length = (c7b_reps fs c).length := by
  simp [c7b_sk0]

theorem c7b_kindAt0 {i : Nat} (hi : i < (c7b_reps fs c).length) :
    kindAt (c7b_sk0 fs c) i = c7b_kind fs c (c7b_φ fs c i) := by
  simp [kindAt, c7b_sk0, c7b_φ, List.getD_eq_getElem?_getD, hi]

theorem c7b_idx_spec {x : Nat} (hx : x < fs.length) (hq : ¬ c7b_IsQ fs c x) :
    c7b_idx fs c x < (c7b_reps fs c).length ∧ c7b_φ fs c (c7b_idx fs c x) = x :=
  c7b_pos_spec ((c7b_mem_reps fs c).mpr ⟨hx, hq⟩)

theorem c7b_φ_mem {i : Nat} (hi : i < (c7b_reps fs c).length) :
    c7b_φ fs c i < fs.length ∧ ¬ c7b_IsQ fs c (c7b_φ fs c i) :=
  (c7b_mem_reps fs c).mp (c7b_getD_mem hi)

theorem c7b_kindF_ne (f : Factor) : c7b_kindF f ≠ .so4 := by
  unfold c7b_kindF; split <;> simp

end Build

/-! ## Legs of 3-gons -/

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

theorem c7b_t3_legs {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) {e : Nat}
    (he : e < fs.length) (hnt : ¬ TrivAt (gaugeOf fs) h e) : e = p ∨ e = q ∨ e = u := by
  have H3 := (t3_struct hfs hv hc hh t).2.2.2.2
  exact Classical.byContradiction fun hn => hnt (H3 e he (fun x => hn (.inl x))
    (fun x => hn (.inr (.inl x))) (fun x => hn (.inr (.inr x))))

/-- A hyper charged at an `SU(2)` leg of a 3-gon `h` is `h`. -/
theorem c7b_t3_eq {h h' : SHyper} (hh : h ∈ c) (hh' : h' ∈ c) {p q u : Nat}
    (t : T3 fs h p q u) {x : Nat} (hx : x = p ∨ x = q) (hnt : ¬ TrivAt (gaugeOf fs) h' x) :
    h' = h := by
  refine Classical.byContradiction fun hne => hnt ?_
  have hm : h' ∈ c.erase h := (List.mem_erase_of_ne hne).mpr hh'
  rcases hx with rfl | rfl
  · exact t3_only hfs hv hc hh t h' hm
  · exact saturated hfs hv hc hh t.lt.2.1 (t3_sat hfs hv hc hh t).2 h' hm

/-- Two 3-gons sharing an `SU(2)` leg are equal, with equal legs. -/
theorem c7b_t3_unique {h h' : SHyper} (hh : h ∈ c) (hh' : h' ∈ c) {p q u p' q' u' : Nat}
    (t : T3 fs h p q u) (t' : T3 fs h' p' q' u')
    (hx : p' = p ∨ p' = q ∨ q' = p ∨ q' = q) : h' = h ∧ p' = p ∧ q' = q ∧ u' = u := by
  have e : h' = h := by
    rcases hx with hx | hx | hx | hx
    · exact c7b_t3_eq hfs hv hc hh hh' t (.inl hx) (hx ▸ t'.2.2.2.2.2.2.2.2.1)
    · exact c7b_t3_eq hfs hv hc hh hh' t (.inr hx) (hx ▸ t'.2.2.2.2.2.2.2.2.1)
    · exact c7b_t3_eq hfs hv hc hh hh' t (.inl hx) (hx ▸ t'.2.2.2.2.2.2.2.2.2.1)
    · exact c7b_t3_eq hfs hv hc hh hh' t (.inr hx) (hx ▸ t'.2.2.2.2.2.2.2.2.2.1)
  subst e
  have lp := c7b_t3_legs hfs hv hc hh t t'.lt.1 t'.2.2.2.2.2.2.2.2.1
  have lq := c7b_t3_legs hfs hv hc hh t t'.lt.2.1 t'.2.2.2.2.2.2.2.2.2.1
  have lu := c7b_t3_legs hfs hv hc hh t t'.lt.2.2 t'.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hpq, -, -, -, -, hAp, hAq, hU, -⟩ := t
  obtain ⟨hpq', -, -, -, -, hAp', hAq', hU', -⟩ := t'
  have n1 : u' ≠ p := fun e => not_isU4_A1 (by rw [← hAp, ← e]; exact hU')
  have n2 : u' ≠ q := fun e => not_isU4_A1 (by rw [← hAq, ← e]; exact hU')
  have n3 : p' ≠ u := fun e => not_isU4_A1 (by rw [← hAp', e]; exact hU)
  have n4 : q' ≠ u := fun e => not_isU4_A1 (by rw [← hAq', e]; exact hU)
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> omega

theorem c7b_P_notQ {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    ¬ c7b_IsQ fs c p := by
  rintro ⟨h', hh', p', u', t'⟩
  have := c7b_t3_unique hfs hv hc hh hh' t t' (.inr (.inr (.inl rfl)))
  have := t.1; omega

omit hfs hv hc in
theorem c7b_U_notPQ {h : SHyper} (t : T3 fs h p q u) :
    ¬ c7b_IsQ fs c u ∧ ¬ c7b_IsP fs c u := by
  have hU := t.2.2.2.2.2.2.2.1
  refine ⟨fun ⟨h', _, p', u', t'⟩ => ?_, fun ⟨h', _, q', u', t'⟩ => ?_⟩
  · exact not_isU4_A1 (t'.2.2.2.2.2.2.1 ▸ hU)
  · exact not_isU4_A1 (t'.2.2.2.2.2.1 ▸ hU)

theorem c7b_partner_eq {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    c7b_partner fs c p = q := by
  have hx : ∃ q, ∃ h ∈ c, ∃ u, T3 fs h p q u := ⟨q, h, hh, u, t⟩
  unfold c7b_partner
  rw [dif_pos hx]
  obtain ⟨h', hh', u', t'⟩ := hx.choose_spec
  exact (c7b_t3_unique hfs hv hc hh hh' t t' (.inl rfl)).2.2.1

theorem c7b_P_notQ' {x : Nat} (hP : c7b_IsP fs c x) : ¬ c7b_IsQ fs c x := by
  obtain ⟨h, hh, q, u, t⟩ := hP
  exact c7b_P_notQ hfs hv hc hh t

/-- The ends of a 2-gon are not legs of 3-gons. -/
theorem c7b_gon2_notPQ {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) :
    ¬ c7b_IsQ fs c a ∧ ¬ c7b_IsP fs c a := by
  have key : ∀ {h' : SHyper}, h' ∈ c → ∀ {p q u : Nat}, T3 fs h' p q u → a = p ∨ a = q → False := by
    intro h' hh' p q u t hx
    have e := c7b_t3_eq hfs hv hc hh' hh t hx g.2.2.2.1
    subst e
    obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
    exact not_gon2_three (by omega) hq hu (by omega) hpu hqu hntp hntq hntu g
  exact ⟨fun ⟨h', hh', p, u, t⟩ => key hh' t (.inr rfl),
    fun ⟨h', hh', q, u, t⟩ => key hh' t (.inl rfl)⟩

/-- **The multi-charged hypers** of a content without trifundamental: 3-gons `½(2,2,4)` and
2-gons. -/
theorem c7b_cases (hnT : ¬ Tri fs c) {h : SHyper} (hh : h ∈ c) (hnl : ¬ c7b_Loc fs h) :
    (∃ p q u, T3 fs h p q u) ∨ (∃ a b, Gon2 (gaugeOf fs) h a b) := by
  have hl := len_gaugeOf fs
  obtain ⟨a, ha, hnta⟩ := (hv h hh).2.2.1
  rw [hl] at ha
  rcases hyper_cases hfs hv hc hh ha hnta with H | ⟨b, hb, hba, hntb, H2, -⟩ |
      ⟨b, hb, d, hd, hba, hda, hbd, hntb, hntd, H3, -⟩
  · exact absurd ⟨a, hl ▸ ha, hnta, fun b hb hba => H b (hl ▸ hb) hba⟩ hnl
  · exact .inr ⟨a, b, Ne.symm hba, hl ▸ ha, hl ▸ hb, hnta, hntb,
      fun e he h1 h2 => H2 e (hl ▸ he) h1 h2⟩
  · have mk : ∀ x y z, x < fs.length → y < fs.length → z < fs.length → x ≠ y →
        ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y → ¬ TrivAt (gaugeOf fs) h z →
        LegA fs h x → LegA fs h y → LegU fs h z → ∃ p q u, T3 fs h p q u := by
      intro x y z hx hy hz hxy nx ny nz Lx Ly Lz
      have hxz : x ≠ z := fun e => Lz.not_A (e ▸ Lx.1)
      have hyz : y ≠ z := fun e => Lz.not_A (e ▸ Ly.1)
      rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
      · exact ⟨x, y, z, hlt, hy, hz, hxz, hyz, Lx.1, Ly.1, Lz.1, nx, ny, nz⟩
      · exact ⟨y, x, z, hlt, hx, hz, hyz, hxz, Ly.1, Lx.1, Lz.1, ny, nx, nz⟩
    rcases tri_cases hfs hv hc hh ha hb hd (Ne.symm hba) (Ne.symm hda) hbd hnta hntb hntd with
      ⟨L1, L2, L3⟩ | ⟨-, ⟨L1, L2, L3⟩ | ⟨L1, L2, L3⟩ | ⟨L1, L2, L3⟩⟩
    · exact absurd ⟨h, hh, a, b, d, ⟨Ne.symm hba, Ne.symm hda, hbd, hl ▸ ha, hl ▸ hb, hl ▸ hd,
        hnta, hntb, hntd, fun e he h1 h2 h3 => H3 e (hl ▸ he) h1 h2 h3⟩, L1.1, L2.1, L3.1⟩ hnT
    · exact .inl (mk a b d ha hb hd (Ne.symm hba) hnta hntb hntd L1 L2 L3)
    · exact .inl (mk a d b ha hd hb (Ne.symm hda) hnta hntd hntb L1 L3 L2)
    · exact .inl (mk b d a hb hd ha hbd hntb hntd hnta L2 L3 L1)

/-- The second leg of a virtual node. -/
theorem c7b_ψ_spec {i : Nat} (hP : c7b_IsP fs c (c7b_φ fs c i)) :
    ∃ h ∈ c, ∃ u, T3 fs h (c7b_φ fs c i) (c7b_ψ fs c i) u := by
  obtain ⟨h, hh, q, u, t⟩ := hP
  refine ⟨h, hh, u, ?_⟩
  unfold c7b_ψ; rw [c7b_partner_eq hfs hv hc hh t]; exact t

omit hfs hv hc in
open Classical in
theorem c7b_nodeFacs {i : Nat} (hi : i < (c7b_reps fs c).length) :
    nodeFacs (c7b_sk0 fs c) (c7b_φ fs c) (c7b_ψ fs c) i =
      if c7b_IsP fs c (c7b_φ fs c i) then [c7b_φ fs c i, c7b_ψ fs c i] else [c7b_φ fs c i] := by
  unfold nodeFacs
  rw [c7b_kindAt0 fs c hi]
  unfold c7b_kind
  by_cases hP : c7b_IsP fs c (c7b_φ fs c i)
  · rw [if_pos hP, if_pos rfl, if_pos hP]
  · rw [if_neg hP, if_neg hP, if_neg (c7b_kindF_ne _)]

end Model

/-- Nodup of a `flatMap` over a range. -/
theorem c7b_nodup_flatMap_range (f : Nat → List Nat) :
    ∀ n, (∀ i < n, (f i).Nodup) → (∀ i < n, ∀ j < n, i ≠ j → ∀ x ∈ f i, x ∉ f j) →
      ((List.range n).flatMap f).Nodup
  | 0, _, _ => by simp
  | n + 1, h1, h2 => by
    rw [List.range_succ, List.flatMap_append, List.nodup_append]
    refine ⟨c7b_nodup_flatMap_range f n (fun i hi => h1 i (by omega))
      (fun i hi j hj => h2 i (by omega) j (by omega)), by simpa using h1 n (by omega), ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨i, hi, hai⟩ := List.mem_flatMap.mp ha
    rw [List.mem_range] at hi
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
    exact h2 i (by omega) n (by omega) (by omega) a hai hb

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

open Classical in
/-- **The node factors are a permutation of the factors.** -/
theorem c7b_perm :
    (facList (c7b_sk0 fs c) (c7b_φ fs c) (c7b_ψ fs c)).Perm (List.range fs.length) := by
  have NF := fun {i : Nat} (hi : i < (c7b_reps fs c).length) => c7b_nodeFacs hi
  -- elements of a node
  have elem : ∀ i < (c7b_reps fs c).length, ∀ x ∈ nodeFacs (c7b_sk0 fs c) (c7b_φ fs c)
      (c7b_ψ fs c) i, (x = c7b_φ fs c i) ∨
        (x = c7b_ψ fs c i ∧ ∃ h ∈ c, ∃ u, T3 fs h (c7b_φ fs c i) (c7b_ψ fs c i) u) := by
    intro i hi x hx
    rw [NF hi] at hx
    split at hx
    · rename_i hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨rfl, c7b_ψ_spec hfs hv hc hP⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact .inl hx
  unfold facList
  rw [c7b_sk0_len]
  refine c7b_perm_of_nodup_mem ?_ List.nodup_range fun x => ?_
  · refine c7b_nodup_flatMap_range _ _ (fun i hi => ?_) (fun i hi j hj hij x hx hx' => ?_)
    · rw [NF hi]
      split
      · rename_i hP
        obtain ⟨h, hh, u, t⟩ := c7b_ψ_spec hfs hv hc hP
        have := t.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        omega
      · simp
    · have inj := fun (e : c7b_φ fs c i = c7b_φ fs c j) =>
        hij (c7b_getD_inj (c7b_reps_nodup fs c) hi hj e)
      rcases elem i hi x hx with e1 | ⟨e1, h, hh, u, t⟩ <;>
        rcases elem j hj x hx' with e2 | ⟨e2, h', hh', u', t'⟩
      · exact inj (e1.symm.trans e2)
      · exact (c7b_φ_mem fs c hi).2 (e1 ▸ e2 ▸ ⟨h', hh', _, u', t'⟩)
      · exact (c7b_φ_mem fs c hj).2 (e2 ▸ e1 ▸ ⟨h, hh, _, u, t⟩)
      · have := c7b_t3_unique hfs hv hc hh' hh t' t (.inr (.inr (.inr (e1.symm.trans e2))))
        exact inj this.2.1
  · simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases elem i hi x hx with rfl | ⟨rfl, h, hh, u, t⟩
      · exact (c7b_φ_mem fs c hi).1
      · exact t.lt.2.1
    · intro hx
      by_cases hq : c7b_IsQ fs c x
      · obtain ⟨h, hh, p, u, t⟩ := hq
        have hpq := c7b_P_notQ hfs hv hc hh t
        obtain ⟨hi, he⟩ := c7b_idx_spec fs c t.lt.1 hpq
        refine ⟨c7b_idx fs c p, hi, ?_⟩
        rw [NF hi, he, if_pos ⟨h, hh, x, u, t⟩]
        unfold c7b_ψ; rw [he, c7b_partner_eq hfs hv hc hh t]; simp
      · obtain ⟨hi, he⟩ := c7b_idx_spec fs c hx hq
        refine ⟨c7b_idx fs c x, hi, ?_⟩
        rw [NF hi, he]; split <;> simp

omit hv hc in
theorem c7b_kindOK_at (hne : ∀ a < fs.length, fs.getD a .G2 ∉ [Factor.F4, .E6, .E7, .E8])
    {a : Nat} (ha : a < fs.length) : KindOK (c7b_kindF (fs.getD a .G2)) (fs.getD a .G2) :=
  c7b_kindOK (hfs _ (getD_mem ha)) (hne a ha)

theorem c7b_t3_same {h : SHyper} (hh : h ∈ c) {p q u p' q' u' : Nat}
    (t : T3 fs h p q u) (t' : T3 fs h p' q' u') : p' = p ∧ q' = q ∧ u' = u := by
  have lp := c7b_t3_legs hfs hv hc hh t t'.lt.1 t'.2.2.2.2.2.2.2.2.1
  have n3 : p' ≠ u := fun e => not_isU4_A1 (by rw [← t'.2.2.2.2.2.1, e]; exact t.2.2.2.2.2.2.2.1)
  have hx : p' = p ∨ p' = q ∨ q' = p ∨ q' = q := by omega
  exact (c7b_t3_unique hfs hv hc hh hh t t' hx).2

theorem c7b_edge_t3 {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    c7b_edge fs c h = ⟨c7b_idx fs c u, c7b_idx fs c p, .F, .V, true⟩ := by
  have ht : ∃ p q u, T3 fs h p q u := ⟨p, q, u, t⟩
  unfold c7b_edge; rw [dif_pos ht]
  have := c7b_t3_same hfs hv hc hh t ht.choose_spec.choose_spec.choose_spec
  rw [this.2.2, this.1]

omit hfs hv hc in
theorem c7b_edge_gon2 {h : SHyper} (ht : ¬ ∃ p q u, T3 fs h p q u)
    (hg : ∃ a b, Gon2 (gaugeOf fs) h a b) :
    ∃ a b, Gon2 (gaugeOf fs) h a b ∧ c7b_edge fs c h = ⟨c7b_idx fs c a, c7b_idx fs c b,
      c7b_rep (fs.getD a .G2) (wAt h a), c7b_rep (fs.getD b .G2) (wAt h b), h.half⟩ := by
  refine ⟨_, _, hg.choose_spec.choose_spec, ?_⟩
  unfold c7b_edge; rw [dif_neg ht, dif_pos hg]

/-- **The edge of a multi-charged hyper** is in range and realised by the hyper. -/
theorem c7b_edge_ok (G : Generic fs c) {h : SHyper} (hh : h ∈ c) (hnl : ¬ c7b_Loc fs h) :
    (c7b_edge fs c h).a < (c7b_reps fs c).length ∧ (c7b_edge fs c h).b < (c7b_reps fs c).length ∧
      EdgeReal fs (c7b_φ fs c) (c7b_ψ fs c) (c7b_sk0 fs c) (c7b_edge fs c h) [h] := by
  have hl := len_gaugeOf fs
  by_cases ht : ∃ p q u, T3 fs h p q u
  · obtain ⟨p, q, u, t'⟩ := ht
    rw [c7b_edge_t3 hfs hv hc hh t']
    obtain ⟨hf, LAp, LAq, LUu, H3⟩ := t3_struct hfs hv hc hh t'
    obtain ⟨iu, φu⟩ := c7b_idx_spec fs c t'.lt.2.2 (c7b_U_notPQ t').1
    obtain ⟨ip, φp⟩ := c7b_idx_spec fs c t'.lt.1 (c7b_P_notQ hfs hv hc hh t')
    have ψp : c7b_ψ fs c (c7b_idx fs c p) = q := by
      unfold c7b_ψ; rw [φp]; exact c7b_partner_eq hfs hv hc hh t'
    have kp : kindAt (c7b_sk0 fs c) (c7b_idx fs c p) = .so4 := by
      rw [c7b_kindAt0 fs c ip, φp]; unfold c7b_kind; rw [if_pos ⟨h, hh, q, u, t'⟩]
    have ku : kindAt (c7b_sk0 fs c) (c7b_idx fs c u) = .fac (.C 2) := by
      rw [c7b_kindAt0 fs c iu, φu]; unfold c7b_kind; rw [if_neg (c7b_U_notPQ t').2]
      rcases LUu.1 with e | e <;> rw [e] <;> rfl
    refine ⟨iu, ip, .inl ⟨h, rfl, hf, hv h hh, ?_⟩⟩
    simp only
    rw [if_pos kp, φu, φp, ψp]
    obtain ⟨hpq, hq, hu', hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t'
    refine ⟨ku, by trivial, by trivial, by trivial, hf, ⟨hpu.symm, hqu.symm, by omega, hl ▸ hu', hl ▸ (by omega),
      hl ▸ hq, hntu, hntp, hntq, fun e he h1 h2 h3 => H3 e (hl ▸ he) h2 h3 h1⟩, ?_, LAp.2, LAq.2⟩
    rw [LUu.2]; exact uspF2_mem_U4 LUu.1
  · have hg : ∃ a b, Gon2 (gaugeOf fs) h a b :=
      (c7b_cases hfs hv hc G.noTri hh hnl).resolve_left ht
    obtain ⟨a, b, g, e⟩ := c7b_edge_gon2 (c := c) ht hg
    rw [e]
    have ha : a < fs.length := hl ▸ g.2.1
    have hb : b < fs.length := hl ▸ g.2.2.1
    obtain ⟨qa, pa⟩ := c7b_gon2_notPQ hfs hv hc hh g
    obtain ⟨qb, pb⟩ := c7b_gon2_notPQ hfs hv hc hh g.symm
    obtain ⟨ia, φa⟩ := c7b_idx_spec fs c ha qa
    obtain ⟨ib, φb⟩ := c7b_idx_spec fs c hb qb
    have ka : kindAt (c7b_sk0 fs c) (c7b_idx fs c a) = c7b_kindF (fs.getD a .G2) := by
      rw [c7b_kindAt0 fs c ia, φa]; unfold c7b_kind; rw [if_neg pa]
    have kb : kindAt (c7b_sk0 fs c) (c7b_idx fs c b) = c7b_kindF (fs.getD b .G2) := by
      rw [c7b_kindAt0 fs c ib, φb]; unfold c7b_kind; rw [if_neg pb]
    have hbp := multi_charged_pair' fs hfs c hv hc hh ha hb g.1 g.2.2.2.1 g.2.2.2.2.1
      (fun d hd h1 h2 => g.2.2.2.2.2 d (hl ▸ hd) h1 h2)
    obtain ⟨ra, hra, rb, hrb, -⟩ := btPairOK_exists hbp
    have nr : ∀ {x y : Nat}, x < fs.length → y < fs.length → y ≠ x →
        ¬ TrivAt (gaugeOf fs) h y → ¬ (fs.getD x .G2 = .A 2 ∧ wAt h x = [1, 1]) ∧
          ¬ (fs.getD x .G2 = .B 4 ∧ wAt h x = [0, 0, 0, 1]) := by
      intro x y hx hy hyx hnt
      exact ⟨fun H => G.noRare ⟨h, hh, x, hx, y, hy, hyx, hnt, .inl H⟩,
        fun H => G.noRare ⟨h, hh, x, hx, y, hy, hyx, hnt, .inr H⟩⟩
    have Ra := c7b_rep_role hra (nr ha hb g.1.symm g.2.2.2.2.1).1 (nr ha hb g.1.symm g.2.2.2.2.1).2
    have Rb := c7b_rep_role hrb (nr hb ha g.1 g.2.2.2.1).1 (nr hb ha g.1 g.2.2.2.1).2
    refine ⟨ia, ib, .inl ⟨h, rfl, rfl, hv h hh, ?_⟩⟩
    simp only
    rw [kb, if_neg (c7b_kindF_ne _), φa, φb, ka]
    exact ⟨g, Ra, Rb⟩

end Model

theorem c7b_flatMap_single {α β : Type} (f : α → β) :
    ∀ l : List α, ((l.map fun h => (f h, [h])).flatMap Prod.snd) = l
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.flatMap_cons, c7b_flatMap_single f l]; rfl

open Classical in
/-- **A generic content realises its own skeleton**, which is budget-balanced. -/
theorem c7b_realizes {fs : List Factor} {c : List SHyper} (G : Generic fs c) :
    Realizes (c7b_sk fs c) fs c ∧ budgetOK (c7b_sk fs c) = true := by
  have hfs := G.adm
  have hv := G.valid
  have hc := G.conf
  have hmem : ∀ h ∈ c7b_multi fs c, h ∈ c ∧ ¬ c7b_Loc fs h := by
    intro h hm; unfold c7b_multi at hm; simpa [List.mem_filter] using hm
  refine c7b_realizes_setRes hfs hc (c7b_perm hfs hv hc) ?_ ?_
    ((c7b_multi fs c).map fun h => (c7b_edge fs c h, [h])) (c7b_Lc fs c) ?_ ?_ ?_ ?_
  · intro i hi a ha
    rw [c7b_sk0_len] at hi
    rw [c7b_nodeFacs hi] at ha
    rw [c7b_kindAt0 fs c hi]
    unfold c7b_kind
    split at ha
    · rename_i hP
      rw [if_pos hP]
      obtain ⟨h, hh, u, t⟩ := c7b_ψ_spec hfs hv hc hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact t.2.2.2.2.2.1
      · exact t.2.2.2.2.2.2.1
    · rename_i hP
      rw [if_neg hP]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact c7b_kindOK_at hfs G.noExc (c7b_φ_mem fs c hi).1
  · intro e he
    rw [c7b_sk0_len]
    simp only [c7b_sk0, List.mem_map] at he
    obtain ⟨h, hm, rfl⟩ := he
    obtain ⟨h1, h2, -⟩ := c7b_edge_ok hfs hv hc G (hmem h hm).1 (hmem h hm).2
    exact ⟨h1, h2⟩
  · simp [c7b_sk0, List.map_map]
  · intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨h, hm, rfl⟩ := hp
    exact (c7b_edge_ok hfs hv hc G (hmem h hm).1 (hmem h hm).2).2.2
  · rw [c7b_flatMap_single]
    unfold c7b_multi c7b_Lc
    refine (List.perm_append_comm.trans ?_).symm
    have := List.filter_append_perm (fun h => decide (c7b_Loc fs h)) c
    simpa using this
  · intro h hm
    unfold c7b_Lc at hm
    simp only [List.mem_filter, decide_eq_true_eq] at hm
    exact ⟨hv h hm.1, hm.2⟩

end Catalogue
end N2
