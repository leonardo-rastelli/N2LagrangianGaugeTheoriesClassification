import N2Classification.Catalogue.C7ADE
import N2Classification.Catalogue.Cycles

/-!
# Census C7: plateau components of type `Ã` are the catalogue cycles (`cycle_bridge`)

Let `x₁` be a plateau vertex of a generic content whose effective component is a cycle
`Ã_{m-1}` (`m ≥ 3`, forced by the plateau).

* **Constant label** (`cyc_lab`): by `CQ.plateau_classification` every vertex of the component is
  a trunk, descending or end vertex of label `≤ c = Yc x₁`; a vertex of minimal label `< c` would
  be descending, with a strictly smaller neighbour on the cycle. So all labels are `c` and every
  vertex is a trunk vertex of the effective graph (two neighbours, simple edges, exact balance).
* **No 3-gons, no local matter**: a `q` leg of a 3-gon would put its `p` leg (label `2`) next to
  its `USp(4)` (label `3, 4`) on the cycle; so every factor is on the cycle (`c7b_conn`), and by
  `trunk_tight` every hyper is the unique 2-gon of one cycle edge.
* **Typed edges** (`cyc_cls`): both ends being trunk vertices, every edge is of type `TEdge c`
  seen from both ends; this leaves `SU(c) – SU(c)` full bifundamentals and `SO(c+2) – USp(c)`
  half-bifundamentals (`CycCls`).
* **Realisation** (`cyc_realizes`): a content with this cycle data realises any cycle skeleton
  whose node kinds and edge irreps match; `c = 4` gives `mixLoop`, otherwise the cycle is
  monochromatic `SU(c)` (`suLoop`) or alternating `SO(c+2) – USp(c)` (`soUspLoop`, even length).

**`cycle_bridge_proof : CycleBridge`.**
-/

namespace N2
namespace Catalogue

open Semisimple Semisimple.Trunk

/-! ## Typed edges at constant label -/

theorem cyc_roles_G2 {w : List Nat} {r : Role} (h : r ∈ roles .G2 w) : r = .g2F := by
  simp only [roles] at h; split at h <;> simp_all

theorem cyc_su2 : Role.suF 2 ∈ roles (.A 1) [1] := by decide

/-- The edge classes of a balanced cycle of label `cc`, seen from the end `a`. -/
def CycCls (cc : Nat) (fa fb : Factor) (wa wb : List Nat) (half : Bool) : Prop :=
  (half = false ∧ 2 ≤ cc ∧ fa = .A (cc - 1) ∧ fb = .A (cc - 1) ∧ Role.suF cc ∈ roles fa wa ∧
    Role.suF cc ∈ roles fb wb) ∨
  (half = true ∧ cc % 2 = 0 ∧ Role.soV (cc + 2) ∈ roles fa wa ∧
    Role.uspF (cc / 2) ∈ roles fb wb) ∨
  (half = true ∧ cc % 2 = 0 ∧ Role.uspF (cc / 2) ∈ roles fa wa ∧
    Role.soV (cc + 2) ∈ roles fb wb)

theorem CycCls.symm {cc : Nat} {fa fb : Factor} {wa wb : List Nat} {half : Bool}
    (h : CycCls cc fa fb wa wb half) : CycCls cc fb fa wb wa half := by
  rcases h with ⟨a, b, c, d, e, f⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact .inl ⟨a, b, d, c, f, e⟩
  · exact .inr (.inr ⟨a, b, d, c⟩)
  · exact .inr (.inl ⟨a, b, d, c⟩)

/-- A full edge out of a `USp(2m)` (`m ≥ 2`, or `SO(5)`) is never of type `TEdge` from that
end. -/
theorem cyc_no_full_usp {cc m : Nat} {f : Factor} {w w' : List Nat} {f' : Factor}
    (hf : f.Adm) (hm : Role.uspF m ∈ roles f w) (hm2 : 2 ≤ m) {r r' : Role}
    (hr : r ∈ roles f w) (hr' : r' ∈ roles f' w') (t : TEdge cc r r' false) : False := by
  have hfC : (f = .C m ∧ w = ω m 0) ∨ (f = .B 2 ∧ m = 2 ∧ w = [0, 1]) := by
    rcases role_of_uspF hm with h | h | h
    · exact .inl h
    · omega
    · exact .inr h
  cases r <;> cases r' <;> simp [TEdge] at t
  all_goals first
    | omega
    | (obtain ⟨n, e, -⟩ := role_of_suF hr
       rcases hfC with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at e <;> cases e)
    | (rcases role_of_uspF hr with ⟨e, -⟩ | ⟨e, h1, -⟩ | ⟨e, h1, -⟩ <;>
        rcases hfC with ⟨e', -⟩ | ⟨e', h2, -⟩ <;> rw [e'] at e <;> (try simp at e) <;> omega)

/-- **The typed edges of a balanced cycle.** -/
theorem cyc_cls {cc : Nat} {fa fb : Factor} {wa wb : List Nat} {half : Bool} (hfa : fa.Adm)
    (hfb : fb.Adm) {ra rb ra' rb' : Role} (hra : ra ∈ roles fa wa) (hrb : rb ∈ roles fb wb)
    (hra' : ra' ∈ roles fa wa) (hrb' : rb' ∈ roles fb wb) (t : TEdge cc ra rb half)
    (t' : TEdge cc rb' ra' half) : CycCls cc fa fb wa wb half := by
  cases ra <;> cases rb <;> simp only [TEdge] at t
  · -- suF – suF
    rename_i N M
    obtain ⟨rfl, rfl, rfl⟩ := t
    obtain ⟨n, rfl, e, -⟩ := role_of_suF hra
    obtain ⟨n', rfl, e', -⟩ := role_of_suF hrb
    simp only [Factor.Adm] at hfa
    refine .inl ⟨rfl, by omega, by congr 1 <;> omega, by congr 1 <;> omega, hra, hrb⟩
  · -- suF – uspF
    rename_i N m
    obtain ⟨rfl, hm, rfl⟩ := t
    by_cases h1 : m = 1
    · subst h1
      obtain ⟨n, rfl, e, -⟩ := role_of_suF hra
      rcases role_of_uspF hrb with ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, h, -⟩
      · simp [Factor.Adm] at hfb
      · have : n = 1 := by omega
        subst this
        exact .inl ⟨rfl, by omega, by congr 1 <;> omega, by congr 1 <;> omega, hra, by rw [← hm]; exact cyc_su2⟩
      · omega
    · have hm2 : 2 ≤ m := by
        rcases role_of_uspF hrb with ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
        · simp only [Factor.Adm] at hfb; omega
        · omega
        · omega
      exact (cyc_no_full_usp hfb hrb hm2 hrb' hra' t').elim
  · -- uspF – suF
    rename_i m N
    obtain ⟨rfl, rfl, rfl, rfl⟩ := t
    obtain ⟨n, rfl, e, -⟩ := role_of_suF hrb
    have : n = 1 := by omega
    subst this
    rcases role_of_uspF hra with ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, h, -⟩
    · simp [Factor.Adm] at hfa
    · exact .inl ⟨rfl, by omega, by congr 1 <;> omega, by congr 1 <;> omega, cyc_su2, hrb⟩
    · omega
  · -- uspF – uspF
    rename_i m m'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := t
    rcases role_of_uspF hra with ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, h, -⟩
    · simp [Factor.Adm] at hfa
    · rcases role_of_uspF hrb with ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, h, -⟩
      · simp [Factor.Adm] at hfb
      · exact .inl ⟨rfl, by omega, by congr 1 <;> omega, by congr 1 <;> omega, cyc_su2, cyc_su2⟩
      · omega
    · omega
  · -- uspF – soV
    rename_i m N
    rcases t with ⟨rfl, hm, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact .inr (.inr ⟨rfl, by omega, by rw [show cc / 2 = m by omega]; exact hra, hrb⟩)
    · -- `c = 3`: `USp(4)` through its `4` to a `USp(4)` through its `5`; not tight from the
      -- other end
      exfalso
      have hb : (fb = .B 2 ∧ wb = [1, 0]) ∨ (fb = .C 2 ∧ wb = [0, 1]) := by
        rcases role_of_soV hrb with ⟨n, rfl, h, rfl⟩ | ⟨n, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ |
          ⟨rfl, -, rfl⟩
        · have : n = 2 := by omega
          subst this; exact .inl ⟨rfl, rfl⟩
        · omega
        · omega
        · omega
        · exact .inr ⟨rfl, rfl⟩
      have ha : (fa = .C 2 ∧ wa = [1, 0]) ∨ (fa = .B 2 ∧ wa = [0, 1]) := by
        rcases role_of_uspF hra with ⟨rfl, rfl⟩ | ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · omega
        · exact .inr ⟨rfl, rfl⟩
      have e1 : rb' = .soV 5 := by
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [show roles (.B 2) [1, 0] = [.soV 5] by decide] at hrb'; simpa using hrb'
        · rw [show roles (.C 2) [0, 1] = [.soV 5] by decide] at hrb'; simpa using hrb'
      have e2 : ra' = .uspF 2 := by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [show roles (.C 2) [1, 0] = [.uspF 2] by decide] at hra'; simpa using hra'
        · rw [show roles (.B 2) [0, 1] = [.uspF 2] by decide] at hra'; simpa using hra'
      subst e1 e2
      simp only [TEdge] at t'
      omega
  · -- soV – uspF
    rename_i N m
    obtain ⟨rfl, hm, rfl⟩ := t
    exact .inr (.inl ⟨rfl, by omega, hra, by rw [show cc / 2 = m by omega]; exact hrb⟩)
  · -- g2F – uspF
    exfalso
    have := cyc_roles_G2 (w := wa) (r := ra') ((role_of_other hra).2.2.1 rfl ▸ hra')
    subst this
    obtain ⟨-, -, rfl⟩ := t
    cases rb' <;> simp [TEdge] at t'

/-! ## The factors of the ends -/

theorem cyc_soV_fac {cc : Nat} {f : Factor} {w : List Nat} (hf : f.Adm)
    (h : Role.soV (cc + 2) ∈ roles f w) (he : cc % 2 = 0) :
    (f = .D (cc / 2 + 1) ∧ 6 ≤ cc) ∨ (f = .A 3 ∧ cc = 4) := by
  rcases role_of_soV h with ⟨n, -, h1, -⟩ | ⟨n, rfl, h1, -⟩ | ⟨-, h1, -⟩ | ⟨rfl, h1, -⟩ |
    ⟨-, h1, -⟩
  · omega
  · simp only [Factor.Adm] at hf
    exact .inl ⟨by rw [show n = cc / 2 + 1 by omega], by omega⟩
  · omega
  · exact .inr ⟨rfl, by omega⟩
  · omega

theorem cyc_uspF_fac {cc : Nat} {f : Factor} {w : List Nat} (hf : f.Adm)
    (h : Role.uspF (cc / 2) ∈ roles f w) (h4 : 4 ≤ cc) :
    f = .C (cc / 2) ∨ (f = .B 2 ∧ cc / 2 = 2) := by
  rcases role_of_uspF h with ⟨e, -⟩ | ⟨-, h1, -⟩ | ⟨e, h1, -⟩
  · exact .inl e
  · omega
  · exact .inr ⟨e, h1⟩

/-- At an `SU` vertex (label `≠ 4`) the edge is an `SU – SU` bifundamental. -/
theorem cyc_cls_A {cc n : Nat} {fa fb : Factor} {wa wb : List Nat} {half : Bool}
    (hfa : fa.Adm) (hfb : fb.Adm) (hcc : cc ≠ 4) (h : CycCls cc fa fb wa wb half)
    (hA : fa = .A n) :
    half = false ∧ 2 ≤ cc ∧ fa = .A (cc - 1) ∧ fb = .A (cc - 1) ∧ Role.suF cc ∈ roles fa wa ∧
      Role.suF cc ∈ roles fb wb := by
  rcases h with h | ⟨-, he, h1, -⟩ | ⟨-, he, h1, h2⟩
  · exact h
  · rcases cyc_soV_fac hfa h1 he with ⟨e, -⟩ | ⟨-, e⟩
    · rw [hA] at e; cases e
    · exact absurd e hcc
  · have h4 : 4 ≤ cc := by
      rcases cyc_soV_fac hfb h2 he with ⟨-, e⟩ | ⟨-, e⟩ <;> omega
    rcases cyc_uspF_fac hfa h1 h4 with e | ⟨e, -⟩ <;> rw [hA] at e <;> cases e

/-! ## Cycle data -/

/-- The data of a balanced cycle of label `cc` through all factors: the vertices `g i`, the edge
hypers `H i` (edge `i – i+1 mod m`), which are all the hypers. -/
structure CycData (fs : List Factor) (c : List SHyper) (m cc : Nat) (g : Nat → Nat)
    (H : Nat → SHyper) : Prop where
  three : 3 ≤ m
  lt : ∀ i < m, g i < fs.length
  inj : ∀ i < m, ∀ j < m, g i = g j → i = j
  surj : ∀ a < fs.length, ∃ i < m, g i = a
  gon : ∀ i < m, Gon2 (gaugeOf fs) (H i) (g i) (g ((i + 1) % m))
  cls : ∀ i < m, CycCls cc (fs.getD (g i) .G2) (fs.getD (g ((i + 1) % m)) .G2)
    (wAt (H i) (g i)) (wAt (H i) (g ((i + 1) % m))) (H i).half
  perm : c.Perm ((List.range m).map H)

theorem cyc_succ_inj {m i j : Nat} (hi : i < m) (hj : j < m) (e : (i + 1) % m = (j + 1) % m) :
    i = j := by
  rw [succ_mod hi, succ_mod hj] at e
  split at e <;> split at e <;> omega

/-- Rotation by one step. -/
theorem CycData.rot {fs : List Factor} {c : List SHyper} {m cc : Nat} {g : Nat → Nat}
    {H : Nat → SHyper} (D : CycData fs c m cc g H) :
    CycData fs c m cc (fun i => g ((i + 1) % m)) (fun i => H ((i + 1) % m)) := by
  have hm := D.three
  have lt' : ∀ i < m, (i + 1) % m < m := fun i _ => succ_mod_lt (by omega)
  refine ⟨hm, fun i hi => D.lt _ (lt' i hi), fun i hi j hj e => ?_, fun a ha => ?_,
    fun i hi => D.gon _ (lt' i hi), fun i hi => D.cls _ (lt' i hi), ?_⟩
  · exact cyc_succ_inj hi hj (D.inj _ (lt' i hi) _ (lt' j hj) e)
  · obtain ⟨i, hi, rfl⟩ := D.surj a ha
    have hp : prv m i < m := by unfold prv; split <;> omega
    exact ⟨prv m i, hp, show g ((prv m i + 1) % m) = g i by rw [succ_prv (by omega) hi]⟩
  · refine D.perm.trans ?_
    have e : (List.range m).map (fun i => H ((i + 1) % m)) =
        ((List.range m).map fun i => (i + 1) % m).map H := by rw [List.map_map]; rfl
    rw [e]
    refine (List.Perm.map H ?_).symm
    refine c7b_perm_of_nodup_mem ?_ List.nodup_range fun a => ?_
    · unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b ha hb hab e
      exact hab (cyc_succ_inj (List.mem_range.mp ha) (List.mem_range.mp hb) e)
    · simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact lt' i hi
      · intro ha
        have hp : prv m a < m := by unfold prv; split <;> omega
        exact ⟨prv m a, hp, succ_prv (by omega) ha⟩

/-! ## Realising a cycle skeleton -/

theorem cyc_flatMap_single (g : Nat → Nat) (n : Nat) (s : Skeleton)
    (hk : ∀ i < n, kindAt s i ≠ .so4) :
    (List.range n).flatMap (nodeFacs s g g) = (List.range n).map g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append,
      ih (fun i hi => hk i (by omega))]
    simp [nodeFacs, hk n (by omega)]

theorem cyc_flatMap_pair (E : Nat → Edge) (H : Nat → SHyper) :
    ∀ l : List Nat, ((l.map fun i => (E i, [H i])).flatMap Prod.snd) = l.map H
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.flatMap_cons, cyc_flatMap_pair E H l]; rfl

/-- **A content with cycle data realises every cycle skeleton with matching node kinds and edge
irreps.** -/
theorem cyc_realizes {fs : List Factor} {c : List SHyper} {m cc : Nat} {g : Nat → Nat}
    {H : Nat → SHyper} (D : CycData fs c m cc g H) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    {s : Skeleton} (E : Nat → Edge) (hlen : s.nodes.length = m)
    (hedges : s.edges = (List.range m).map E)
    (hEab : ∀ i < m, (E i).a = i ∧ (E i).b = (i + 1) % m)
    (hkind : ∀ i < m, kindAt s i ≠ .so4 ∧ KindOK (kindAt s i) (fs.getD (g i) .G2))
    (hres : ∀ i < m, (s.nodes.getD i dfltNode).residual = 0)
    (hhalf : ∀ i < m, (H i).half = (E i).half)
    (hra : ∀ i < m, ∃ ρ, roleOf (kindAt s i) (E i).ra = some ρ ∧
      ρ ∈ roles (fs.getD (g i) .G2) (wAt (H i) (g i)))
    (hrb : ∀ i < m, ∃ ρ, roleOf (kindAt s ((i + 1) % m)) (E i).rb = some ρ ∧
      ρ ∈ roles (fs.getD (g ((i + 1) % m)) .G2) (wAt (H i) (g ((i + 1) % m)))) :
    Realizes s fs c := by
  have hm := D.three
  have hmem : ∀ h ∈ c, h ∈ (List.range m).map H := fun h hh => D.perm.subset hh
  have hHc : ∀ i < m, H i ∈ c := fun i hi =>
    D.perm.symm.subset (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have nf : ∀ i < m, nodeFacs s g g i = [g i] := by
    intro i hi; unfold nodeFacs; rw [if_neg (hkind i hi).1]
  refine ⟨g, g, ?_, ?_, ?_, (List.range m).map fun i => (E i, [H i]), [], ?_, ?_, ?_, ?_, ?_⟩
  · unfold facList
    rw [hlen, cyc_flatMap_single g m s (fun i hi => (hkind i hi).1)]
    refine c7b_perm_of_nodup_mem ?_ List.nodup_range fun a => ?_
    · unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b ha hb hab e
      exact hab (D.inj _ (List.mem_range.mp ha) _ (List.mem_range.mp hb) e)
    · simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact D.lt i hi
      · intro ha; exact D.surj a ha
  · intro i hi a ha
    rw [hlen] at hi
    rw [nf i hi, List.mem_singleton] at ha
    subst ha; exact (hkind i hi).2
  · intro e he
    rw [hedges] at he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hi
    rw [hlen, (hEab i hi).1, (hEab i hi).2]
    exact ⟨hi, succ_mod_lt (by omega)⟩
  · rw [hedges, List.map_map]; rfl
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hi
    refine .inl ⟨H i, rfl, hhalf i hi, hv _ (hHc i hi), ?_⟩
    have hb : (i + 1) % m < m := succ_mod_lt (by omega)
    simp only
    rw [(hEab i hi).1, (hEab i hi).2, if_neg (hkind _ hb).1]
    exact ⟨D.gon i hi, hra i hi, hrb i hi⟩
  · rw [List.append_nil, cyc_flatMap_pair]; exact D.perm
  · intro h hh; simp at hh
  · intro i hi a _
    rw [hlen] at hi
    rw [hres i hi]
    simp [lsum]

/-! ## The three families -/

theorem cyc_roleOf_AF (n : Nat) : roleOf (.fac (.A n)) .F = some (.suF (n + 1)) := by
  rcases n with _ | _ | _ | _ | n <;> rfl

theorem cyc_roleOf_CF (n : Nat) : roleOf (.fac (.C n)) .F = some (.uspF n) := by
  rcases n with _ | _ | _ | n <;> rfl

theorem cyc_roleOf_DV (n : Nat) : roleOf (.fac (.D n)) .V = some (.soV (2 * n)) := by
  rcases n with _ | n <;> rfl

section Families
variable {fs : List Factor} {c : List SHyper} {m cc : Nat} {g : Nat → Nat} {H : Nat → SHyper}
  (D : CycData fs c m cc g H) (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
include D hfs hv

/-- **`SU(c)` loops.** -/
theorem cyc_suLoop (hcc : cc ≠ 4) (h0 : ∃ n, fs.getD (g 0) .G2 = .A n) : InCycle fs c := by
  have hm := D.three
  have adm : ∀ i < m, (fs.getD (g i) .G2).Adm := fun i hi => hfs _ (getD_mem (D.lt i hi))
  have nxlt : ∀ i < m, (i + 1) % m < m := fun i _ => succ_mod_lt (by omega)
  have allA : ∀ i < m, ∃ n, fs.getD (g i) .G2 = .A n := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      obtain ⟨n, e⟩ := ih (by omega)
      have := (cyc_cls_A (adm i (by omega)) (adm _ (nxlt i (by omega))) hcc
        (D.cls i (by omega)) e).2.2.2.1
      rw [Nat.mod_eq_of_lt hi] at this
      exact ⟨_, this⟩
  have SU := fun i (hi : i < m) => cyc_cls_A (adm i hi) (adm _ (nxlt i hi)) hcc (D.cls i hi)
    (allA i hi).choose_spec
  have hcc2 : 2 ≤ cc := (SU 0 (by omega)).2.1
  refine ⟨suLoop (cc - 1) m, .inl ⟨cc - 1, m, by omega, by omega, rfl⟩, ?_⟩
  have hK : ∀ i < m, kindAt (suLoop (cc - 1) m) i = .fac (.A (cc - 1)) := fun i hi => by
    rw [kindAt_eq, suLoop_node _ _ _ hi]
  have hR : roleOf (.fac (.A (cc - 1))) .F = some (.suF cc) := by
    rw [cyc_roleOf_AF, show cc - 1 + 1 = cc by omega]
  refine cyc_realizes D hv (fun i => ⟨i, (i + 1) % m, .F, .F, false⟩) (by simp [suLoop]) rfl
    (fun _ _ => ⟨rfl, rfl⟩) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => (SU i hi).1)
    (fun i hi => ?_) (fun i hi => ?_)
  · rw [hK i hi]
    exact ⟨by simp, by simp only [KindOK, budget]; exact ⟨by omega, .inl (SU i hi).2.2.1⟩⟩
  · unfold dfltNode; rw [suLoop_node _ _ _ hi]
  · rw [hK i hi]; exact ⟨_, hR, (SU i hi).2.2.2.2.1⟩
  · rw [hK _ (nxlt i hi)]; exact ⟨_, hR, (SU i hi).2.2.2.2.2⟩

/-- **`SO(c+2) – USp(c)` loops** (label `≠ 4`), the vertex `0` an `SO`. -/
theorem cyc_soUspLoop (hcc : cc ≠ 4) (he : cc % 2 = 0) (h6 : 6 ≤ cc)
    (h0 : fs.getD (g 0) .G2 = .D (cc / 2 + 1)) : InCycle fs c := by
  have hm := D.three
  have adm : ∀ i < m, (fs.getD (g i) .G2).Adm := fun i hi => hfs _ (getD_mem (D.lt i hi))
  have nxlt : ∀ i < m, (i + 1) % m < m := fun i _ => succ_mod_lt (by omega)
  have hn3 : 3 ≤ cc / 2 := by omega
  -- from an `SO` vertex
  have stS : ∀ i < m, fs.getD (g i) .G2 = .D (cc / 2 + 1) →
      (H i).half = true ∧ Role.soV (cc + 2) ∈ roles (fs.getD (g i) .G2) (wAt (H i) (g i)) ∧
      Role.uspF (cc / 2) ∈ roles (fs.getD (g ((i + 1) % m)) .G2) (wAt (H i) (g ((i + 1) % m))) ∧
      fs.getD (g ((i + 1) % m)) .G2 = .C (cc / 2) := by
    intro i hi hS
    rcases D.cls i hi with ⟨-, -, e, -⟩ | ⟨h1, -, h2, h3⟩ | ⟨-, -, h2, -⟩
    · rw [hS] at e; cases e
    · refine ⟨h1, h2, h3, ?_⟩
      rcases cyc_uspF_fac (adm _ (nxlt i hi)) h3 (by omega) with e | ⟨-, e⟩
      · exact e
      · omega
    · rcases cyc_uspF_fac (adm i hi) h2 (by omega) with e | ⟨e, -⟩ <;> rw [hS] at e <;> cases e
  -- from a `USp` vertex
  have stU : ∀ i < m, fs.getD (g i) .G2 = .C (cc / 2) →
      (H i).half = true ∧ Role.uspF (cc / 2) ∈ roles (fs.getD (g i) .G2) (wAt (H i) (g i)) ∧
      Role.soV (cc + 2) ∈ roles (fs.getD (g ((i + 1) % m)) .G2) (wAt (H i) (g ((i + 1) % m))) ∧
      fs.getD (g ((i + 1) % m)) .G2 = .D (cc / 2 + 1) := by
    intro i hi hU
    rcases D.cls i hi with ⟨-, -, e, -⟩ | ⟨-, -, h2, -⟩ | ⟨h1, -, h2, h3⟩
    · rw [hU] at e; cases e
    · rcases cyc_soV_fac (adm i hi) h2 he with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hU] at e <;> cases e
    · refine ⟨h1, h2, h3, ?_⟩
      rcases cyc_soV_fac (adm _ (nxlt i hi)) h3 he with ⟨e, -⟩ | ⟨-, e⟩
      · exact e
      · omega
  have typ : ∀ i < m, (i % 2 = 0 → fs.getD (g i) .G2 = .D (cc / 2 + 1)) ∧
      (i % 2 = 1 → fs.getD (g i) .G2 = .C (cc / 2)) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨fun _ => h0, fun h => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨i0, i1⟩ := ih (by omega)
      have hs : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt hi
      rcases Nat.mod_two_eq_zero_or_one i with p | p
      · have := (stS i (by omega) (i0 p)).2.2.2
        rw [hs] at this
        exact ⟨fun _ => by omega, fun _ => this⟩
      · have := (stU i (by omega) (i1 p)).2.2.2
        rw [hs] at this
        exact ⟨fun _ => this, fun _ => by omega⟩
  -- even length
  have hev : m % 2 = 0 := by
    refine Classical.byContradiction fun hodd => ?_
    have := (stS (m - 1) (by omega) ((typ (m - 1) (by omega)).1 (by omega))).2.2.2
    rw [show m - 1 + 1 = m by omega, Nat.mod_self, h0] at this
    cases this
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have hk : 2 ≤ k := by omega
  have hn2 : cc / 2 ≠ 2 := by omega
  refine ⟨soUspLoop (cc / 2) k, .inr (.inl ⟨cc / 2, k, by omega, by omega, rfl⟩), ?_⟩
  have hnode : soNode (cc / 2) = ⟨.fac (.D (cc / 2 + 1)), 2 * (cc / 2), 0⟩ := by
    simp [soNode, hn2]
  have hrep : soRep (cc / 2) = .V := by simp [soRep, hn2]
  have hK : ∀ i < 2 * k, kindAt (soUspLoop (cc / 2) k) i =
      if i % 2 = 0 then .fac (.D (cc / 2 + 1)) else .fac (.C (cc / 2)) := fun i hi => by
    rw [kindAt_eq, soUsp_node _ _ _ hi, hnode]; split <;> rfl
  have hpar : ∀ i, (i + 1) % (2 * k) % 2 = (i + 1) % 2 := fun i => parity_succ (by omega)
  have hSV : roleOf (.fac (.D (cc / 2 + 1))) .V = some (.soV (cc + 2)) := by
    rw [cyc_roleOf_DV, show 2 * (cc / 2 + 1) = cc + 2 by omega]
  refine cyc_realizes D hv (fun i => if i % 2 = 0 then ⟨i, (i + 1) % (2 * k), .V, .F, true⟩
      else ⟨i, (i + 1) % (2 * k), .F, .V, true⟩) (by simp [soUspLoop]) ?_
    (fun i hi => by (try simp only); split <;> exact ⟨rfl, rfl⟩) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · simp only [soUspLoop, if_neg (show k ≠ 1 by omega), hrep]
  · rw [hK i hi]
    refine ⟨by split <;> simp, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · rw [if_pos p, (typ i hi).1 p]; simp only [KindOK, budget]; exact ⟨by omega, by simp⟩
    · rw [if_neg (by omega), (typ i hi).2 p]; simp only [KindOK, budget]
      exact ⟨by omega, by simp⟩
  · unfold dfltNode; rw [soUsp_node _ _ _ hi, hnode]; split <;> rfl
  · rcases Nat.mod_two_eq_zero_or_one i with p | p
    · (try dsimp only); rw [if_pos p]; exact (stS i hi ((typ i hi).1 p)).1
    · (try dsimp only); rw [if_neg (by omega)]; exact (stU i hi ((typ i hi).2 p)).1
  · rw [hK i hi]
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · simp only [if_pos p]; exact ⟨_, hSV, (stS i hi ((typ i hi).1 p)).2.1⟩
    · simp only [if_neg (show ¬ i % 2 = 0 by omega)]
      exact ⟨_, cyc_roleOf_CF _, (stU i hi ((typ i hi).2 p)).2.1⟩
  · rw [hK _ (nxlt i hi), hpar]
    rcases Nat.mod_two_eq_zero_or_one i with p | p
    · simp only [if_pos p, if_neg (show ¬ (i + 1) % 2 = 0 by omega)]
      exact ⟨_, cyc_roleOf_CF _, (stS i hi ((typ i hi).1 p)).2.2.1⟩
    · simp only [if_neg (show ¬ i % 2 = 0 by omega), if_pos (show (i + 1) % 2 = 0 by omega)]
      exact ⟨_, hSV, (stU i hi ((typ i hi).2 p)).2.2.1⟩

/-- **Mixed label-`4` loops.** -/
theorem cyc_mixLoop (hcc : cc = 4) : InCycle fs c := by
  subst hcc
  have hm := D.three
  have adm : ∀ i < m, (fs.getD (g i) .G2).Adm := fun i hi => hfs _ (getD_mem (D.lt i hi))
  have nxlt : ∀ i < m, (i + 1) % m < m := fun i _ => succ_mod_lt (by omega)
  -- the classes at label `4`
  have A3 : ∀ {f : Factor} {w : List Nat}, f.Adm → Role.soV 6 ∈ roles f w → f = .A 3 := by
    intro f w hf h
    rcases cyc_soV_fac (cc := 4) hf h rfl with ⟨-, e⟩ | ⟨e, -⟩
    · omega
    · exact e
  have U4 : ∀ {f : Factor} {w : List Nat}, f.Adm → Role.uspF 2 ∈ roles f w →
      f = .C 2 ∨ f = .B 2 := by
    intro f w hf h
    rcases cyc_uspF_fac (cc := 4) hf h (by omega) with e | ⟨e, -⟩
    · exact .inl e
    · exact .inr e
  let w : List Bool := (List.range m).map fun i => decide (fs.getD (g i) .G2 = .A 3)
  have hwl : w.length = m := by simp [w]
  have hw : ∀ i < m, w.getD i true = decide (fs.getD (g i) .G2 = .A 3) := fun i hi => by
    simp [w, List.getD_eq_getElem?_getD, hi]
  -- each edge: SU–SU (true, true) or SO(6)–USp(4) with exactly one `SU(4)` end
  have cls4 : ∀ i < m,
      (w.getD i true = true ∧ w.getD ((i + 1) % m) true = true ∧ (H i).half = false ∧
        Role.suF 4 ∈ roles (fs.getD (g i) .G2) (wAt (H i) (g i)) ∧
        Role.suF 4 ∈ roles (fs.getD (g ((i + 1) % m)) .G2) (wAt (H i) (g ((i + 1) % m)))) ∨
      (w.getD i true = true ∧ w.getD ((i + 1) % m) true = false ∧ (H i).half = true ∧
        Role.soV 6 ∈ roles (fs.getD (g i) .G2) (wAt (H i) (g i)) ∧
        Role.uspF 2 ∈ roles (fs.getD (g ((i + 1) % m)) .G2) (wAt (H i) (g ((i + 1) % m))) ∧
        (fs.getD (g ((i + 1) % m)) .G2 = .C 2 ∨ fs.getD (g ((i + 1) % m)) .G2 = .B 2)) ∨
      (w.getD i true = false ∧ w.getD ((i + 1) % m) true = true ∧ (H i).half = true ∧
        Role.uspF 2 ∈ roles (fs.getD (g i) .G2) (wAt (H i) (g i)) ∧
        Role.soV 6 ∈ roles (fs.getD (g ((i + 1) % m)) .G2) (wAt (H i) (g ((i + 1) % m))) ∧
        (fs.getD (g i) .G2 = .C 2 ∨ fs.getD (g i) .G2 = .B 2)) := by
    intro i hi
    rw [hw i hi, hw _ (nxlt i hi)]
    rcases D.cls i hi with ⟨h1, -, ea, eb, ra, rb⟩ | ⟨h1, -, ra, rb⟩ | ⟨h1, -, ra, rb⟩
    · exact .inl ⟨by rw [ea]; decide, by rw [eb]; decide, h1, ra, rb⟩
    · have ea := A3 (adm i hi) ra
      have eb := U4 (adm _ (nxlt i hi)) rb
      refine .inr (.inl ⟨by rw [ea]; decide, ?_, h1, ra, rb, eb⟩)
      rcases eb with eb | eb <;> rw [eb] <;> decide
    · have eb := A3 (adm _ (nxlt i hi)) rb
      have ea := U4 (adm i hi) ra
      refine .inr (.inr ⟨?_, by rw [eb]; decide, h1, ra, rb, ea⟩)
      rcases ea with ea | ea <;> rw [ea] <;> decide
  have hok : MixOK w := by
    intro i hi
    rw [hwl] at hi ⊢
    rcases cls4 i hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact .inl h
    · exact .inl h
    · exact .inr h
  refine ⟨mixLoop w, .inr (.inr ⟨w, by omega, hok, rfl⟩), ?_⟩
  have hsp : ¬ (w.length = 2 ∧ w ≠ [true, true]) := fun h => by omega
  have hK : ∀ i < m, kindAt (mixLoop w) i =
      if w.getD i true then .fac (.A 3) else .fac (.C 2) := fun i hi => by
    rw [kindAt_eq, mix_node w i (by omega)]; split <;> rfl
  have mA : ∀ x y i j h, (mixEdge x y i j h).a = i := by
    intro x y i j h; cases x <;> cases y <;> rfl
  have mB : ∀ x y i j h, (mixEdge x y i j h).b = j := by
    intro x y i j h; cases x <;> cases y <;> rfl
  refine cyc_realizes D hv (fun i => mixEdge (w.getD i true) (w.getD ((i + 1) % m) true) i
      ((i + 1) % m) true) (by simp [mixLoop, w]) ?_ (fun i _ => ⟨mA .., mB ..⟩)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · simp only [mixLoop, hwl]; rw [if_neg (fun h => absurd h.1 (by omega))]
  · rw [hK i hi]
    refine ⟨by split <;> simp, ?_⟩
    rcases cls4 i hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -, -, -, -, e⟩
    · rw [if_pos h]; have := (of_decide_eq_true ((hw i hi).symm.trans h))
      rw [this]; simp only [KindOK, budget]; exact ⟨by omega, by simp⟩
    · rw [if_pos h]; have := (of_decide_eq_true ((hw i hi).symm.trans h))
      rw [this]; simp only [KindOK, budget]; exact ⟨by omega, by simp⟩
    · rw [if_neg (by rw [h]; decide)]; simp only [KindOK, budget]
      rcases e with e | e
      · exact ⟨by omega, .inl e⟩
      · exact ⟨by omega, .inr ⟨trivial, e⟩⟩
  · unfold dfltNode; rw [mix_node w i (by omega)]; split <;> rfl
  · rcases cls4 i hi with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;>
      simp only [h1, h2, h3, mixEdge]
  · rw [hK i hi]
    rcases cls4 i hi with ⟨h1, h2, -, r, -⟩ | ⟨h1, h2, -, r, -⟩ | ⟨h1, h2, -, r, -⟩ <;>
      simp only [h1, h2, mixEdge, if_true, Bool.false_eq_true, if_false]
    · exact ⟨_, cyc_roleOf_AF 3, r⟩
    · exact ⟨_, rfl, r⟩
    · exact ⟨_, cyc_roleOf_CF 2, r⟩
  · rw [hK _ (nxlt i hi)]
    rcases cls4 i hi with ⟨h1, h2, -, -, r⟩ | ⟨h1, h2, -, -, r, -⟩ | ⟨h1, h2, -, -, r, -⟩ <;>
      simp only [h1, h2, mixEdge, if_true, Bool.false_eq_true, if_false]
    · exact ⟨_, cyc_roleOf_AF 3, r⟩
    · exact ⟨_, cyc_roleOf_CF 2, r⟩
    · exact ⟨_, rfl, r⟩

/-- **Cycle data give a catalogue cycle.** -/
theorem cyc_inCycle : InCycle fs c := by
  have hm := D.three
  have adm : ∀ i < m, (fs.getD (g i) .G2).Adm := fun i hi => hfs _ (getD_mem (D.lt i hi))
  by_cases hcc : cc = 4
  · exact cyc_mixLoop D hfs hv hcc
  rcases D.cls 0 (by omega) with ⟨-, -, ea, -⟩ | ⟨-, he, h1, -⟩ | ⟨-, he, -, h2⟩
  · exact cyc_suLoop D hfs hv hcc ⟨_, ea⟩
  · rcases cyc_soV_fac (adm 0 (by omega)) h1 he with ⟨e, h6⟩ | ⟨-, e⟩
    · exact cyc_soUspLoop D hfs hv hcc he h6 e
    · exact absurd e hcc
  · rcases cyc_soV_fac (adm _ (succ_mod_lt (by omega))) h2 he with ⟨e, h6⟩ | ⟨-, e⟩
    · exact cyc_soUspLoop D.rot hfs hv hcc he h6 e
    · exact absurd e hcc

end Families

/-! ## From a plateau component of type `Ã` to cycle data -/

theorem cyc_nodup_of_erase {α : Type} [DecidableEq α] : ∀ {l : List α},
    (∀ x ∈ l, x ∉ l.erase x) → l.Nodup
  | [], _ => List.nodup_nil
  | y :: t, h => by
    have hy : y ∉ t := by have := h y (by simp); simpa using this
    refine List.nodup_cons.mpr ⟨hy, cyc_nodup_of_erase fun x hx hx' => ?_⟩
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    apply h x (List.mem_cons_of_mem _ hx)
    rw [List.erase_cons_tail (by simpa using Ne.symm hxy)]
    exact List.mem_cons_of_mem _ hx'

theorem cyc_three {l : List Nat} {a b d : Nat} (ha : a ∈ l) (hb : b ∈ l)
    (hd : d ∈ l) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : 3 ≤ l.length := by
  match l, ha, hb, hd with
  | _ :: _ :: _ :: _, _, _, _ => simp
  | [], ha, _, _ => simp at ha
  | [x], ha, hb, _ => simp at ha hb; omega
  | [x, y], ha, hb, hd => simp at ha hb hd; omega

theorem cyc_min (f : Nat → Nat) : ∀ (l : List Nat), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨x, hx, hmin⟩ := cyc_min f (b :: l) (by simp)
    by_cases h : f a ≤ f x
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans h (hmin y hy)
    · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact hmin y hy

theorem cyc_adj_pos {m i : Nat} (hi : i < m) : 1 ≤ (Quiver.cycle m).adj i ((i + 1) % m) := by
  unfold Quiver.Pattern.adj Quiver.cycle
  refine Nat.le_trans ?_ (c7b_le_lsum _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  simp

theorem cyc_perm_nodup {α : Type} [DecidableEq α] {l l' : List α} (hl : l.Nodup)
    (hl' : l'.Nodup) (h : ∀ a, a ∈ l ↔ a ∈ l') : l.Perm l' := by
  refine List.perm_iff_count.mpr fun a => ?_
  rw [hl.count, hl'.count]
  by_cases ha : a ∈ l
  · rw [if_pos ha, if_pos ((h a).mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha ((h a).mpr hb))]

open Classical in
/-- **The cycle bridge**: a plateau component of type `Ã` of a generic content is a catalogue
cycle. -/
theorem cycle_bridge_proof : CycleBridge := by
  intro fs c G x₁ hx₁ hpl m vs hm0 hlen hnd hmem hadj
  have hfs := G.adm
  have hv := G.valid
  have hc := G.conf
  obtain ⟨j₀, hj₀, k₀, hk₀, hjk, hA0, hA2, e0, e2⟩ := hpl
  have hq := content_cq_eff hfs hv hc
  obtain ⟨hall, hvt⟩ := hq.plateau_classification hj₀ hx₁ hk₀ hjk hA0 hA2 e0 e2
  -- the cycle
  let g : Nat → Nat := fun i => vs.getD i 0
  have gmem : ∀ i < m, g i ∈ vs := fun i hi => c7b_getD_mem (by omega)
  have ginj : ∀ i < m, ∀ j < m, g i = g j → i = j := fun i hi j hj e =>
    c7b_getD_inj hnd (by omega) (by omega) e
  have gpos : ∀ v ∈ vs, ∃ i < m, g i = v := fun v hv' => by
    obtain ⟨h1, h2⟩ := c7b_pos_spec hv'; exact ⟨_, by omega, h2⟩
  have reach : ∀ v ∈ vs, Quiver.Reach (effW fs c) x₁ v := fun v h => (hmem v).mp h
  have m3 : 3 ≤ m := by
    have := cyc_three ((hmem x₁).mpr (.refl _)) ((hmem j₀).mpr (.step (.refl _) hA0))
      ((hmem k₀).mpr (.step (.refl _) hA2))
      (fun e => by rw [← e, effW_loop] at hA0; omega)
      (fun e => by rw [← e, effW_loop] at hA2; omega) hjk
    omega
  have nxlt : ∀ i < m, (i + 1) % m < m := fun i _ => succ_mod_lt (by omega)
  have prlt : ∀ i < m, prv m i < m := fun i hi => by unfold prv; split <;> omega
  have nxpr : ∀ i < m, (i + 1) % m ≠ prv m i := by
    intro i hi; rw [succ_mod hi]; unfold prv; split <;> split <;> omega
  have adjpos : ∀ i < m, 0 < effW fs c (g i) (g ((i + 1) % m)) := by
    intro i hi; rw [hadj i _ hi (nxlt i hi)]; exact cyc_adj_pos hi
  have adjpos' : ∀ i < m, 0 < effW fs c (g i) (g (prv m i)) := by
    intro i hi
    have := adjpos _ (prlt i hi)
    rw [succ_prv (by omega) hi, effW_symm] at this
    exact this
  have glt : ∀ i < m, g i < fs.length := fun i hi => (effW_supp fs c _ _ (adjpos i hi)).1
  have ne12 : ∀ i < m, g ((i + 1) % m) ≠ g (prv m i) := fun i hi e =>
    nxpr i hi (ginj _ (nxlt i hi) _ (prlt i hi) e)
  -- constant label
  have lab : ∀ i < m, Yc fs c (g i) = Yc fs c x₁ := by
    obtain ⟨v, hvv, hmin⟩ := cyc_min (Yc fs c) vs (by
      intro e; rw [e] at hlen; simp at hlen; omega)
    have hge : Yc fs c x₁ ≤ Yc fs c v := by
      refine Nat.le_of_not_lt fun hlt => ?_
      obtain ⟨i, hi, rfl⟩ := gpos v hvv
      rcases hvt _ (reach _ hvv) with hT | ⟨p, -, -, -, hoth⟩ | hE
      · exact absurd hT.1 (by omega)
      · by_cases e : g ((i + 1) % m) = p
        · have hne : g (prv m i) ≠ p := fun e' => ne12 i hi (e.trans e'.symm)
          have := hoth _ (glt _ (prlt i hi)) (adjpos' i hi) hne
          have := hmin _ (gmem _ (prlt i hi)); omega
        · have := hoth _ (glt _ (nxlt i hi)) (adjpos i hi) e
          have := hmin _ (gmem _ (nxlt i hi)); omega
      · exact absurd hE.1 (by omega)
    intro i hi
    have := hmin _ (gmem i hi)
    have := hall _ (reach _ (gmem i hi))
    omega
  -- every vertex is a trunk vertex of the 2-gon graph
  have ew1 : ∀ i < m, 0 < edgeW fs c (g i) (g ((i + 1) % m)) := fun i hi =>
    edgeW_of_eff hfs hv hc (adjpos i hi) (by rw [lab i hi, lab _ (nxlt i hi)])
  have ew2 : ∀ i < m, 0 < edgeW fs c (g i) (g (prv m i)) := fun i hi =>
    edgeW_of_eff hfs hv hc (adjpos' i hi) (by rw [lab i hi, lab _ (prlt i hi)])
  have tight := fun i (hi : i < m) => trunk_tight hfs hv hc (glt i hi) (glt _ (nxlt i hi))
    (glt _ (prlt i hi)) (ne12 i hi) (ew1 i hi) (ew2 i hi)
    (by rw [lab i hi, lab _ (nxlt i hi)]) (by rw [lab i hi, lab _ (prlt i hi)])
  -- every factor is on the cycle (no `q` legs of 3-gons)
  have hq₁ := c7b_reach_notQ hfs hv hc ⟨j₀, hA0⟩ (.refl x₁)
  have notQ : ∀ a < fs.length, ¬ c7b_IsQ fs c a := by
    rintro a - ⟨h, hh, p, u, t⟩
    have hp := c7b_P_notQ hfs hv hc hh t
    have rp := c7b_conn hfs hv hc G.noTri G.conn hx₁ hq₁.2 t.lt.1 hp
    have ru : Quiver.Reach (effW fs c) x₁ u := .step rp (c7b_effW_t3 hh t).1
    obtain ⟨i, hi, ei⟩ := gpos p ((hmem p).mpr rp)
    obtain ⟨i', hi', ei'⟩ := gpos u ((hmem u).mpr ru)
    have htri : 0 < triW fs c p u := by
      unfold triW
      refine Nat.lt_of_lt_of_le ?_ (c7b_le_lsum _ hh)
      rw [if_pos (.inl ⟨a, t⟩)]; omega
    exact triW_lab hfs hv hc htri (by rw [← ei, ← ei', lab i hi, lab i' hi'])
  have surj : ∀ a < fs.length, ∃ i < m, g i = a := fun a ha =>
    gpos a ((hmem a).mpr (c7b_conn hfs hv hc G.noTri G.conn hx₁ hq₁.2 ha (notQ a ha)))
  -- the edge hypers
  have exH : ∀ i, ∃ h : SHyper, i < m → h ∈ c ∧ Gon2 (gaugeOf fs) h (g i) (g ((i + 1) % m)) := by
    intro i
    by_cases hi : i < m
    · obtain ⟨h, hh, gh⟩ := edgeW_pos (ew1 i hi); exact ⟨h, fun _ => ⟨hh, gh⟩⟩
    · exact ⟨⟨[], false⟩, fun h => absurd h hi⟩
  let H : Nat → SHyper := fun i => Classical.choose (exH i)
  have hH : ∀ i < m, H i ∈ c ∧ Gon2 (gaugeOf fs) (H i) (g i) (g ((i + 1) % m)) :=
    fun i hi => Classical.choose_spec (exH i) hi
  have uniq : ∀ i < m, ∀ h ∈ c, Gon2 (gaugeOf fs) h (g i) (g ((i + 1) % m)) → h = H i := by
    intro i hi h hh gh
    refine Classical.byContradiction fun hne => ?_
    have e1 := (tight i hi).1
    rw [edgeW_eq] at e1
    have := lsum_two hh (hH i hi).1 hne (fun h =>
      if Gon2 (gaugeOf fs) h (g i) (g ((i + 1) % m)) then ew (gaugeOf fs) h else 0)
    simp only [if_pos gh, if_pos (hH i hi).2] at this
    have := ew_pos (fs := fs) h
    have := ew_pos (fs := fs) (H i)
    omega
  have cover : ∀ h ∈ c, ∃ i < m, h = H i := by
    intro h hh
    obtain ⟨a, ha, hnt⟩ := (hv h hh).2.2.1
    rw [len_gaugeOf] at ha
    obtain ⟨i, hi, rfl⟩ := surj a ha
    rcases ((tight i hi).2.2.2 h hh hnt).1 with gh | gh
    · exact ⟨i, hi, uniq i hi h hh gh⟩
    · refine ⟨prv m i, prlt i hi, uniq _ (prlt i hi) h hh ?_⟩
      rw [succ_prv (by omega) hi]; exact gh.symm
  have cnd : c.Nodup := by
    refine cyc_nodup_of_erase fun h hh hh' => ?_
    obtain ⟨i, hi, rfl⟩ := cover h hh
    have e1 := (tight i hi).1
    rw [edgeW_eq, lsum_erase hh] at e1
    have := c7b_le_lsum (fun h =>
      if Gon2 (gaugeOf fs) h (g i) (g ((i + 1) % m)) then ew (gaugeOf fs) h else 0) hh'
    simp only [if_pos (hH i hi).2] at e1 this
    have := ew_pos (fs := fs) (H i)
    omega
  have Hinj : ∀ i < m, ∀ j < m, H i = H j → i = j := by
    intro i hi j hj e
    have gi := (hH i hi).2
    have gj := (hH j hj).2
    rw [e] at gi
    have mem2 : ∀ x, x < fs.length → ¬ TrivAt (gaugeOf fs) (H j) x →
        x = g j ∨ x = g ((j + 1) % m) := fun x hx hnt => Classical.byContradiction fun hn =>
      hnt (gj.2.2.2.2.2 x (by rw [len_gaugeOf]; exact hx) (fun e => hn (.inl e))
        (fun e => hn (.inr e)))
    have hji := ginj
    rcases mem2 _ (glt i hi) gi.2.2.2.1 with a1 | a1 <;>
      rcases mem2 _ (glt _ (nxlt i hi)) gi.2.2.2.2.1 with a2 | a2
    · exact ginj _ hi _ hj a1
    · exact ginj _ hi _ hj a1
    · have b1 := ginj _ hi _ (nxlt j hj) a1
      have b2 := ginj _ (nxlt i hi) _ hj a2
      rw [succ_mod hj] at b1; rw [succ_mod hi] at b2
      split at b1 <;> split at b2 <;> omega
    · exact cyc_succ_inj hi hj (ginj _ (nxlt i hi) _ (nxlt j hj) a2)
  have perm : c.Perm ((List.range m).map H) := by
    refine cyc_perm_nodup cnd ?_ fun h => ⟨fun hh => ?_, fun hm' => ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b ha hb hab e
      exact hab (Hinj _ (List.mem_range.mp ha) _ (List.mem_range.mp hb) e)
    · obtain ⟨i, hi, rfl⟩ := cover h hh
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm'
      exact (hH i (List.mem_range.mp hi)).1
  -- the typed edges
  have cls : ∀ i < m, CycCls (Yc fs c x₁) (fs.getD (g i) .G2) (fs.getD (g ((i + 1) % m)) .G2)
      (wAt (H i) (g i)) (wAt (H i) (g ((i + 1) % m))) (H i).half := by
    intro i hi
    have i' := nxlt i hi
    obtain ⟨ra, hra, rb, hrb, t⟩ := trunk_edge_types hfs hv hc (glt i hi) (glt _ i')
      (glt _ (prlt i hi)) (ne12 i hi) (ew1 i hi) (ew2 i hi)
      (by rw [lab i hi, lab _ i']) (by rw [lab i hi, lab _ (prlt i hi)]) (hH i hi).1 (hH i hi).2
    obtain ⟨rb', hrb', ra', hra', t'⟩ := trunk_edge_types hfs hv hc (glt _ i') (glt _ (nxlt _ i'))
      (glt _ (prlt _ i')) (ne12 _ i') (ew1 _ i') (ew2 _ i')
      (by rw [lab _ i', lab _ (nxlt _ i')]) (by rw [lab _ i', lab _ (prlt _ i')]) (hH i hi).1
      (hH i hi).2.symm
    rw [lab i hi] at t
    rw [lab _ i'] at t'
    exact cyc_cls (hfs _ (getD_mem (glt i hi))) (hfs _ (getD_mem (glt _ i'))) hra hrb hra' hrb'
      t t'
  exact cyc_inCycle ⟨m3, glt, ginj, surj, fun i hi => (hH i hi).2, cls, perm⟩ hfs hv

end Catalogue
end N2
