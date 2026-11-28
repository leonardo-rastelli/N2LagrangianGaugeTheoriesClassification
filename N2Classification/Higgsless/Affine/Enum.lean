import N2Classification.Higgsless.Cover.NhCount
import N2Classification.Higgsless.Cover.ADEEtilde

/-!
# A verified search for typed tree skeleta on a fixed tree (`aff_`)

A **search specification** `AffSpec` fixes a tree on `m` vertices (edge list `E`), a growth order
`ord` (vertex `ord[k]` is attached by edge `pe[k]` to the earlier vertex `par[k]`, `k ≥ 1`), the
incident edges `adj[a]` of every vertex, and label bounds `bnd[a]`.

`affRun sp` assigns to the vertices, in this order, a node kind of label `≤ bnd` (`aff_kinds`) and
to the new edge a pair of irreps (`aff_reps`), keeping only valid half edges (`aff_eok`) whose
costs fit in the budgets (the partial load of the parent plus the new cost, and the new cost at
the new vertex).

**`aff_run_complete`**: every *true configuration* `x` (kinds `xk`, irreps `xr`) satisfying these
conditions with its full loads is found: `affProj sp sp.m x ∈ affRun sp`.

Everything is first order and evaluated by `decide +kernel` (no `native_decide`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## Labels, kinds, irreps -/

/-- The clean label of a kind (`SO(N)`: `N − 2`, `USp(2n)`: `2n`, `SU(2)`: `2`, `SU(4)`: `4`,
`G₂`: `4`, `so4`: `2`). -/
def aff_lab : Kind → Nat
  | .fac (.A n) => n + 1
  | .fac (.B n) => 2 * n - 1
  | .fac (.C n) => 2 * n
  | .fac (.D n) => 2 * n - 2
  | .fac .G2 => 4
  | .so4 => 2
  | _ => 0

/-- Candidate kinds of label `≤ B`. -/
def aff_kinds (B : Nat) : List Kind :=
  (([.fac (.A 1), .fac (.A 3), .fac .G2, .so4] : List Kind) ++
    (List.range (B + 2)).flatMap (fun n =>
      (if 2 ≤ n then [Kind.fac (.B n), Kind.fac (.C n)] else []) ++
      (if 4 ≤ n then [Kind.fac (.D n)] else []))).filter (fun k => aff_lab k ≤ B)

/-- Candidate irreps at a node of kind `k` (orthosymplectic roles; `V` at `so4`). -/
def aff_reps : Kind → List Rep
  | .fac (.A 1) => [.F, .adj]
  | .fac (.A 3) => [.L2]
  | .fac (.B 3) => [.V, .S]
  | .fac (.B _) => [.V]
  | .fac (.C 2) => [.F, .L2]
  | .fac (.C _) => [.F]
  | .fac (.D _) => [.V]
  | .fac .G2 => [.seven]
  | .so4 => [.V]
  | _ => []

def aff_isC2 : Kind → Bool
  | .fac (.C 2) => true
  | _ => false

def aff_isSo4 : Kind → Bool
  | .so4 => true
  | _ => false

/-- The `½(4,2,2)` edge `USp(4) → so4`. -/
def aff_s4 (ku : Kind) (ru : Rep) (kv : Kind) (rv : Rep) : Bool :=
  aff_isC2 ku && ru == .F && aff_isSo4 kv && rv == .V

/-- A half edge with orthosymplectic roles of opposite types. -/
def aff_role (ku : Kind) (ru : Rep) (kv : Kind) (rv : Rep) : Bool :=
  match roleOf ku ru, roleOf kv rv with
  | some ρ, some σ => (ade_SD ρ).isSome && (ade_SD σ).isSome && (roleSO ρ != roleSO σ)
  | _, _ => false

/-- A valid half edge between `(ku, ru)` and `(kv, rv)`. -/
def aff_eok (ku : Kind) (ru : Rep) (kv : Kind) (rv : Rep) : Bool :=
  aff_s4 ku ru kv rv || aff_s4 kv rv ku ru || aff_role ku ru kv rv

/-! ## Specifications and partial configurations -/

structure AffSpec where
  m : Nat
  E : List (Nat × Nat)
  ord : List Nat
  pe : List Nat
  par : List Nat
  adj : List (List Nat)
  bnd : List Nat

structure AffSt where
  ks : Nat → Option Kind
  rs : Nat → Option (Rep × Rep)

def AffSt.setK (st : AffSt) (v : Nat) (k : Kind) : AffSt :=
  ⟨fun a => if a = v then some k else st.ks a, st.rs⟩

def AffSt.setR (st : AffSt) (e : Nat) (r : Rep × Rep) : AffSt :=
  ⟨st.ks, fun e' => if e' = e then some r else st.rs e'⟩

def AffSt.empty : AffSt := ⟨fun _ => none, fun _ => none⟩

section
variable (sp : AffSpec)

def AffSpec.eE (e : Nat) : Nat × Nat := sp.E.getD e (0, 0)

/-- Cost of edge `e` at its end `a` (`0` if not assigned). -/
def aff_ca (st : AffSt) (e a : Nat) : Nat :=
  match st.ks (sp.eE e).1, st.ks (sp.eE e).2, st.rs e with
  | some ku, some kv, some r =>
    if (sp.eE e).1 = a then ell ku r.1 * dim kv r.2 else ell kv r.2 * dim ku r.1
  | _, _, _ => 0

/-- The (partial) load at `a`. -/
def aff_pl (st : AffSt) (a : Nat) : Nat := lsum ((sp.adj.getD a []).map fun e => aff_ca sp st e a)

/-- Orientation of the irreps `(at v, at p)` of edge `e` along `eE e`. -/
def aff_or (e v : Nat) (rv rp : Rep) : Rep × Rep := if (sp.eE e).2 = v then (rp, rv) else (rv, rp)

def aff_ok (e v : Nat) (kv : Kind) (rv : Rep) (kp : Kind) (rp : Rep) (lp : Nat) : Bool :=
  decide (lp + ell kp rp * dim kv rv ≤ budget kp) && decide (ell kv rv * dim kp rp ≤ budget kv) &&
    (if (sp.eE e).2 = v then aff_eok kp rp kv rv else aff_eok kv rv kp rp)

def affStep (k : Nat) (st : AffSt) : List AffSt :=
  let v := sp.ord.getD k 0
  let cands := aff_kinds (sp.bnd.getD v 0)
  if k = 0 then cands.map fun K => st.setK v K
  else
    let e := sp.pe.getD k 0
    let p := sp.par.getD k 0
    match st.ks p with
    | none => []
    | some kp =>
      let lp := aff_pl sp st p
      (aff_reps kp).flatMap fun rp =>
        (aff_kinds (min (sp.bnd.getD v 0) ((budget kp - lp) / ell kp rp))).flatMap fun K =>
          (aff_reps K).filterMap fun r =>
            if aff_ok sp e v K r kp rp lp then some ((st.setK v K).setR e (aff_or sp e v r rp))
            else none

def affRunN : Nat → List AffSt
  | 0 => [AffSt.empty]
  | k + 1 => (affRunN k).flatMap (affStep sp k)

def affRun : List AffSt := affRunN sp sp.m

/-! ## Completeness -/

/-- The projection of a true configuration on the first `k` vertices of the order. -/
def affProj (k : Nat) (xk : Nat → Kind) (xr : Nat → Rep × Rep) : AffSt :=
  ⟨fun a => if a ∈ sp.ord.take k then some (xk a) else none,
   fun e => if e ∈ (sp.pe.take k).drop 1 then some (xr e) else none⟩

/-- The full cost of edge `e` at `a`. -/
def aff_fc (xk : Nat → Kind) (xr : Nat → Rep × Rep) (e a : Nat) : Nat :=
  if (sp.eE e).1 = a then ell (xk (sp.eE e).1) (xr e).1 * dim (xk (sp.eE e).2) (xr e).2
  else ell (xk (sp.eE e).2) (xr e).2 * dim (xk (sp.eE e).1) (xr e).1

/-- The full load at `a`. -/
def aff_fl (xk : Nat → Kind) (xr : Nat → Rep × Rep) (a : Nat) : Nat :=
  lsum ((sp.adj.getD a []).map fun e => aff_fc sp xk xr e a)

/-- The specification is a growth order of the tree (decidable). -/
def AffSpec.okB : Bool :=
  sp.ord.length == sp.m && sp.pe.length == sp.m && sp.par.length == sp.m &&
  (List.range sp.m).all (fun k => !(sp.ord.take k).contains (sp.ord.getD k 0)) &&
  (List.range sp.m).all (fun k => k == 0 ||
    ((sp.ord.take k).contains (sp.par.getD k 0) &&
     !((sp.pe.take k).drop 1).contains (sp.pe.getD k 0) &&
     (sp.eE (sp.pe.getD k 0) == (sp.par.getD k 0, sp.ord.getD k 0) ||
      sp.eE (sp.pe.getD k 0) == (sp.ord.getD k 0, sp.par.getD k 0)) &&
     (sp.adj.getD (sp.par.getD k 0) []).contains (sp.pe.getD k 0) &&
     (sp.adj.getD (sp.ord.getD k 0) []).contains (sp.pe.getD k 0))) &&
  (List.range sp.m).all (fun a => (sp.adj.getD a []).Nodup) &&
  (List.range sp.m).all (fun a => (sp.adj.getD a []).all fun e =>
    (sp.eE e).1 == a || (sp.eE e).2 == a)

end

theorem aff_lsum_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → lsum (l.map f) ≤ lsum (l.map g)
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, lsum]
    have := h x (by simp); have := aff_lsum_le f g l (fun y hy => h y (by simp [hy])); omega

/-- Partial sum with one term replaced. -/
theorem aff_lsum_le_ins {α : Type} [DecidableEq α] (f g : α → Nat) (c : Nat) (y : α) :
    ∀ (l : List α), l.Nodup → y ∈ l → (∀ x ∈ l, x ≠ y → f x ≤ g x) → f y = 0 → c ≤ g y →
      lsum (l.map f) + c ≤ lsum (l.map g)
  | [], _, h, _, _, _ => by simp at h
  | x :: l, hnd, hy, h, h0, hc => by
    simp only [List.map_cons, lsum]
    have hx : x ∉ l := (List.nodup_cons.mp hnd).1
    by_cases e : x = y
    · subst e
      have := aff_lsum_le f g l (fun z hz => h z (by simp [hz]) (fun e => hx (e ▸ hz)))
      omega
    · have hyl : y ∈ l := by simp at hy; rcases hy with hy | hy; exact absurd hy.symm e; exact hy
      have := aff_lsum_le_ins f g c y l (List.nodup_cons.mp hnd).2 hyl
        (fun z hz => h z (by simp [hz])) h0 hc
      have := h x (by simp) e
      omega

section
variable (sp : AffSpec)

theorem AffSpec.ok_of (h : sp.okB = true) :
    sp.ord.length = sp.m ∧ sp.pe.length = sp.m ∧ sp.par.length = sp.m ∧
    (∀ k < sp.m, sp.ord.getD k 0 ∉ sp.ord.take k) ∧
    (∀ k < sp.m, k ≠ 0 →
      sp.par.getD k 0 ∈ sp.ord.take k ∧ sp.pe.getD k 0 ∉ (sp.pe.take k).drop 1 ∧
      (sp.eE (sp.pe.getD k 0) = (sp.par.getD k 0, sp.ord.getD k 0) ∨
       sp.eE (sp.pe.getD k 0) = (sp.ord.getD k 0, sp.par.getD k 0)) ∧
      sp.pe.getD k 0 ∈ sp.adj.getD (sp.par.getD k 0) [] ∧
      sp.pe.getD k 0 ∈ sp.adj.getD (sp.ord.getD k 0) []) ∧
    (∀ a < sp.m, (sp.adj.getD a []).Nodup) ∧
    (∀ a < sp.m, ∀ e ∈ sp.adj.getD a [], (sp.eE e).1 = a ∨ (sp.eE e).2 = a) := by
  unfold AffSpec.okB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  refine ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, fun k hk hk0 => ?_,
    h.1.2, h.2⟩
  rcases h.1.1.2 k hk with h' | h'
  · exact absurd h' hk0
  · exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

theorem aff_take_succ {α : Type} (l : List α) (d : α) {k : Nat} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]; rfl

theorem aff_kinds_mem {K : Kind} {B : Nat} (h : K ∈ aff_kinds B) :
    aff_lab K ≤ B ∧ (K = .fac (.A 1) ∨ K = .fac (.A 3) ∨ K = .fac .G2 ∨ K = .so4 ∨
      (∃ n, 2 ≤ n ∧ (K = .fac (.B n) ∨ K = .fac (.C n))) ∨ (∃ n, 4 ≤ n ∧ K = .fac (.D n))) := by
  unfold aff_kinds at h
  simp only [List.mem_filter, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq, List.not_mem_nil, or_false] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h2, ?_⟩
  rcases h1 with (h | h | h | h) | ⟨n, -, hn⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases hn with hn | hn
    · split at hn
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, by omega, hn⟩))))
      · simp at hn
    · split at hn
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, by omega, hn⟩))))
      · simp at hn

theorem aff_kinds_of {K : Kind} {B : Nat} (hB : aff_lab K ≤ B)
    (hK : K = .fac (.A 1) ∨ K = .fac (.A 3) ∨ K = .fac .G2 ∨ K = .so4 ∨
      (∃ n, 2 ≤ n ∧ (K = .fac (.B n) ∨ K = .fac (.C n))) ∨ (∃ n, 4 ≤ n ∧ K = .fac (.D n))) :
    K ∈ aff_kinds B := by
  unfold aff_kinds
  simp only [List.mem_filter, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range,
    decide_eq_true_eq, List.not_mem_nil, or_false]
  refine ⟨?_, hB⟩
  rcases hK with h | h | h | h | ⟨n, hn, h | h⟩ | ⟨n, hn, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · subst h; simp only [aff_lab] at hB
    exact Or.inr ⟨n, by omega, Or.inl (by rw [if_pos hn]; simp)⟩
  · subst h; simp only [aff_lab] at hB
    exact Or.inr ⟨n, by omega, Or.inl (by rw [if_pos hn]; simp)⟩
  · subst h; simp only [aff_lab] at hB
    exact Or.inr ⟨n, by omega, Or.inr (by rw [if_pos hn]; simp)⟩

theorem aff_kinds_mono {K : Kind} {B B' : Nat} (h : K ∈ aff_kinds B) (hB : aff_lab K ≤ B') :
    K ∈ aff_kinds B' := aff_kinds_of hB (aff_kinds_mem h).2

theorem aff_lab_le_dim {K : Kind} {r : Rep} (h : r ∈ aff_reps K) : aff_lab K ≤ dim K r := by
  unfold aff_reps at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    (try rcases h with rfl | rfl) <;> (try subst h) <;> simp [aff_lab, dim] <;> omega

/-- **Completeness of the search.** -/
theorem aff_run_complete (hsp : sp.okB = true) (xk : Nat → Kind) (xr : Nat → Rep × Rep)
    (hK : ∀ k < sp.m, xk (sp.ord.getD k 0) ∈ aff_kinds (sp.bnd.getD (sp.ord.getD k 0) 0))
    (hE : ∀ k < sp.m, k ≠ 0 →
      let e := sp.pe.getD k 0; let v := sp.ord.getD k 0; let p := sp.par.getD k 0
      let rv := if (sp.eE e).2 = v then (xr e).2 else (xr e).1
      let rp := if (sp.eE e).2 = v then (xr e).1 else (xr e).2
      rv ∈ aff_reps (xk v) ∧ rp ∈ aff_reps (xk p) ∧
      (if (sp.eE e).2 = v then aff_eok (xk p) rp (xk v) rv else aff_eok (xk v) rv (xk p) rp) = true)
    (hL : ∀ a < sp.m, aff_fl sp xk xr a ≤ budget (xk a))
    (hord : ∀ a ∈ sp.ord, a < sp.m) :
    ∀ k ≤ sp.m, affProj sp k xk xr ∈ affRunN sp k := by
  obtain ⟨l1, l2, l3, hnew, hpar, hnd, hinc⟩ := sp.ok_of hsp
  intro k
  induction k with
  | zero =>
    intro _
    simp only [affRunN, List.mem_singleton]
    unfold affProj AffSt.empty
    simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    simp only [affRunN, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    have hko : k < sp.ord.length := by omega
    have htk := aff_take_succ sp.ord 0 hko
    have hkK := hK k (by omega)
    have hvm : sp.ord.getD k 0 < sp.m := hord _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hko]; exact List.getElem_mem _)
    have hnk := hnew k (by omega)
    unfold affStep
    generalize hvd : sp.ord.getD k 0 = v at htk hkK hvm hnk ⊢
    by_cases hk0 : k = 0
    · subst hk0
      simp only [if_true, List.mem_map]
      refine ⟨_, hkK, ?_⟩
      unfold affProj AffSt.setK
      simp only [AffSt.mk.injEq]
      constructor
      · funext a
        rw [htk]
        by_cases h : a = v
        · subst h; simp
        · simp [h]
      · funext e; simp
    · rw [if_neg hk0]
      have hP := hpar k (by omega) hk0
      have hEk := hE k (by omega) hk0
      have hkp : k < sp.pe.length := by omega
      have hpk1 : (sp.pe.take (k + 1)).drop 1 = (sp.pe.take k).drop 1 ++ [sp.pe.getD k 0] := by
        rw [aff_take_succ sp.pe 0 hkp, List.drop_append_of_le_length (by simp; omega)]
      have hpm : ∀ p, p ∈ sp.ord.take k → p < sp.m := fun p hp => hord _ (List.mem_of_mem_take hp)
      dsimp only at hEk
      rw [hvd] at hP hEk
      generalize sp.par.getD k 0 = p at hP hEk ⊢
      generalize sp.pe.getD k 0 = e at hP hEk hpk1 ⊢
      obtain ⟨hp, hpe, hends, hadj, hadjv⟩ := hP
      obtain ⟨r1, r2, r3⟩ := hEk
      have hpk : (affProj sp k xk xr).ks p = some (xk p) := by
        simp only [affProj, if_pos hp]
      have hpm' := hpm p hp
      have hv : v ≠ p := fun h => hnk (h ▸ hp)
      generalize hrv : (if (sp.eE e).2 = v then (xr e).2 else (xr e).1) = rv at r1 r2 r3
      generalize hrp : (if (sp.eE e).2 = v then (xr e).1 else (xr e).2) = rp at r1 r2 r3
      have hc : aff_fc sp xk xr e p = ell (xk p) rp * dim (xk v) rv ∧
          aff_fc sp xk xr e v = ell (xk v) rv * dim (xk p) rp := by
        unfold aff_fc; rw [← hrv, ← hrp]
        rcases hends with h | h <;> rw [h] <;> simp [hv, Ne.symm hv]
      have hload : aff_pl sp (affProj sp k xk xr) p + ell (xk p) rp * dim (xk v) rv ≤
          aff_fl sp xk xr p := by
        unfold aff_pl aff_fl
        apply aff_lsum_le_ins _ _ _ e _ (hnd _ hpm') hadj
        · intro e' _ _
          unfold aff_ca aff_fc affProj
          dsimp only
          split
          · rename_i ku kv r h1 h2 h3
            by_cases ha : (sp.eE e').1 ∈ sp.ord.take k <;> simp only [ha, if_true, if_false,
              reduceCtorEq, Option.some.injEq] at h1
            by_cases hb : (sp.eE e').2 ∈ sp.ord.take k <;> simp only [hb, if_true, if_false,
              reduceCtorEq, Option.some.injEq] at h2
            by_cases hc : e' ∈ (sp.pe.take k).drop 1 <;> simp only [hc, if_true, if_false,
              reduceCtorEq, Option.some.injEq] at h3
            subst h1 h2 h3
            exact Nat.le_refl _
          · exact Nat.zero_le _
        · unfold aff_ca affProj
          dsimp only
          split
          · rename_i h1 h2 h3
            simp only [hpe, if_false, reduceCtorEq] at h3
          · rfl
        · rw [hc.1]; exact Nat.le_refl _
      have hloadv : ell (xk v) rv * dim (xk p) rp ≤ aff_fl sp xk xr v := by
        unfold aff_fl
        rw [← hc.2]
        exact le_lsum_map (f := fun e => aff_fc sp xk xr e v) hadjv
      have hok : aff_ok sp e v (xk v) rv (xk p) rp (aff_pl sp (affProj sp k xk xr) p) = true := by
        unfold aff_ok
        simp only [r3, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_trans hload (hL _ hpm'), Nat.le_trans hloadv (hL _ hvm)⟩
      simp only [hpk, List.mem_flatMap, List.mem_filterMap]
      refine ⟨_, r2, _, ?_, _, r1, ?_⟩
      rotate_left
      rw [if_pos hok]
      congr 1
      unfold affProj AffSt.setK AffSt.setR
      simp only [AffSt.mk.injEq]
      constructor
      · funext a
        rw [htk]
        by_cases h : a = v
        · subst h; simp
        · simp [h]
      · funext e'
        rw [hpk1]
        by_cases h : e' = e
        · subst h
          simp only [if_true, List.mem_append, List.mem_singleton, or_true, Option.some.injEq]
          unfold aff_or; rw [← hrv, ← hrp]
          split <;> rfl
        · simp [h]
      · apply aff_kinds_mono hkK
        refine Nat.le_min.mpr ⟨(aff_kinds_mem hkK).1, ?_⟩
        have hpos : 0 < ell (xk p) rp := by unfold ell; split <;> omega
        refine Nat.le_trans (aff_lab_le_dim r1) ((Nat.le_div_iff_mul_le hpos).mpr ?_)
        have := Nat.le_trans hload (hL _ hpm')
        rw [Nat.mul_comm]; omega
end

end N2.HU
