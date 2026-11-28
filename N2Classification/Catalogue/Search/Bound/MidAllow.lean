import N2Classification.Catalogue.Search.Bound.MidRel

/-!
# Root labels `15 … 42`: the allowed classes of the children of a non-ADE root

A relevant child summary has a class `c ∈ 1 … 10` (`A(c)`, or `D` for `c = 10`) fixing `(D, D')`
(`cDP c`) and bounding `a = M − y ≤ amax M t c` (the invariant). A non-ADE root with `3` or `4`
children gives a sorted class tuple `tp` with `ddOf < 0` and `(|tp| − 2)·M ≤ ∑ amax`
(`feasB`). The kernel check `bnd_allow_ok` shows that every class of such a tuple is in
`allowTab M t`, so the root filter `bnd_fltS` keeps every child (`bnd_mid_allow`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

def cDP (c : Nat) : Int × Int := if c = 10 then (4, 4) else ((c : Int) + 1, c)

def epsT (t c : Nat) : Nat :=
  if t = 1 then (if c % 2 = 1 then 2 else 0) else if t = 2 then (if c % 2 = 0 then 2 else 0) else 0

def amax (M t c : Nat) : Nat := if c = 10 then 2 else (M + epsT t c) / (c + 1)

def feasB (M t : Nat) (tp : List Nat) : Bool :=
  decide ((ddOf (tp.map cDP)).1 < 0) && decide ((tp.length - 2) * M ≤ lsum (tp.map (amax M t)))

/-- Sorted lists of length `n` with entries in `[lo, 10]`. -/
def slists : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, lo => (List.range' lo (11 - lo)).flatMap fun i => (slists n i).map (i :: ·)

def allowChk (M t : Nat) : Bool :=
  (slists 3 1 ++ slists 4 1).all fun tp => !feasB M t tp || tp.all fun c => (allowTab M t).contains c

theorem bnd_eps_T (k : Kind) (c : Nat) : bnd_eps k c = (epsT (bnd_ty k) c : Int) := by
  unfold bnd_eps epsT
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem mem_slists : ∀ (l : List Nat) (lo : Nat), l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, lo ≤ x ∧ x ≤ 10) → l ∈ slists l.length lo
  | [], _, _, _ => by simp [slists]
  | x :: l, lo, hp, hb => by
    simp only [List.length_cons, slists, List.mem_flatMap, List.mem_map, List.mem_range']
    have hx := hb x (by simp)
    refine ⟨x, ⟨x - lo, by omega, by omega⟩, l, mem_slists l x (List.pairwise_cons.mp hp).2
      (fun z hz => ⟨(List.pairwise_cons.mp hp).1 z hz, (hb z (by simp [hz])).2⟩), rfl⟩

/-- The class facts of a relevant child. -/
theorem bnd_cls_facts {k : Kind} {M : Nat} {s : Sm} (h : bnd_invP k M s) (hy : s.y ≤ M)
    (hr : relS s = true) :
    1 ≤ clsIdx s ∧ clsIdx s ≤ 10 ∧ (s.D, s.P) = cDP (clsIdx s) ∧
      M - s.y ≤ amax M (bnd_ty k) (clsIdx s) := by
  obtain ⟨-, ⟨n, ⟨hn, -⟩, hD, hP, hE⟩ | ⟨hD, hP, hE⟩⟩ := h
  · have hn9 : n ≤ 9 := by
      simp only [relS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr; omega
    have hc : clsIdx s = n := by unfold clsIdx; rw [if_neg (by omega)]; omega
    rw [hc]
    refine ⟨hn, by omega, ?_, ?_⟩
    · unfold cDP; rw [if_neg (by omega), hD, hP]
    · unfold amax; rw [if_neg (by omega)]
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [bnd_eps_T] at hE
      have key : ((n : Int) + 1) * ((M : Int) - s.y) = (n : Int) * M - (n + 1) * s.y + M := by
        simp only [Int.add_mul, Int.mul_sub, Int.one_mul]; omega
      have hI : ((M : Int) - s.y) * ((n : Int) + 1) ≤ M + epsT (bnd_ty k) n := by
        rw [Int.mul_comm]; omega
      have e : (((M - s.y) * (n + 1) : Nat) : Int) = ((M : Int) - s.y) * ((n : Int) + 1) := by
        rw [Int.natCast_mul, Int.natCast_sub hy]; simp
      omega
  · have hc : clsIdx s = 10 := by unfold clsIdx; rw [if_pos ⟨hD, hP⟩]
    rw [hc]
    refine ⟨by omega, by omega, by simp [cDP, hD, hP], ?_⟩
    unfold amax; simp only [if_true]; omega

theorem bnd_lsum_sub (M : Nat) : ∀ (cs : List Sm), (∀ s ∈ cs, s.y ≤ M) →
    lsum (cs.map fun s => M - s.y) + lsum (cs.map (·.y)) = cs.length * M
  | [], _ => by simp [lsum]
  | s :: cs, h => by
    have := bnd_lsum_sub M cs (fun z hz => h z (by simp [hz]))
    have := h s (by simp)
    simp only [List.map_cons, lsum, List.length_cons, Nat.succ_mul]; omega

theorem bnd_lsum_le {α : Type} {a b : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, a x ≤ b x) →
    lsum (l.map a) ≤ lsum (l.map b)
  | [], _ => by simp [lsum]
  | x :: l, h => by
    have := h x (by simp)
    have := bnd_lsum_le (l := l) (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons, lsum]; omega

/-- **Allowed classes.** -/
theorem bnd_mid_allow {k : Kind} {M : Nat} {cs : List Sm} (hM : 15 ≤ M) (hM' : M ≤ 42)
    (hA : allowChk M (bnd_ty k) = true)
    (hinv : ∀ s ∈ cs, bnd_invP k M s ∧ s.y ≤ M)
    (hbal : 2 ≤ cs.length → lsum (cs.map (·.y)) ≤ 2 * M)
    (hno : (smAt true M cs).ok = false) :
    ∀ s ∈ cs, (allowTab M (bnd_ty k)).contains (clsIdx s) = true := by
  have hrel := bnd_mid_rel hM hM' hinv hbal hno
  have hF : ∀ s ∈ cs, 1 ≤ clsIdx s ∧ clsIdx s ≤ 10 ∧ (s.D, s.P) = cDP (clsIdx s) ∧
      M - s.y ≤ amax M (bnd_ty k) (clsIdx s) :=
    fun s hs => bnd_cls_facts (hinv s hs).1 (hinv s hs).2 (hrel s hs)
  have hok : ∀ s ∈ cs, s.ok = true := fun s hs => (hinv s hs).1.1
  -- the ADE value is negative
  have hneg : (ddOf (cs.map fun s => (s.D, s.P))).1 < 0 := by
    unfold smAt at hno
    rw [if_pos (List.all_eq_true.mpr hok)] at hno
    simp only [if_true] at hno
    by_cases h0 : 0 ≤ (ddOf (cs.map fun s => (s.D, s.P))).1
    · rw [if_pos (decide_eq_true h0)] at hno; simp at hno
    · omega
  -- `2 a ≤ M + 2` for every child
  obtain ⟨-, -, e12⟩ := bnd_eps_67 k
  have E1 := bnd_eps_le k 1
  have E2 := bnd_eps_le k 2
  have t2 : ∀ s ∈ cs, 2 * ((M : Int) - s.y) ≤ M + 2 := fun s hs =>
    (bnd_clsM_two (bnd_to_clsM (hinv s hs).1 (hinv s hs).2).2 E1 E2 (by omega)).1
  have hPD : ∀ s ∈ cs, s.P ≤ s.D ∧ 0 < s.D := fun s hs =>
    (bnd_clsM_two (bnd_to_clsM (hinv s hs).1 (hinv s hs).2).2 E1 E2 (by omega)).2.2
  -- the number of children is `3` or `4`
  have hlen : 3 ≤ cs.length ∧ cs.length ≤ 4 := by
    match cs, hneg, hbal, t2, hPD with
    | [], hneg, _, _, _ => simp [ddOf_nil] at hneg
    | [s], hneg, _, _, hPD =>
      have := hPD s (by simp); simp [ddOf_one] at hneg; omega
    | [s₁, s₂], hneg, _, _, hPD =>
      have p1 := hPD s₁ (by simp); have p2 := hPD s₂ (by simp)
      simp only [List.map_cons, List.map_nil, ddOf_two] at hneg
      have := bnd_dd2 p1.1 p2.1 (by omega) (by omega); omega
    | [_, _, _], _, _, _, _ => simp
    | [_, _, _, _], _, _, _, _ => simp
    | s₁ :: s₂ :: s₃ :: s₄ :: s₅ :: rest, _, hbal, t2, _ =>
      exfalso
      have := hbal (by simp)
      have a1 := t2 s₁ (by simp); have a2 := t2 s₂ (by simp); have a3 := t2 s₃ (by simp)
      have a4 := t2 s₄ (by simp); have a5 := t2 s₅ (by simp)
      simp only [lsum, List.map_cons] at this
      omega
  -- the sorted class tuple
  let tp := (cs.map clsIdx).mergeSort (fun a b => decide (a ≤ b))
  have hperm : tp.Perm (cs.map clsIdx) := List.mergeSort_perm _ _
  have hsort : tp.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (cs.map clsIdx)
    exact this.imp (by intro a b h; simpa using h)
  have hbnd : ∀ x ∈ tp, 1 ≤ x ∧ x ≤ 10 := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hx)
    exact ⟨(hF s hs).1, (hF s hs).2.1⟩
  have htl : tp.length = cs.length := by rw [hperm.length_eq, List.length_map]
  have hmem : tp ∈ slists 3 1 ++ slists 4 1 := by
    have := mem_slists tp 1 hsort hbnd
    rw [htl] at this
    rcases (show cs.length = 3 ∨ cs.length = 4 by omega) with e | e <;> rw [e] at this <;> simp [this]
  have hfeas : feasB M (bnd_ty k) tp = true := by
    unfold feasB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rw [ddOf_perm (hperm.map _), List.map_map]
      have : (cs.map (cDP ∘ clsIdx)) = cs.map fun s => (s.D, s.P) :=
        List.map_congr_left fun s hs => (hF s hs).2.2.1.symm
      rw [this]; exact hneg
    · rw [htl, lsum_perm' (hperm.map _), List.map_map]
      have h1 := bnd_lsum_le (l := cs) (a := fun s => M - s.y)
        (b := amax M (bnd_ty k) ∘ clsIdx) (fun s hs => (hF s hs).2.2.2)
      have h2 := bnd_lsum_sub M cs (fun s hs => (hinv s hs).2)
      have h3 := hbal (by omega)
      have : (cs.length - 2) * M + 2 * M = cs.length * M := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
  have hc := List.all_eq_true.mp hA tp hmem
  rw [hfeas, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  intro s hs
  exact hc _ (hperm.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩))

end Search
end Catalogue
end N2
