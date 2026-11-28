import N2Classification.Catalogue.Search.Model
import N2Classification.Catalogue.Iso

/-!
# From rooted trees to skeleta

`toSkel t`: the skeleton of the rooted tree `t` (`Search/Model.lean`): nodes in preorder (the
root is node `0`), every edge written parent → child with the irreps `(ra, rb)` of the child
entry, labels and residuals copied.

**`simF_skMap`**: trees equal up to the order of children (`SimF`, the output relation of
`enum_complete`) have isomorphic skeleta (`SkMap`, no edge reversed), hence (`realizes_map`)
the same realisations: `realizes_of_simF`.
-/

namespace N2
namespace Catalogue
namespace Search

/-! ## Flattening -/

mutual
/-- The nodes (preorder) and edges of `t`, numbered from `b`. -/
def flatT : RT → Nat → List Node × List Edge
  | .node k y r ch, b => let p := flatF b ch (b + 1); (⟨k, y, r⟩ :: p.1, p.2)
/-- The nodes and edges of the children `cs` of the node `pa`, numbered from `s`. -/
def flatF (pa : Nat) : List CE → Nat → List Node × List Edge
  | [], _ => ([], [])
  | (ra, rb, h, t) :: cs, s =>
    let q := flatT t s
    let p := flatF pa cs (s + q.1.length)
    (q.1 ++ p.1, ⟨pa, s, ra, rb, h⟩ :: (q.2 ++ p.2))
end

/-- **The skeleton of a rooted tree.** -/
def toSkel (t : RT) : Skeleton := ⟨(flatT t 0).1, (flatT t 0).2⟩

/-! ## Basic facts -/

mutual
theorem flatT_nodes (t : RT) (b b' : Nat) : (flatT t b).1 = (flatT t b').1 := by
  match t with
  | .node k y r ch => simp only [flatT, flatF_nodes b b' ch (b + 1) (b' + 1)]
theorem flatF_nodes (pa pa' : Nat) (cs : List CE) (s s' : Nat) :
    (flatF pa cs s).1 = (flatF pa' cs s').1 := by
  match cs with
  | [] => rfl
  | (ra, rb, h, t) :: cs =>
    simp only [flatF]
    rw [flatT_nodes t s s', flatF_nodes pa pa' cs (s + (flatT t s').1.length)
      (s' + (flatT t s').1.length)]
end

theorem flatT_cons (k : Kind) (y r : Nat) (ch : List CE) (b : Nat) :
    flatT (.node k y r ch) b = (⟨k, y, r⟩ :: (flatF b ch (b + 1)).1, (flatF b ch (b + 1)).2) := by
  simp only [flatT]

theorem flatF_cons (pa : Nat) (ra rb : Rep) (h : Bool) (t : RT) (cs : List CE) (s : Nat) :
    flatF pa ((ra, rb, h, t) :: cs) s =
      ((flatT t s).1 ++ (flatF pa cs (s + (flatT t s).1.length)).1,
       ⟨pa, s, ra, rb, h⟩ :: ((flatT t s).2 ++ (flatF pa cs (s + (flatT t s).1.length)).2)) := by
  simp only [flatF]

/-- Shifting all indices. -/
def shE (d : Nat) : Edge → Edge := mapE (· + d)

mutual
theorem flatT_shift (t : RT) (b d : Nat) : (flatT t (b + d)).2 = (flatT t b).2.map (shE d) := by
  match t with
  | .node k y r ch =>
    simp only [flatT]
    rw [show b + d + 1 = b + 1 + d by omega]
    exact flatF_shift b ch (b + 1) d
theorem flatF_shift (pa : Nat) (cs : List CE) (s d : Nat) :
    (flatF (pa + d) cs (s + d)).2 = (flatF pa cs s).2.map (shE d) := by
  match cs with
  | [] => rfl
  | (ra, rb, h, t) :: cs =>
    rw [flatF_cons, flatF_cons]
    simp only [List.map_cons, List.map_append]
    rw [flatT_nodes t (s + d) s, show s + d + (flatT t s).1.length =
      s + (flatT t s).1.length + d by omega, flatF_shift pa cs _ d, flatT_shift t s d]
    rfl
end

/-- Edges of `flatT t b` lie in `[b, b + n)`, children strictly after `b`. -/
def InWin (b n : Nat) (e : Edge) : Prop := b ≤ e.a ∧ e.a < b + n ∧ b < e.b ∧ e.b < b + n

mutual
theorem flatT_pos (t : RT) (b : Nat) : 1 ≤ (flatT t b).1.length := by
  match t with
  | .node k y r ch => simp [flatT]
end

mutual
theorem flatT_win (t : RT) (b : Nat) : ∀ e ∈ (flatT t b).2, InWin b (flatT t b).1.length e := by
  match t with
  | .node k y r ch =>
    intro e he
    simp only [flatT] at he ⊢
    have := flatF_win b ch (b + 1) e he
    simp only [List.length_cons]
    unfold InWin
    omega
theorem flatF_win (pa : Nat) (cs : List CE) (s : Nat) :
    ∀ e ∈ (flatF pa cs s).2, (e.a = pa ∨ (s ≤ e.a ∧ e.a < s + (flatF pa cs s).1.length)) ∧
      s ≤ e.b ∧ e.b < s + (flatF pa cs s).1.length := by
  match cs with
  | [] => intro e he; simp [flatF] at he
  | (ra, rb, h, t) :: cs =>
    intro e he
    rw [flatF_cons] at he ⊢
    simp only [List.length_append]
    have hp := flatT_pos t s
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨.inl rfl, Nat.le_refl _, show s < _ by omega⟩
    rcases List.mem_append.mp he with he | he
    · have := flatT_win t s e he
      unfold InWin at this; omega
    · have := flatF_win pa cs _ e he
      omega
end


/-! ## Block isomorphisms

`BIso p p' b σ τ`: the flattened pieces `p, p'` (nodes numbered from `b`) are isomorphic under
the global bijection `σ` (inverse `τ`), which is the identity outside the window
`[b, b + n)`. -/

structure BIso (p p' : List Node × List Edge) (b : Nat) (σ τ : Nat → Nat) : Prop where
  len : p'.1.length = p.1.length
  out : ∀ x, (x < b ∨ b + p.1.length ≤ x) → σ x = x
  inv₁ : ∀ x, τ (σ x) = x
  inv₂ : ∀ x, σ (τ x) = x
  node : ∀ x, b ≤ x → x < b + p.1.length →
    p'.1.getD (σ x - b) dfltNode = p.1.getD (x - b) dfltNode
  edges : p'.2.Perm (p.2.map (mapE σ))

section BIsoLemmas
variable {p p' p'' : List Node × List Edge} {b : Nat} {σ τ σ' τ' : Nat → Nat}

theorem BIso.outτ (H : BIso p p' b σ τ) {x : Nat} (hx : x < b ∨ b + p.1.length ≤ x) :
    τ x = x := by
  have := H.inv₁ x; rw [H.out x hx] at this; exact this

theorem BIso.win (H : BIso p p' b σ τ) {x : Nat} (h1 : b ≤ x) (h2 : x < b + p.1.length) :
    b ≤ σ x ∧ σ x < b + p.1.length := by
  refine Classical.byContradiction fun hn => ?_
  have hout : σ x < b ∨ b + p.1.length ≤ σ x := by omega
  have e := H.out _ hout
  have : σ x = x := by have := congrArg τ e; rwa [H.inv₁, H.inv₁] at this
  rw [this] at hout
  omega

theorem BIso.winτ (H : BIso p p' b σ τ) {x : Nat} (h1 : b ≤ x) (h2 : x < b + p.1.length) :
    b ≤ τ x ∧ τ x < b + p.1.length := by
  refine Classical.byContradiction fun hn => ?_
  have hout : τ x < b ∨ b + p.1.length ≤ τ x := by omega
  have e := H.out _ hout
  rw [H.inv₂] at e
  rw [e] at hout
  omega

theorem biso_refl (p : List Node × List Edge) (b : Nat) : BIso p p b id id := by
  refine ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  have : mapE id = id := by funext e; rfl
  rw [this, List.map_id]

theorem mapE_comp (σ σ' : Nat → Nat) (e : Edge) : mapE σ' (mapE σ e) = mapE (σ' ∘ σ) e := rfl

theorem BIso.trans (H : BIso p p' b σ τ) (H' : BIso p' p'' b σ' τ') :
    BIso p p'' b (σ' ∘ σ) (τ ∘ τ') := by
  refine ⟨H'.len.trans H.len, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Function.comp]
    rw [H.out x hx, H'.out x (by rw [H.len]; exact hx)]
  · intro x; simp only [Function.comp]; rw [H'.inv₁, H.inv₁]
  · intro x; simp only [Function.comp]; rw [H.inv₂, H'.inv₂]
  · intro x h1 h2
    have w := H.win h1 h2
    simp only [Function.comp]
    rw [H'.node (σ x) w.1 (by rw [H.len]; exact w.2), H.node x h1 h2]
  · refine H'.edges.trans ?_
    have := H.edges.map (mapE σ')
    rw [List.map_map] at this
    exact this

theorem getD_append' (l₁ l₂ : List Node) (i : Nat) (d : Node) :
    (l₁ ++ l₂).getD i d = if i < l₁.length then l₁.getD i d else l₂.getD (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, ih]
      by_cases h : i < l.length
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]; congr 1; omega

/-- The root of a tree. -/
theorem biso_root {P P' : List Node × List Edge} (H : BIso P P' (b + 1) σ τ) (n : Node) :
    BIso (n :: P.1, P.2) (n :: P'.1, P'.2) b σ τ ∧ σ b = b := by
  have hb : σ b = b := H.out b (.inl (by omega))
  refine ⟨⟨by simp [H.len], ?_, H.inv₁, H.inv₂, ?_, H.edges⟩, hb⟩
  · intro x hx; apply H.out; simp only [List.length_cons] at hx; omega
  · intro x h1 h2
    simp only [List.length_cons] at h2
    by_cases e : x = b
    · rw [e, hb]; simp
    · have w := H.win (x := x) (by omega) (by omega)
      rw [show σ x - b = (σ x - (b + 1)) + 1 by omega, show x - b = (x - (b + 1)) + 1 by omega,
        List.getD_cons_succ, List.getD_cons_succ, H.node x (by omega) (by omega)]

/-- Edges of a block fixed by `σ` when all their endpoints are fixed. -/
theorem map_fix {E : List Edge} {σ : Nat → Nat} (h : ∀ e ∈ E, σ e.a = e.a ∧ σ e.b = e.b) :
    E.map (mapE σ) = E := by
  conv => rhs; rw [← List.map_id E]
  apply List.map_congr_left
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  cases e; simp only [mapE] at h1 h2 ⊢; rw [h1, h2]; rfl

/-- Two consecutive blocks (head block with its parent edge, then the rest). -/
theorem biso_app {Q Q' P P' : List Node × List Edge} {s pa : Nat} {σ₁ τ₁ σ₂ τ₂ : Nat → Nat}
    (hpa : pa < s) (hQ1 : 1 ≤ Q.1.length) (H₁ : BIso Q Q' s σ₁ τ₁) (hs : σ₁ s = s)
    (H₂ : BIso P P' (s + Q.1.length) σ₂ τ₂)
    (hQ : ∀ e ∈ Q.2, InWin s Q.1.length e)
    (hP : ∀ e ∈ P.2, (e.a = pa ∨ (s + Q.1.length ≤ e.a ∧ e.a < s + Q.1.length + P.1.length)) ∧
      s + Q.1.length ≤ e.b ∧ e.b < s + Q.1.length + P.1.length)
    (ra rb : Rep) (h : Bool) :
    BIso (Q.1 ++ P.1, ⟨pa, s, ra, rb, h⟩ :: (Q.2 ++ P.2))
      (Q'.1 ++ P'.1, ⟨pa, s, ra, rb, h⟩ :: (Q'.2 ++ P'.2)) s (σ₂ ∘ σ₁) (τ₁ ∘ τ₂) := by
  refine ⟨by simp [H₁.len, H₂.len], ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.length_append] at hx
    simp only [Function.comp]
    rw [H₁.out x (by omega), H₂.out x (by omega)]
  · intro x; simp only [Function.comp]; rw [H₂.inv₁, H₁.inv₁]
  · intro x; simp only [Function.comp]; rw [H₁.inv₂, H₂.inv₂]
  · intro x h1 h2
    simp only [List.length_append] at h2
    simp only [Function.comp]
    rw [getD_append', getD_append', H₁.len]
    by_cases hx : x < s + Q.1.length
    · have w := H₁.win h1 hx
      rw [H₂.out (σ₁ x) (.inl w.2), if_pos (by omega), if_pos (by omega), H₁.node x h1 hx]
    · rw [H₁.out x (.inr (by omega))]
      have w := H₂.win (x := x) (by omega) (by omega)
      rw [if_neg (by omega), if_neg (by omega),
        show σ₂ x - s - Q.1.length = σ₂ x - (s + Q.1.length) by omega,
        show x - s - Q.1.length = x - (s + Q.1.length) by omega,
        H₂.node x (by omega) (by omega)]
  · simp only [List.map_cons, List.map_append]
    have e0 : mapE (σ₂ ∘ σ₁) ⟨pa, s, ra, rb, h⟩ = ⟨pa, s, ra, rb, h⟩ := by
      simp only [mapE, Function.comp]
      rw [H₁.out pa (.inl hpa), H₂.out pa (.inl (by omega)), hs, H₂.out s (.inl (by omega))]
    rw [e0]
    refine List.Perm.cons _ (List.Perm.append ?_ ?_)
    · refine H₁.edges.trans ?_
      have hfix : (Q.2.map (mapE σ₁)).map (mapE σ₂) = Q.2.map (mapE σ₁) := by
        apply map_fix
        intro e he
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        have w := hQ e₀ he₀
        unfold InWin at w
        have wa := H₁.win (x := e₀.a) (by omega) (by omega)
        have wb := H₁.win (x := e₀.b) (by omega) (by omega)
        exact ⟨H₂.out _ (.inl wa.2), H₂.out _ (.inl wb.2)⟩
      rw [show mapE (σ₂ ∘ σ₁) = mapE σ₂ ∘ mapE σ₁ from rfl, ← List.map_map, hfix]
    · refine H₂.edges.trans ?_
      have hfix : P.2.map (mapE σ₁) = P.2 := by
        apply map_fix
        intro e he
        have w := hP e he
        refine ⟨?_, H₁.out _ (.inr (by omega))⟩
        rcases w.1 with h | h
        · rw [h]; exact H₁.out _ (.inl hpa)
        · exact H₁.out _ (.inr (by omega))
      rw [show mapE (σ₂ ∘ σ₁) = mapE σ₂ ∘ mapE σ₁ from rfl, ← List.map_map, hfix]

theorem getD3 (A B C : List Node) (i : Nat) (d : Node) :
    (A ++ (B ++ C)).getD i d = if i < A.length then A.getD i d else
      if i < A.length + B.length then B.getD (i - A.length) d
      else C.getD (i - A.length - B.length) d := by
  rw [getD_append', getD_append']
  by_cases h : i < A.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases h' : i - A.length < B.length
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

/-- Swapping two adjacent children. -/
theorem biso_swap {pa s : Nat} (hpa : pa < s) (ra₁ rb₁ : Rep) (h₁ : Bool) (t₁ : RT)
    (ra₂ rb₂ : Rep) (h₂ : Bool) (t₂ : RT) (cs : List CE) :
    ∃ σ τ, BIso (flatF pa ((ra₁, rb₁, h₁, t₁) :: (ra₂, rb₂, h₂, t₂) :: cs) s)
      (flatF pa ((ra₂, rb₂, h₂, t₂) :: (ra₁, rb₁, h₁, t₁) :: cs) s) s σ τ := by
  have L1 : ∀ b, (flatT t₁ b).1.length = (flatT t₁ 0).1.length := fun b => by
    rw [flatT_nodes t₁ b 0]
  have L2 : ∀ b, (flatT t₂ b).1.length = (flatT t₂ 0).1.length := fun b => by
    rw [flatT_nodes t₂ b 0]
  have p1 := flatT_pos t₁ 0
  have p2 := flatT_pos t₂ 0
  have W1 : ∀ b, ∀ e ∈ (flatT t₁ b).2, InWin b (flatT t₁ 0).1.length e := fun b e he => by
    have := flatT_win t₁ b e he; rwa [L1] at this
  have W2 : ∀ b, ∀ e ∈ (flatT t₂ b).2, InWin b (flatT t₂ 0).1.length e := fun b e he => by
    have := flatT_win t₂ b e he; rwa [L2] at this
  have N1 : ∀ b, (flatT t₁ b).1 = (flatT t₁ 0).1 := fun b => flatT_nodes t₁ b 0
  have N2 : ∀ b, (flatT t₂ b).1 = (flatT t₂ 0).1 := fun b => flatT_nodes t₂ b 0
  generalize (flatT t₁ 0).1 = B₁ at L1 p1 W1 N1
  generalize (flatT t₂ 0).1 = B₂ at L2 p2 W2 N2
  generalize hn1 : B₁.length = n1 at L1 p1 W1
  generalize hn2 : B₂.length = n2 at L2 p2 W2
  have WR := flatF_win pa cs (s + n1 + n2)
  simp only [flatF_cons, N1, N2, hn1, hn2]
  rw [show s + n2 + n1 = s + n1 + n2 by omega]
  generalize flatF pa cs (s + n1 + n2) = R at WR
  refine ⟨fun x => if s ≤ x ∧ x < s + n1 then x + n2 else
      if s + n1 ≤ x ∧ x < s + n1 + n2 then x - n1 else x,
    fun x => if s ≤ x ∧ x < s + n2 then x + n1 else
      if s + n2 ≤ x ∧ x < s + n2 + n1 then x - n2 else x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, hn1, hn2]; omega
  · intro x hx
    simp only [List.length_append, hn1, hn2] at hx
    repeat' split
    all_goals omega
  · intro x
    repeat' split
    all_goals omega
  · intro x
    repeat' split
    all_goals omega
  · intro x h1 h2
    simp only [List.length_append, hn1, hn2] at h2
    simp only [getD3, hn1, hn2]
    repeat' split
    all_goals first | omega | (congr 1; omega)
  · simp only [List.map_cons, List.map_append]
    rw [flatT_shift t₁ s n2, flatT_shift t₂ s n1]
    generalize hσ : (fun x => if s ≤ x ∧ x < s + n1 then x + n2 else
      if s + n1 ≤ x ∧ x < s + n1 + n2 then x - n1 else x) = σ
    have e1 : mapE σ ⟨pa, s, ra₁, rb₁, h₁⟩ = ⟨pa, s + n2, ra₁, rb₁, h₁⟩ := by
      subst hσ; simp only [mapE]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e2 : mapE σ ⟨pa, s + n1, ra₂, rb₂, h₂⟩ = ⟨pa, s, ra₂, rb₂, h₂⟩ := by
      subst hσ; simp only [mapE]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    have E1 : (flatT t₁ s).2.map (mapE σ) = (flatT t₁ s).2.map (shE n2) := by
      apply List.map_congr_left
      intro e he
      have w := W1 s e he
      unfold InWin at w
      subst hσ; simp only [mapE, shE]
      rw [if_pos (by omega), if_pos (by omega)]
    have E2 : ((flatT t₂ s).2.map (shE n1)).map (mapE σ) = (flatT t₂ s).2 := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (flatT t₂ s).2]
      apply List.map_congr_left
      intro e he
      have w := W2 s e he
      unfold InWin at w
      obtain ⟨a, b, ra, rb, hf⟩ := e
      simp only at w
      subst hσ
      dsimp only [mapE, shE, Function.comp, id]
      simp only [Edge.mk.injEq]
      refine ⟨?_, ?_, trivial, trivial, trivial⟩
      all_goals (repeat' split)
      all_goals omega
    have ER : R.2.map (mapE σ) = R.2 := by
      apply map_fix
      intro e he
      have w := WR e he
      subst hσ
      dsimp only
      constructor
      all_goals (repeat' split)
      all_goals omega
    rw [e1, e2, E1, E2, ER]
    exact List.perm_append_comm_assoc (_ :: _) (_ :: _) _

end BIsoLemmas

/-- Permuting the children. -/
theorem biso_perm {pa : Nat} {m ch : List CE} (hp : m.Perm ch) :
    ∀ s, pa < s → ∃ σ τ, BIso (flatF pa m s) (flatF pa ch s) s σ τ := by
  induction hp with
  | nil => intro s _; exact ⟨id, id, biso_refl _ s⟩
  | cons x _ ih =>
    intro s hs
    obtain ⟨ra, rb, h, t⟩ := x
    obtain ⟨σ, τ, H⟩ := ih (s + (flatT t s).1.length) (by omega)
    refine ⟨σ ∘ id, id ∘ τ, ?_⟩
    rw [flatF_cons, flatF_cons]
    exact biso_app hs (flatT_pos t s) (biso_refl _ s) rfl H (flatT_win t s)
      (flatF_win pa _ _) ra rb h
  | swap x y l =>
    intro s hs
    obtain ⟨ra₁, rb₁, h₁, t₁⟩ := y
    obtain ⟨ra₂, rb₂, h₂, t₂⟩ := x
    exact biso_swap hs ra₁ rb₁ h₁ t₁ ra₂ rb₂ h₂ t₂ l
  | trans _ _ ih₁ ih₂ =>
    intro s hs
    obtain ⟨σ, τ, H⟩ := ih₁ s hs
    obtain ⟨σ', τ', H'⟩ := ih₂ s hs
    exact ⟨_, _, H.trans H'⟩

/-- The child relation of `SimF`. -/
def CRel (f : Nat) (c d : CE) : Prop :=
  c.1 = d.1 ∧ c.2.1 = d.2.1 ∧ c.2.2.1 = d.2.2.1 ∧ SimF f c.2.2.2 d.2.2.2

/-- Children related pointwise. -/
theorem biso_rel2 {f pa : Nat}
    (IH : ∀ t t' b, SimF f t t' → ∃ σ τ, BIso (flatT t b) (flatT t' b) b σ τ ∧ σ b = b) :
    ∀ (ch m : List CE) (s : Nat), pa < s → Rel2 (CRel f) ch m →
      ∃ σ τ, BIso (flatF pa ch s) (flatF pa m s) s σ τ
  | [], [], s, _, _ => ⟨id, id, biso_refl _ s⟩
  | [], _ :: _, _, _, h => absurd h (by simp [Rel2])
  | _ :: _, [], _, _, h => absurd h (by simp [Rel2])
  | (ra, rb, h, t) :: cs, (ra', rb', h', t') :: ds, s, hs, hr => by
    obtain ⟨⟨e1, e2, e3, hsim⟩, hr⟩ := hr
    simp only at e1 e2 e3 hsim
    subst e1 e2 e3
    obtain ⟨σ₁, τ₁, H₁, hσ₁⟩ := IH t t' s hsim
    obtain ⟨σ₂, τ₂, H₂⟩ := biso_rel2 (pa := pa) IH cs ds (s + (flatT t s).1.length) (by omega) hr
    refine ⟨σ₂ ∘ σ₁, τ₁ ∘ τ₂, ?_⟩
    rw [flatF_cons, flatF_cons, H₁.len]
    exact biso_app hs (flatT_pos t s) H₁ hσ₁ H₂ (flatT_win t s)
      (flatF_win pa _ _) ra rb h

/-- **Trees equal up to the order of children have isomorphic flattenings.** -/
theorem simF_biso : ∀ (f : Nat) (t t' : RT) (b : Nat), SimF f t t' →
    ∃ σ τ, BIso (flatT t b) (flatT t' b) b σ τ ∧ σ b = b
  | 0, _, _, _, h => absurd h (by simp [SimF])
  | f + 1, .node k y r ch, .node k' y' r' ch', b, h => by
    obtain ⟨rfl, rfl, rfl, m, hp, hr⟩ := h
    obtain ⟨σ₁, τ₁, H₁⟩ := biso_rel2 (pa := b) (simF_biso f) ch m (b + 1) (by omega) hr
    obtain ⟨σ₂, τ₂, H₂⟩ := biso_perm (pa := b) hp (b + 1) (by omega)
    rw [flatT_cons, flatT_cons]
    exact ⟨_, _, biso_root (H₁.trans H₂) ⟨k, y, r⟩⟩

/-- **Isomorphic skeleta** of trees equal up to the order of children. -/
theorem simF_skMap {f : Nat} {t t' : RT} (h : SimF f t t') :
    ∃ σ τ, SkMap (toSkel t) (toSkel t') σ τ (fun _ => false) := by
  obtain ⟨σ, τ, H, _⟩ := simF_biso f t t' 0 h
  refine ⟨σ, τ, ⟨H.len, fun i hi => by
    have := (H.win (Nat.zero_le i) (by simpa [toSkel] using hi)).2
    simp only [toSkel]; omega, fun j hj => by
    have := (H.winτ (Nat.zero_le j) (by simpa [toSkel] using hj)).2
    simp only [toSkel]; omega,
    fun i _ => H.inv₁ i, fun j _ => H.inv₂ j, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    have := H.node i (Nat.zero_le i) (by simpa [toSkel] using hi)
    simp only [Nat.sub_zero] at this
    simp only [kindAt, toSkel]
    unfold dfltNode at this
    rw [this]
  · intro i hi
    have := H.node i (Nat.zero_le i) (by simpa [toSkel] using hi)
    simp only [Nat.sub_zero] at this
    simp only [toSkel]
    rw [this]
  · have : imgE σ (fun _ => false) = mapE σ := by funext e; simp [imgE]
    rw [this]; exact H.edges
  · intro e _ h; cases h

/-- **Realisations of trees equal up to the order of children.** -/
theorem realizes_of_simF {f : Nat} {t t' : RT} (h : SimF f t t') {fs : List Semisimple.Factor}
    {c : List Semisimple.SHyper} (hR : Realizes (toSkel t) fs c) : Realizes (toSkel t') fs c := by
  obtain ⟨σ, τ, H⟩ := simF_skMap h
  exact realizes_map H hR

end Search
end Catalogue
end N2
