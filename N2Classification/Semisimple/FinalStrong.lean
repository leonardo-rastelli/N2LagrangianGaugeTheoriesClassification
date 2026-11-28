import N2Classification.Semisimple.FinalMixed

/-!
# Q7, strong form: how the large-rank 2-gon graph sits in the full 2-gon graph

`dynkin_large` (`FinalMixed.lean`) shows that the component `L` of a node `a₀` in the 2-gon
graph restricted to the factors of rank `> 12` is a finite or affine ADE diagram. Here we look
at the **full** 2-gon graph (`edgeW` on *all* factors) and at the factors of rank `≤ 12`
attached to `L`:

* **Attachments** (`attach`): a 2-gon between a factor `u` of rank `> 12` and a factor `s` of
  rank `≤ 12` forces `dim(u) ≤ 52` (defining representation), and it uses at least
  `λ(u) = 7` (`SU`), `12` (`SO`), `15` (`USp`) of the reduced budget `2 y + cm` of `u`
  (`[BT]` Table 3 at rank `≤ 12` of the partner).
* **Refined balance** (`attach_balance`): at such a `u`,
  `(A y)_u + cp_u + λ(u) ≤ 2 y_u + cm_u`.
* **Affine components are closed** (`affine_closed`): if `L` is affine ADE, no node of `L` has a
  2-gon to a factor outside `L`: the shifted pairing with `δ` gives
  `δ_u · λ(u) ≤ 2 · leafW(P) − 2 [u is a non-USp leaf] δ_u`, impossible for cycles
  (`leafW = 0`) and `D̃` (`leafW = 4`, `δ ∈ {1,2}`); `Ẽ₆, Ẽ₇, Ẽ₈` are handled by the label ratio
  below.
* **Bounded patterns are closed** (`bounded_closed`): if `L` has at most `9` nodes
  (`E₆, E₇, E₈, Ẽ₆, Ẽ₇, Ẽ₈`), labels along an edge grow at most like `y ↦ 2 y + 4`, so a node of
  `L` with an attachment (`y ≤ 52`) bounds every label of `L` by `2⁸ · 56`; hence for
  `rank(a₀) > 2¹⁴` there is no attachment.

Consequently (`strong_shape`), for `rank(a₀) > 2¹⁴` the component of `a₀` in the **full**
2-gon graph is `L` itself whenever `L` is affine ADE or of type `E`; in the remaining case
(`A_k`, `D_k`) every edge leaving `L` starts at a node with `dim ≤ 52` and ends at a factor of
rank `≤ 12`.
-/

namespace N2

namespace Quiver
namespace Strong

open Shifted SOUSp

/-- The term of `leafW` at `b`. -/
def allow (P : Pattern) (b : Nat) : Nat :=
  if 2 ≤ fsum P.m (fun c => P.adj b c) then 0 else P.δ b

/-- **The allowance bound, refined at one vertex.** As `Large.cm_le_leaf`, but the leaf term of
a vertex `bu` with `cm = 0` is not available. -/
theorem cm_le_leaf' {n : Nat} {A : Nat → Nat → Nat} {y cp cm : Nat → Nat} {P : Pattern}
    {vs : List Nat} (hP : P.IsAffine)
    (hS : Setup n P.m A P.adj (fun a => vs.getD a 0) P.δ y cp cm)
    (hsh : ∀ i < n, cm i ≤ cp i ∨ cm i + 2 * deg n A i ≤ cp i + 4) {bu : Nat} (hbu : bu < P.m) :
    fsum P.m (fun a => P.δ a * cm (vs.getD a 0)) +
        2 * (if cm (vs.getD bu 0) = 0 then allow P bu else 0) ≤
      fsum P.m (fun a => P.δ a * cp (vs.getD a 0)) + 2 * leafW P := by
  have hterm : ∀ b < P.m, P.δ b * cm (vs.getD b 0) +
      2 * (if bu = b then (if cm (vs.getD b 0) = 0 then allow P b else 0) else 0) ≤
      P.δ b * cp (vs.getD b 0) + 2 * allow P b := by
    intro b hb
    have hdeg := deg_ge hS.finj hS.le hb
    have hp := Large.pdeg_pos hP hb
    have hlt := hS.finj.lt b hb
    unfold allow
    by_cases hd : 2 ≤ fsum P.m (fun c => P.adj b c)
    · simp only [if_pos hd]
      have : cm (vs.getD b 0) ≤ cp (vs.getD b 0) := by
        rcases hsh _ hlt with h | h <;> omega
      have := Nat.mul_le_mul_left (P.δ b) this
      split <;> (try split) <;> omega
    · simp only [if_neg hd]
      have : cm (vs.getD b 0) ≤ cp (vs.getD b 0) + 2 := by
        rcases hsh _ hlt with h | h <;> omega
      have := Nat.mul_le_mul_left (P.δ b) this
      rw [Nat.mul_add] at this
      by_cases e : bu = b
      · rw [if_pos e]
        by_cases e2 : cm (vs.getD b 0) = 0
        · rw [if_pos e2, e2]; omega
        · rw [if_neg e2]; rw [Nat.mul_comm 2 (P.δ b)]; omega
      · rw [if_neg e]; rw [Nat.mul_comm 2 (P.δ b)]; omega
  have hs := fsum_le P.m hterm
  rw [fsum_add, fsum_add, fsum_mul_left, fsum_mul_left,
    fsum_ite_eq P.m bu (fun b => if cm (vs.getD b 0) = 0 then allow P b else 0) hbu] at hs
  exact hs

theorem dtilde_allow (L : Nat) {b : Nat} (hb : b < L + 5) :
    allow (dtilde L) b = if b ≤ L then 0 else 1 := by
  unfold allow
  have hm : (dtilde L).m = L + 5 := rfl
  rw [hm]
  by_cases hbL : b ≤ L
  · rw [if_pos hbL, if_pos]
    have hadj : ∀ c, (dtilde L).adj b c = if Graph.DAdj L b c then 1 else 0 :=
      fun c => Graph.dtilde_adj L b c
    by_cases hb0 : b = 0
    · subst hb0
      have := fsum_two (L + 5) (fun c => (dtilde L).adj 0 c) (x := L + 1) (z := L + 2)
        (by omega) (by omega) (by omega)
      simp only [hadj] at this
      rw [if_pos (by unfold Graph.DAdj; omega), if_pos (by unfold Graph.DAdj; omega)] at this
      simp only [hadj]; omega
    · have := fsum_two (L + 5) (fun c => (dtilde L).adj b c) (x := b - 1)
        (z := if b = L then L + 3 else b + 1) (by omega) (by split <;> omega)
        (by split <;> omega)
      simp only [hadj] at this
      rw [if_pos (by unfold Graph.DAdj; omega), if_pos (by unfold Graph.DAdj; split <;> omega)]
        at this
      simp only [hadj]; omega
  · rw [if_neg hbL]
    have hδ : (dtilde L).δ b = 1 := by show (if b ≤ L then 2 else 1) = 1; rw [if_neg hbL]
    rw [hδ]
    have hadj : ∀ c, (dtilde L).adj b c = if c = (if b ≤ L + 2 then 0 else L) then 1 else 0 := by
      intro c; rw [Graph.dtilde_adj]; apply Graph.ite_iff; unfold Graph.DAdj
      constructor
      · intro h; split <;> omega
      · intro h; split at h <;> omega
    rw [if_neg]
    rw [fsum_congr _ (fun c _ => hadj c), fsum_ite_pred _ _ _ _ (fun _ _ => Iff.rfl)]
    (repeat' split) <;> omega

/-! ## Label ratio on a bounded pattern -/

/-- Vertices at distance `≤ k` from `a` (with repetitions). -/
def reachB (P : Pattern) : Nat → Nat → List Nat
  | 0, a => [a]
  | k + 1, a => reachB P k a ++
      (List.range P.m).filter (fun c => (reachB P k a).any (fun r => decide (1 ≤ P.adj r c)))

theorem reachB_lt (P : Pattern) {a : Nat} (ha : a < P.m) :
    ∀ k, ∀ r ∈ reachB P k a, r < P.m
  | 0 => by intro r hr; simp [reachB] at hr; omega
  | k + 1 => by
    intro r hr
    simp only [reachB, List.mem_append, List.mem_filter, List.mem_range] at hr
    rcases hr with h | h
    · exact reachB_lt P ha k r h
    · exact h.1

/-- **Label ratio along a bounded distance.** -/
theorem ratio_reach (P : Pattern) (Y : Nat → Nat)
    (hr : ∀ a b, a < P.m → b < P.m → 1 ≤ P.adj a b → Y b ≤ 2 * Y a + 4) {a : Nat}
    (ha : a < P.m) : ∀ k, ∀ c ∈ reachB P k a, Y c + 4 ≤ 2 ^ k * (Y a + 4)
  | 0 => by intro c hc; simp [reachB] at hc; subst hc; simp
  | k + 1 => by
    intro c hc
    have ih := ratio_reach P Y hr ha k
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [reachB, List.mem_append, List.mem_filter, List.mem_range, List.any_eq_true,
      decide_eq_true_eq] at hc
    rcases hc with h | ⟨hcm, r, hrR, hrc⟩
    · have := ih c h
      rw [hp]
      have : 2 ^ k * (Y a + 4) ≤ 2 * 2 ^ k * (Y a + 4) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have h1 := hr r c (reachB_lt P ha k r hrR) hcm hrc
      have h2 := ih r hrR
      rw [hp, Nat.mul_assoc]
      omega

/-- The bounded patterns: every vertex is within distance `7` of every other. -/
def AllNear (P : Pattern) : Prop := ∀ a < P.m, ∀ c < P.m, c ∈ reachB P 7 a

theorem allNear_e6t : AllNear e6t := by unfold AllNear; decide
theorem allNear_e7t : AllNear e7t := by unfold AllNear; decide
theorem allNear_e8t : AllNear e8t := by unfold AllNear; decide
theorem allNear_e6 : AllNear (tri 1 2 2) := by unfold AllNear; decide
theorem allNear_e7 : AllNear (tri 1 2 3) := by unfold AllNear; decide
theorem allNear_e8 : AllNear (tri 1 2 4) := by unfold AllNear; decide

end Strong
end Quiver

namespace Semisimple

open Quiver (fsum)

/-! ## Roles of small factors -/

theorem roles_small {f : Factor} (hr : f.data.rank ≤ 12) {w : List Nat} {r : Role}
    (h : r ∈ roles f w) :
    (∀ n, r = .suF n → n ≤ 13) ∧ (∀ n, r = .uspF n → n ≤ 12) ∧ (∀ n, r = .soV n → n ≤ 25) := by
  cases f with
  | A n =>
    rw [Factor.data, rank_A] at hr
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all <;> omega
  | B n =>
    rw [Factor.data, rank_B] at hr
    simp only [roles, List.mem_append] at h
    rcases h with ((h | h) | h) | h <;> split at h <;> simp_all <;> omega
  | C n =>
    rw [Factor.data, rank_C] at hr
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp_all <;> omega
  | D n =>
    rw [Factor.data, rank_D] at hr
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp_all <;> omega
  | G2 => simp only [roles] at h; split at h <;> simp_all
  | F4 => simp [roles] at h
  | E6 => simp [roles] at h
  | E7 => simp [roles] at h
  | E8 => simp [roles] at h

namespace Factor

/-- Minimal reduced load of an attachment of a factor of rank `≤ 12`. -/
def lam (f : Factor) : Nat := if f.isSO then 12 else if f.isUSp then 15 else 7

end Factor

theorem lam_ge (f : Factor) : 7 ≤ f.lam := by
  unfold Factor.lam; split <;> (try split) <;> omega

/-- The roles of a large factor, with the factor. -/
theorem large_role {f : Factor} (hr : 12 < f.data.rank) {w : List Nat} {r : Role}
    (hm : r ∈ roles f w) :
    (∃ n, 13 ≤ n ∧ f = .A n ∧ r = .suF (n + 1)) ∨ (∃ n, 13 ≤ n ∧ f = .B n ∧ r = .soV (2 * n + 1)) ∨
    (∃ n, 13 ≤ n ∧ f = .C n ∧ r = .uspF n) ∨ (∃ n, 13 ≤ n ∧ f = .D n ∧ r = .soV (2 * n)) := by
  obtain ⟨n, hn, rfl | rfl | rfl | rfl⟩ := large_factor hr
  · exact .inl ⟨n, hn, rfl, roleA hn hm⟩
  · exact .inr (.inl ⟨n, hn, rfl, roleB hn hm⟩)
  · exact .inr (.inr (.inl ⟨n, hn, rfl, roleC hn hm⟩))
  · exact .inr (.inr (.inr ⟨n, hn, rfl, roleD hn hm⟩))

/-- **Table 3 at a large–small pair.** For a 2-gon of type `ra – rb` admitted by [BT]
Table 3 between a large factor `fu` (role `ra`) and a factor of rank `≤ 12` (role `rb`):
`dim(fu) ≤ 52` and `sc · λ ≤ mulH · dim(rb)`. -/
theorem table_attach {fu fs' : Factor} (hu : 12 < fu.data.rank) (hs : fs'.data.rank ≤ 12)
    {wu ws : List Nat} {ra rb : Role} (hra : ra ∈ roles fu wu) (hrb : rb ∈ roles fs' ws)
    {half : Bool}
    (hcond : (btHalf ra rb || btHalf rb ra || (!half && (btFull ra rb || btFull rb ra))) = true) :
    fu.vdim ≤ 52 ∧ fu.sc * fu.lam ≤ (if half then 1 else 2) * rb.dimR := by
  obtain ⟨b1, b2, b3⟩ := roles_small hs hrb
  rcases large_role hu hra with ⟨n, hn, rfl, rfl⟩ | ⟨n, hn, rfl, rfl⟩ | ⟨n, hn, rfl, rfl⟩ |
      ⟨n, hn, rfl, rfl⟩ <;>
    cases rb <;> cases half <;>
    simp [btHalf, btFull, Factor.vdim, Factor.sc, Factor.lam, Factor.isSO, Factor.isUSp,
      Role.dimR] at hcond b1 b2 b3 ⊢ <;> omega

theorem lsum_map_le_extra {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → ∀ {x₀ : α} {e : Nat}, x₀ ∈ l → f x₀ + e ≤ g x₀ →
      lsum (l.map f) + e ≤ lsum (l.map g)
  | [], _, _, _, hx, _ => by simp at hx
  | x :: l, h, x₀, e, hx, he => by
    simp only [List.map_cons, lsum]
    rcases List.mem_cons.mp hx with rfl | hm
    · have := lsum_map_le l (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega
    · have := lsum_map_le_extra l (fun y hy => h y (List.mem_cons_of_mem _ hy)) hm he
      have := h x List.mem_cons_self; omega

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- **Attachment of a small factor.** A 2-gon `h` between `u` (rank `> 12`) and `s`
(rank `≤ 12`): `dim(u) ≤ 52`, and `h` uses at least `λ(u)` of the reduced budget of `u`. -/
theorem attach {h : SHyper} (hh : h ∈ c) {u s : Nat} (g : Gon2 (gaugeOf fs) h u s)
    (hu : 12 < (fs.getD u .G2).data.rank) (hs : (fs.getD s .G2).data.rank ≤ 12) :
    (fs.getD u .G2).vdim ≤ 52 ∧
      (fs.getD u .G2).sc * (fs.getD u .G2).lam * (fs.getD u .G2).data.target ≤
        ((fs.getD u .G2).sc * (2 * yN fs u + cmN fs u)) * contribAt (gaugeOf fs) u h := by
  have hp := gon2_pair hfs hv hc hh g
  simp only [btPairOK, List.any_eq_true] at hp
  obtain ⟨ra, hra, rb, hrb, hcond⟩ := hp
  have hcr := contrib_role hfs hv hc hh g hra hrb
  obtain ⟨-, kA, -⟩ := large_cases hu hra
  obtain ⟨h1, h2⟩ := table_attach hu hs hra hrb hcond
  refine ⟨h1, ?_⟩
  have hyu : yN fs u = (fs.getD u .G2).ylab := rfl
  have hcu : cmN fs u = (fs.getD u .G2).cmF := rfl
  rw [hyu, hcu, ← kA, hcr]
  have hm : mulH h = if h.half then 1 else 2 := rfl
  rw [hm]
  have := Nat.mul_le_mul_left (fs.getD u .G2).data.target h2
  calc (fs.getD u .G2).sc * (fs.getD u .G2).lam * (fs.getD u .G2).data.target
      = (fs.getD u .G2).data.target * ((fs.getD u .G2).sc * (fs.getD u .G2).lam) := by ac_rfl
    _ ≤ (fs.getD u .G2).data.target * ((if h.half = true then 1 else 2) * rb.dimR) := this
    _ = _ := by ac_rfl

open Classical in
/-- **Refined balance** at a large node with an attachment. -/
theorem attach_balance {i : Nat} (hi : i < fs.length) (hri : 12 < (fs.getD i .G2).data.rank)
    {h₀ : SHyper} (hh₀ : h₀ ∈ c) {s : Nat} (g₀ : Gon2 (gaugeOf fs) h₀ i s)
    (hs : (fs.getD s .G2).data.rank ≤ 12) :
    fsum fs.length (fun j => bigA 12 fs c i j * yN fs j) + cpN 12 fs c i + (fs.getD i .G2).lam ≤
      2 * yN fs i + cmN fs i := by
  have hl := len_gaugeOf fs
  have hT := target_pos (hfs _ (getD_mem hi))
  have hconf := hc i (hl ▸ hi)
  rw [targetAt, fac_gaugeOf fs hi] at hconf
  have hrow : fsum fs.length (fun j => bigA 12 fs c i j * yN fs j) + cpN 12 fs c i =
      lsum (c.map fun h => fsum fs.length fun j => (if (12 < (fs.getD i .G2).data.rank ∧
          12 < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h i j
          then ew (gaugeOf fs) h else 0) * (yN fs j + bonus fs i j)) := by
    unfold cpN
    rw [← Quiver.fsum_add, ← Quiver.fsum_lsum]
    apply Quiver.fsum_congr; intro j _
    rw [← Nat.mul_add, bigA_eq, Quiver.lsum_map_mul_right]
  have hsc : 0 < (fs.getD i .G2).sc := by unfold Factor.sc; split <;> omega
  -- the attachment `h₀` has no large partner
  have hz : fsum fs.length (fun j => (if (12 < (fs.getD i .G2).data.rank ∧
          12 < (fs.getD j .G2).data.rank) ∧ Gon2 (gaugeOf fs) h₀ i j
          then ew (gaugeOf fs) h₀ else 0) * (yN fs j + bonus fs i j)) = 0 :=
    Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by
      rw [if_neg (fun e => by have := Gon2.unique g₀ e.2; subst this; omega)]; simp)
  have ha := attach hfs hv hc hh₀ g₀ hri hs
  have key : (fs.getD i .G2).sc * (fs.getD i .G2).data.target *
      (fsum fs.length (fun j => bigA 12 fs c i j * yN fs j) + cpN 12 fs c i +
        (fs.getD i .G2).lam) ≤
      (fs.getD i .G2).sc * (fs.getD i .G2).data.target * (2 * yN fs i + cmN fs i) := by
    rw [Nat.mul_add, hrow, lsum_map_mul_left']
    calc _ ≤ lsum (c.map fun h => ((fs.getD i .G2).sc * (2 * yN fs i + cmN fs i)) *
            contribAt (gaugeOf fs) i h) := by
          refine lsum_map_le_extra c (fun h hh => share_le hfs hv hc (Nat.le_refl 12) hi hri hh)
            hh₀ ?_
          rw [hz, Nat.mul_zero, Nat.zero_add]
          calc (fs.getD i .G2).sc * (fs.getD i .G2).data.target * (fs.getD i .G2).lam
              = (fs.getD i .G2).sc * (fs.getD i .G2).lam * (fs.getD i .G2).data.target := by
                ac_rfl
            _ ≤ _ := ha.2
      _ = (fs.getD i .G2).sc * (2 * yN fs i + cmN fs i) * (fs.getD i .G2).data.target := by
          rw [← lsum_map_mul_left', hconf]
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left key (Nat.mul_pos hsc hT)

end Model

theorem ylab_le_vdim (f : Factor) : f.ylab ≤ f.vdim := by
  unfold Factor.ylab; split <;> omega

theorem rank_le_ylab {f : Factor} (hr : 12 < f.data.rank) : f.data.rank ≤ f.ylab := by
  obtain ⟨n, hn, rfl | rfl | rfl | rfl⟩ := large_factor hr <;>
    simp [Factor.data, rank_A, rank_B, rank_C, rank_D, Factor.ylab, Factor.isSO, Factor.vdim] <;>
    omega

theorem cmN_le (fs : List Factor) (i : Nat) : cmN fs i ≤ 4 := by
  unfold cmN Factor.cmF; split <;> omega

theorem small_row {fs : List Factor} {c : List SHyper} {i : Nat}
    (hi : ¬ 12 < (fs.getD i .G2).data.rank) (j : Nat) : bigA 12 fs c i j = 0 := by
  unfold bigA; rw [if_neg (fun e => hi e.1)]

theorem small_cp {fs : List Factor} {c : List SHyper} {i : Nat}
    (hi : ¬ 12 < (fs.getD i .G2).data.rank) : cpN 12 fs c i = 0 := by
  unfold cpN
  exact Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by rw [small_row hi]; simp)

theorem small_fsum {fs : List Factor} {c : List SHyper} {i : Nat}
    (hi : ¬ 12 < (fs.getD i .G2).data.rank) (y : Nat → Nat) :
    fsum fs.length (fun j => bigA 12 fs c i j * y j) = 0 :=
  Quiver.SOUSp.fsum_zero_of_lt _ (fun j _ => by rw [small_row hi]; simp)

open Classical in
theorem edgeW_pos {fs : List Factor} {c : List SHyper} {i j : Nat} (hp : 0 < edgeW fs c i j) :
    ∃ h ∈ c, Gon2 (gaugeOf fs) h i j := by
  unfold edgeW at hp
  obtain ⟨h, hh, hpos⟩ := lsum_pos_exists hp
  split at hpos
  · rename_i e; exact ⟨h, hh, e⟩
  · omega

theorem bigA_le_edgeW (fs : List Factor) (c : List SHyper) (i j : Nat) :
    bigA 12 fs c i j ≤ edgeW fs c i j := by
  unfold bigA; split <;> omega

theorem edgeW_of_large {fs : List Factor} {c : List SHyper} {i j : Nat}
    (hi : 12 < (fs.getD i .G2).data.rank) (hj : 12 < (fs.getD j .G2).data.rank) :
    edgeW fs c i j = bigA 12 fs c i j := by
  unfold bigA; rw [if_pos ⟨hi, hj⟩]

theorem reach_mono_pos {A B : Nat → Nat → Nat} (hle : ∀ i j, 0 < A i j → 0 < B i j) {x y : Nat}
    (h : Quiver.Reach A x y) : Quiver.Reach B x y := by
  induction h with
  | refl => exact .refl _
  | step _ hA ih => exact .step ih (hle _ _ hA)

section Comp
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- The plain shifted balance on all of `[0, N)` (trivial at small nodes). -/
theorem bal_all : ∀ i < fs.length,
    fsum fs.length (fun j => bigA 12 fs c i j * yN fs j) + cpN 12 fs c i ≤
      2 * yN fs i + cmN fs i := by
  intro i hi
  by_cases hr : 12 < (fs.getD i .G2).data.rank
  · exact large_balance hfs hv hc (Nat.le_refl 12) hi hr
  · rw [small_fsum hr, small_cp hr]; omega

/-- **Label ratio along a large edge**: `y_j ≤ 2 y_i + 4`. -/
theorem ratio_edge {i j : Nat} (hi : i < fs.length) (hj : j < fs.length)
    (hA : 0 < bigA 12 fs c i j) : yN fs j ≤ 2 * yN fs i + 4 := by
  have hb := bal_all hfs hv hc i hi
  have h1 := Quiver.Shifted.single_le_fsum fs.length (fun j => bigA 12 fs c i j * yN fs j) hj
  have h2 : yN fs j ≤ bigA 12 fs c i j * yN fs j := Nat.le_mul_of_pos_left _ hA
  have := cmN_le fs i
  try simp only at h1
  omega

/-- Data of a large component `L` listed by `vs` and isomorphic to `P`. -/
structure CompData (fs : List Factor) (c : List SHyper) (a₀ : Nat) (P : Quiver.Pattern)
    (vs : List Nat) : Prop where
  len : vs.length = P.m
  nodup : vs.Nodup
  mem : ∀ v, v ∈ vs ↔ Quiver.Reach (bigA 12 fs c) a₀ v
  adj : ∀ i j, i < P.m → j < P.m → bigA 12 fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j

omit hfs hv hc in
theorem CompData.large {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (hr₀ : 12 < (fs.getD a₀ .G2).data.rank) {v : Nat}
    (hv : v ∈ vs) : 12 < (fs.getD v .G2).data.rank := by
  have h := (hD.mem v).mp hv
  cases h with
  | refl => exact hr₀
  | step _ hA => exact (bigA_pos hA).2.1

omit hfs hv hc in
theorem CompData.lt {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (ha₀ : a₀ < fs.length) {v : Nat}
    (hv : v ∈ vs) : v < fs.length := by
  have h := (hD.mem v).mp hv
  cases h with
  | refl => exact ha₀
  | step _ hA => exact (bigA_supported 12 fs c _ _ hA).2

omit hfs hv hc in
theorem CompData.embeds {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (ha₀ : a₀ < fs.length) :
    Quiver.Embeds fs.length (bigA 12 fs c) P vs :=
  ⟨hD.len, hD.nodup, fun _ hv => hD.lt ha₀ hv, fun a b ha hb => Nat.le_of_eq (hD.adj a b ha hb).symm⟩

/-- **No attachment to a bounded large component** (`≤ 9` nodes, all within distance `7`)
when `rank(a₀) > 2¹³`. -/
theorem bounded_closed {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (ha₀ : a₀ < fs.length)
    (hr₀ : 8192 < (fs.getD a₀ .G2).data.rank) (hN : Quiver.Strong.AllNear P)
    {u : Nat} (hu : u ∈ vs) {h : SHyper} (hh : h ∈ c) {s : Nat} (g : Gon2 (gaugeOf fs) h u s)
    (hs : (fs.getD s .G2).data.rank ≤ 12) : False := by
  have hr12 : 12 < (fs.getD a₀ .G2).data.rank := by omega
  obtain ⟨bu, hbu, rfl⟩ := Quiver.exists_getD_of_mem vs _ hu
  obtain ⟨b0, hb0, hb0e⟩ := Quiver.exists_getD_of_mem vs a₀ ((hD.mem a₀).mpr (.refl _))
  rw [hD.len] at hbu hb0
  have hratio := Quiver.Strong.ratio_reach P (fun b => yN fs (vs.getD b 0))
    (fun a b ha hb hab => ratio_edge hfs hv hc (hD.lt ha₀ (Quiver.getD_mem vs a (by rw [hD.len]; exact ha)))
      (hD.lt ha₀ (Quiver.getD_mem vs b (by rw [hD.len]; exact hb))) (by rw [hD.adj a b ha hb]; omega))
    hbu 7 b0 (hN bu hbu b0 hb0)
  try simp only at hratio
  rw [hb0e] at hratio
  have h1 := (attach hfs hv hc hh g (hD.large hr12 hu) hs).1
  have h2 := ylab_le_vdim (fs.getD (vs.getD bu 0) .G2)
  have h3 := rank_le_ylab hr12
  have : yN fs (vs.getD bu 0) = (fs.getD (vs.getD bu 0) .G2).ylab := rfl
  have : yN fs a₀ = (fs.getD a₀ .G2).ylab := rfl
  have : (2 : Nat) ^ 7 = 128 := by decide
  omega

/-- **The pairing with an attachment.** If the large component is isomorphic to an affine
pattern and its vertex `vs bu` has an attachment, then
`δ_bu · λ + 2 [cm = 0] allow(bu) ≤ 2 · leafW P`. -/
theorem pairing_attach {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (ha₀ : a₀ < fs.length)
    (hr₀ : 12 < (fs.getD a₀ .G2).data.rank) (hPa : P.IsAffine)
    {bu : Nat} (hbu : bu < P.m) {h : SHyper} (hh : h ∈ c) {s : Nat}
    (g : Gon2 (gaugeOf fs) h (vs.getD bu 0) s) (hs : (fs.getD s .G2).data.rank ≤ 12) :
    P.δ bu * (fs.getD (vs.getD bu 0) .G2).lam +
        2 * (if cmN fs (vs.getD bu 0) = 0 then Quiver.Strong.allow P bu else 0) ≤
      2 * Quiver.SOUSp.leafW P := by
  have hemb := hD.embeds ha₀
  have humem : vs.getD bu 0 ∈ vs := Quiver.getD_mem vs bu (by rw [hD.len]; exact hbu)
  have hur := hD.large hr₀ humem
  let ext : Nat → Nat := fun i =>
    if i = vs.getD bu 0 then (fs.getD (vs.getD bu 0) .G2).lam else 0
  have hbal' : ∀ i < fs.length, fsum fs.length (fun j => bigA 12 fs c i j * yN fs j) +
      (cpN 12 fs c i + ext i) ≤ 2 * yN fs i + cmN fs i := by
    intro i hi
    by_cases e : i = vs.getD bu 0
    · have := attach_balance hfs hv hc hi (e ▸ hur) hh (e ▸ g) hs
      simp only [ext, if_pos e]; rw [e] at this ⊢; omega
    · have := bal_all hfs hv hc i hi
      simp only [ext, if_neg e]; omega
  have h1 := Quiver.Shifted.embedded_shifted_le hPa hemb hbal'
  have hsplit : fsum P.m (fun a => P.δ a * (cpN 12 fs c (vs.getD a 0) + ext (vs.getD a 0))) =
      fsum P.m (fun a => P.δ a * cpN 12 fs c (vs.getD a 0)) +
        P.δ bu * (fs.getD (vs.getD bu 0) .G2).lam := by
    rw [← Quiver.fsum_ite_eq P.m bu (fun a => P.δ a * (fs.getD (vs.getD bu 0) .G2).lam) hbu,
      ← Quiver.fsum_add]
    apply Quiver.fsum_congr; intro a ha
    rw [Nat.mul_add]; congr 1
    simp only [ext]
    by_cases e : bu = a
    · subst e; simp
    · have : vs.getD a 0 ≠ vs.getD bu 0 := fun he =>
        e (Quiver.Shifted.getD_inj_of_nodup vs hD.nodup (by rw [hD.len]; exact hbu)
          (by rw [hD.len]; exact ha) he.symm)
      rw [if_neg this, if_neg e, Nat.mul_zero]
  rw [hsplit] at h1
  have hS := Quiver.Shifted.setup_of_embeds hPa hemb (bal_all hfs hv hc)
  have h2 := Quiver.Strong.cm_le_leaf' hPa hS (fun i _ => large_shift (fs := fs) (c := c) 12 i) hbu
  omega

/-- **No attachment to an affine large component.** -/
theorem affine_closed {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (ha₀ : a₀ < fs.length)
    (hr₀ : 8192 < (fs.getD a₀ .G2).data.rank) (hP : Quiver.IsAffineADE P)
    {u : Nat} (hu : u ∈ vs) {h : SHyper} (hh : h ∈ c) {s : Nat} (g : Gon2 (gaugeOf fs) h u s)
    (hs : (fs.getD s .G2).data.rank ≤ 12) : False := by
  rcases hP with ⟨m, hm, rfl⟩ | ⟨L, rfl⟩ | rfl | rfl | rfl
  rotate_left 2
  · exact bounded_closed hfs hv hc hD ha₀ hr₀ Quiver.Strong.allNear_e6t hu hh g hs
  · exact bounded_closed hfs hv hc hD ha₀ hr₀ Quiver.Strong.allNear_e7t hu hh g hs
  · exact bounded_closed hfs hv hc hD ha₀ hr₀ Quiver.Strong.allNear_e8t hu hh g hs
  all_goals
    obtain ⟨bu, hbu, rfl⟩ := Quiver.exists_getD_of_mem vs _ hu
    rw [hD.len] at hbu
  · have hPa := Quiver.cycle_isAffine m hm
    have := pairing_attach hfs hv hc hD ha₀ (by omega) hPa hbu hh g hs
    rw [Quiver.Large.leafW_cycle m hm] at this
    have hδ : (Quiver.cycle m).δ bu = 1 := rfl
    have := lam_ge (fs.getD (vs.getD bu 0) .G2)
    simp only [hδ, Nat.one_mul] at *; omega
  · have hPa := Quiver.dtilde_isAffine L
    have := pairing_attach hfs hv hc hD ha₀ (by omega) hPa hbu hh g hs
    rw [Quiver.SOUSp.leafW_dtilde L, Quiver.Strong.dtilde_allow L hbu] at this
    have hδ : (Quiver.dtilde L).δ bu = if bu ≤ L then 2 else 1 := rfl
    rw [hδ] at this
    revert this
    unfold Factor.lam cmN Factor.cmF
    cases (fs.getD (vs.getD bu 0) .G2).isSO <;> cases (fs.getD (vs.getD bu 0) .G2).isUSp <;>
      by_cases hb : bu ≤ L <;> simp [hb]

/-- **Bounded corrections on an affine large component.** The `δ`-weighted total defect of the
shifted balance, `∑_b δ_b (2 y + cm − (A y) − cp)(vs b)`, is at most `2 · leafW(P) ≤ 12`
(it is `0` unless `L` has `USp` leaves). -/
theorem affine_defect {a₀ : Nat} {P : Quiver.Pattern} {vs : List Nat}
    (hD : CompData fs c a₀ P vs) (ha₀ : a₀ < fs.length)
    (hP : Quiver.IsAffineADE P) :
    fsum P.m (fun b => P.δ b * (2 * yN fs (vs.getD b 0) + cmN fs (vs.getD b 0) -
      (fsum fs.length (fun j => bigA 12 fs c (vs.getD b 0) j * yN fs j) +
        cpN 12 fs c (vs.getD b 0)))) ≤ 12 := by
  obtain ⟨hPa, -⟩ := Quiver.Large.isAffine_of hP
  have hemb := hD.embeds ha₀
  have hS := Quiver.Shifted.setup_of_embeds hPa hemb (bal_all hfs hv hc)
  have hrowP : ∀ a < P.m, fsum fs.length (fun j => bigA 12 fs c (vs.getD a 0) j * yN fs j) =
      fsum P.m (fun b => P.adj a b * yN fs (vs.getD b 0)) := by
    intro a ha
    rw [hS.row a]
    have hos : Quiver.Shifted.osum fs.length P.m (bigA 12 fs c) (fun a => vs.getD a 0)
        (yN fs) a = 0 := by
      apply Quiver.SOUSp.fsum_zero_of_lt
      intro j _
      split
      · rfl
      · rename_i hj
        have : bigA 12 fs c (vs.getD a 0) j = 0 := Nat.eq_zero_of_not_pos fun hA => hj (by
          have hjm : j ∈ vs := (hD.mem j).mpr (.step ((hD.mem _).mp
            (Quiver.getD_mem vs a (by rw [hD.len]; exact ha))) hA)
          obtain ⟨b, hb, he⟩ := Quiver.exists_getD_of_mem vs j hjm
          exact Quiver.Shifted.mem_img.mpr ⟨b, by rw [← hD.len]; exact hb, he⟩)
        rw [this, Nat.zero_mul]
    rw [hos, Nat.add_zero]
    unfold Quiver.Shifted.isum
    apply Quiver.fsum_congr; intro b hb; rw [hD.adj a b ha hb]
  have hnull := Quiver.Shifted.pairing_null P.m P.adj P.δ (fun b => yN fs (vs.getD b 0))
    (fun a _ b _ => P.adj_symm a b) (P.null_of_isAffine hPa)
  have hrowS : fsum P.m (fun a => P.δ a *
      fsum fs.length (fun j => bigA 12 fs c (vs.getD a 0) j * yN fs j)) =
      fsum P.m (fun a => P.δ a * (2 * yN fs (vs.getD a 0))) := by
    rw [← hnull]; apply Quiver.fsum_congr; intro a ha; rw [hrowP a ha]
  have hterm : ∀ b < P.m, P.δ b * (2 * yN fs (vs.getD b 0) + cmN fs (vs.getD b 0) -
      (fsum fs.length (fun j => bigA 12 fs c (vs.getD b 0) j * yN fs j) +
        cpN 12 fs c (vs.getD b 0))) +
      (P.δ b * fsum fs.length (fun j => bigA 12 fs c (vs.getD b 0) j * yN fs j) +
        P.δ b * cpN 12 fs c (vs.getD b 0)) =
      P.δ b * (2 * yN fs (vs.getD b 0)) + P.δ b * cmN fs (vs.getD b 0) := by
    intro b hb
    have := bal_all hfs hv hc _ (hD.lt ha₀ (Quiver.getD_mem vs b (by rw [hD.len]; exact hb)))
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel this]
  have hsum := Quiver.fsum_congr P.m hterm
  rw [Quiver.fsum_add, Quiver.fsum_add, Quiver.fsum_add, hrowS] at hsum
  have hcl := Quiver.Large.cm_le_leaf hPa hS (fun i _ => large_shift (fs := fs) (c := c) 12 i)
  have hlw := Quiver.Large.leafW_le hP
  omega

end Comp

/-! ## The strong shape statement -/

/-- **Strong form of item 5.** For every factor `a₀` of rank `> C`, with `L` the component of
`a₀` in the 2-gon graph on the factors of rank `> 12`:
* `L` is a finite or affine ADE diagram `P` (listed by `vs`), also as a subgraph of the **full**
  2-gon graph `edgeW` (all of its nodes have rank `> 12`);
* every edge of the full 2-gon graph leaving `L` goes from a node `u` with `dim(u) ≤ 52` to a
  factor of rank `≤ 12`;
* if `P` is affine ADE or `E₆, E₇, E₈`, the component of `a₀` in the **full** 2-gon graph is
  `L` itself (nothing of rank `≤ 12` is attached);
* if `P` is affine, the shifted balance in reduced labels is exact up to a bounded total
  defect: `∑_b δ_b (2 y + cm − (A y) − cp)(vs b) ≤ 12`. (Labels need **not** be `≈ kδ`: see
  `BLUEPRINT.md` §3 Q7 for the `D̃` family with linearly growing labels.) -/
def StrongShape (C : Nat) (fs : List Factor) (c : List SHyper) : Prop :=
  ∀ a₀ < fs.length, C < (fs.getD a₀ .G2).data.rank →
    ∃ (P : Quiver.Pattern) (vs : List Nat), (Quiver.IsFiniteADE P ∨ Quiver.IsAffineADE P) ∧
      vs.length = P.m ∧ vs.Nodup ∧
      (∀ v, v ∈ vs ↔ Quiver.Reach (bigA 12 fs c) a₀ v) ∧
      (∀ v ∈ vs, 12 < (fs.getD v .G2).data.rank) ∧
      (∀ i j, i < P.m → j < P.m → edgeW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j) ∧
      (∀ u ∈ vs, ∀ v, 0 < edgeW fs c u v → v ∉ vs →
        (fs.getD v .G2).data.rank ≤ 12 ∧ (fs.getD u .G2).vdim ≤ 52) ∧
      ((Quiver.IsAffineADE P ∨ P = Quiver.tri 1 2 2 ∨ P = Quiver.tri 1 2 3 ∨
          P = Quiver.tri 1 2 4) →
        ∀ v, Quiver.Reach (edgeW fs c) a₀ v ↔ v ∈ vs) ∧
      (Quiver.IsAffineADE P →
        fsum P.m (fun b => P.δ b * (2 * yN fs (vs.getD b 0) + cmN fs (vs.getD b 0) -
          (fsum fs.length (fun j => bigA 12 fs c (vs.getD b 0) j * yN fs j) +
            cpN 12 fs c (vs.getD b 0)))) ≤ 12)

/-- **The strong shape theorem** (`C = 2¹³`). -/
theorem strong_shape (fs : List Factor) (c : List SHyper) (hfs : ∀ f ∈ fs, f.Adm)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) :
    StrongShape 8192 fs c := by
  intro a₀ ha₀ hr₀
  have hr12 : 12 < (fs.getD a₀ .G2).data.rank := by omega
  obtain ⟨P, vs, hP, hlen, hnd, hmem, hadj⟩ := dynkin_large fs c hfs hv hc a₀ ha₀ hr12
  have hD : CompData fs c a₀ P vs := ⟨hlen, hnd, hmem, hadj⟩
  have hlarge := fun v (hv' : v ∈ vs) => hD.large hr12 hv'
  -- edges leaving `L`
  have hleave : ∀ u ∈ vs, ∀ v, 0 < edgeW fs c u v → v ∉ vs →
      (fs.getD v .G2).data.rank ≤ 12 ∧ ∃ h ∈ c, Gon2 (gaugeOf fs) h u v := by
    intro u hu v hp hvs
    obtain ⟨h, hh, g⟩ := edgeW_pos hp
    refine ⟨Nat.le_of_not_lt fun hvr => hvs ?_, h, hh, g⟩
    exact (hmem v).mpr (.step ((hmem u).mp hu) (by rw [edgeW_of_large (hlarge u hu) hvr] at hp; exact hp))
  refine ⟨P, vs, hP, hlen, hnd, hmem, hlarge, fun i j hi hj => ?_, fun u hu v hp hvs => ?_,
    fun hPE v => ?_, fun hA => affine_defect hfs hv hc hD ha₀ hA⟩
  · have hi' := Quiver.getD_mem vs i (by rw [hlen]; exact hi)
    have hj' := Quiver.getD_mem vs j (by rw [hlen]; exact hj)
    rw [edgeW_of_large (hlarge _ hi') (hlarge _ hj')]
    exact hadj i j hi hj
  · obtain ⟨hs, h, hh, g⟩ := hleave u hu v hp hvs
    exact ⟨hs, (attach hfs hv hc hh g (hlarge u hu) hs).1⟩
  · have hcl : ∀ u ∈ vs, ∀ v, 0 < edgeW fs c u v → v ∈ vs := by
      intro u hu v hp
      apply Classical.byContradiction; intro hvs
      obtain ⟨hs, h, hh, g⟩ := hleave u hu v hp hvs
      rcases hPE with hA | rfl | rfl | rfl
      · exact affine_closed hfs hv hc hD ha₀ hr₀ hA hu hh g hs
      · exact bounded_closed hfs hv hc hD ha₀ hr₀ Quiver.Strong.allNear_e6 hu hh g hs
      · exact bounded_closed hfs hv hc hD ha₀ hr₀ Quiver.Strong.allNear_e7 hu hh g hs
      · exact bounded_closed hfs hv hc hD ha₀ hr₀ Quiver.Strong.allNear_e8 hu hh g hs
    constructor
    · intro hr
      induction hr with
      | refl => exact (hmem a₀).mpr (.refl _)
      | step _ hA ih => exact hcl _ ih _ hA
    · intro hvs
      exact reach_mono_pos (fun i j hp => Nat.lt_of_lt_of_le hp (bigA_le_edgeW fs c i j))
        ((hmem v).mp hvs)

/-- **Target `bt_dynkin_or_bounded_strong`**, with `C = 2¹³`. -/
theorem bt_dynkin_or_bounded_strong' : ∃ C, ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    StrongShape C fs c :=
  ⟨8192, strong_shape⟩

end Semisimple
end N2
