import N2Classification.Catalogue.C7Real

/-!
# Census C7: plateau components of finite or affine tree type are `InADE`

The skeleton `c7b_sk fs c` of a generic content (`Catalogue/C7Real.lean`) has as effective graph
the effective graph `effW` of the content restricted to the non-`q` factors (`c7b_effAdj`), and
every such factor is in the effective component of any non-isolated vertex (`c7b_conn`). Hence a
generic content whose effective component at a plateau is a finite ADE or an affine `D̃`/`Ẽ`
diagram is in `InADE` (`c7b_ade_tree`).
-/

namespace N2
namespace Catalogue

open Semisimple Quiver.CleanTrunk

/-! ## Small lemmas -/

theorem c7b_firstPos_zero : ∀ (r k : Nat), SimpleData.firstPos
    ((List.replicate r (0 : Nat)).map Int.ofNat) k = none
  | 0, _ => rfl
  | r + 1, k => by
    simp only [List.replicate_succ, List.map_cons, SimpleData.firstPos]
    rw [if_neg (by decide)]
    exact c7b_firstPos_zero r (k + 1)

theorem c7b_selfDual_zeroW (g : SimpleData) : g.selfDual g.zeroW = true := by
  unfold SimpleData.selfDual SimpleData.dual SimpleData.zeroW
  have : g.toAntidominant (g.roots.length + 1) ((List.replicate g.rank 0).map Int.ofNat) =
      (List.replicate g.rank 0).map Int.ofNat := by
    simp only [SimpleData.toAntidominant, c7b_firstPos_zero]
  rw [this]
  simp

theorem c7b_le_lsum {α : Type} (f : α → Nat) : ∀ {l : List α} {x : α}, x ∈ l →
    f x ≤ lsum (l.map f)
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.map_cons, Quiver.lsum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := c7b_le_lsum f h; omega

/-! ## The effective graph near the legs of 3-gons -/

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

open Classical in
omit hfs hv hc in
theorem c7b_effW_gon2 {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) :
    0 < effW fs c a b := by
  have : 0 < edgeW fs c a b := by
    unfold edgeW
    refine Nat.lt_of_lt_of_le ?_ (c7b_le_lsum _ hh)
    rw [if_pos g]; split <;> (try split) <;> omega
  unfold effW; omega

open Classical in
omit hfs hv hc in
theorem c7b_effW_t3 {h : SHyper} (hh : h ∈ c) {p q u : Nat} (t : T3 fs h p q u) :
    0 < effW fs c p u ∧ 0 < effW fs c u p := by
  have : 0 < triW fs c p u := by
    unfold triW
    refine Nat.lt_of_lt_of_le ?_ (c7b_le_lsum _ hh)
    rw [if_pos (.inl ⟨q, t⟩)]; omega
  have h1 : 0 < effW fs c p u := by unfold effW; omega
  exact ⟨h1, by rw [effW_symm]; exact h1⟩

/-- A `q` leg is isolated in the effective graph. -/
theorem c7b_Q_row {x : Nat} (hq : c7b_IsQ fs c x) (j : Nat) : effW fs c x j = 0 := by
  refine Nat.eq_zero_of_not_pos fun hp => ?_
  unfold effW at hp
  by_cases he : 0 < edgeW fs c x j
  · obtain ⟨h, hh, g⟩ := edgeW_pos he
    exact (c7b_gon2_notPQ hfs hv hc hh g).1 hq
  · obtain ⟨h, hh, e | e⟩ := triW_pos (fs := fs) (c := c) (i := x) (j := j) (by omega)
    · obtain ⟨q, t⟩ := e
      exact c7b_P_notQ hfs hv hc hh t hq
    · obtain ⟨q, t⟩ := e
      obtain ⟨h', -, p', u', t'⟩ := hq
      exact not_isU4_A1 (t'.2.2.2.2.2.2.1 ▸ t.2.2.2.2.2.2.2.1)

/-- Vertices reachable from a non-isolated vertex are factors and not `q` legs. -/
theorem c7b_reach_notQ {x₁ : Nat} (hx : ∃ j, 0 < effW fs c x₁ j) {v : Nat}
    (hr : Quiver.Reach (effW fs c) x₁ v) : v < fs.length ∧ ¬ c7b_IsQ fs c v := by
  cases hr with
  | refl =>
    obtain ⟨j, hj⟩ := hx
    exact ⟨(effW_supp fs c _ _ hj).1, fun hq => by rw [c7b_Q_row hfs hv hc hq] at hj; omega⟩
  | step _ hjk =>
    refine ⟨(effW_supp fs c _ _ hjk).2, fun hq => ?_⟩
    rw [effW_symm, c7b_Q_row hfs hv hc hq] at hjk; omega

omit hfs hv hc in
theorem c7b_lt_of_nt {h : SHyper} (hvh : Valid (gaugeOf fs) h) {x : Nat}
    (hnt : ¬ TrivAt (gaugeOf fs) h x) : x < fs.length := by
  refine Classical.byContradiction fun hn => hnt ?_
  have hl := len_gaugeOf fs
  have hlen := hvh.1
  unfold TrivAt wAt fac
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- Reachability from a non-`q` factor stays among non-`q` factors. -/
theorem c7b_reach_notQ' {x₁ v : Nat} (hq₁ : ¬ c7b_IsQ fs c x₁)
    (hr : Quiver.Reach (effW fs c) x₁ v) : ¬ c7b_IsQ fs c v := by
  cases hr with
  | refl => exact hq₁
  | step _ hjk =>
    intro hq; rw [effW_symm, c7b_Q_row hfs hv hc hq] at hjk; omega

/-- **Connectivity**: every non-`q` factor is in the effective component of a non-`q`
factor. -/
theorem c7b_conn (hn : ¬ Tri fs c) (hconn : ChargeConnected fs c) {x₁ : Nat}
    (hx₁ : x₁ < fs.length) (hq₁ : ¬ c7b_IsQ fs c x₁) {y : Nat} (hy : y < fs.length)
    (hq : ¬ c7b_IsQ fs c y) : Quiver.Reach (effW fs c) x₁ y := by
  let S : Nat → Prop := fun x => ∃ z, Quiver.Reach (effW fs c) x₁ z ∧
    (z = x ∨ ∃ h ∈ c, ∃ u, T3 fs h z x u)
  have hS : ∀ h ∈ c, ∀ x y, ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y → S x →
      S y := by
    intro h hh x y hnx hny ⟨z, hz, hzx⟩
    have hxl := c7b_lt_of_nt (hv h hh) hnx
    have hyl := c7b_lt_of_nt (hv h hh) hny
    have hl := len_gaugeOf fs
    by_cases hL : c7b_Loc fs h
    · obtain ⟨a, ha, -, H⟩ := hL
      have ex : x = a := Classical.byContradiction fun e => hnx (H x (hl ▸ hxl) e)
      have ey : y = a := Classical.byContradiction fun e => hny (H y (hl ▸ hyl) e)
      have exy : y = x := ey.trans ex.symm
      subst exy; exact ⟨z, hz, hzx⟩
    rcases c7b_cases hfs hv hc hn hh hL with ⟨p, q, u, t⟩ | ⟨a, b, g⟩
    · have rp : Quiver.Reach (effW fs c) x₁ p := by
        rcases c7b_t3_legs hfs hv hc hh t hxl hnx with rfl | rfl | rfl
        · rcases hzx with rfl | ⟨h', hh', u', t'⟩
          · exact hz
          · exact absurd ⟨h', hh', z, u', t'⟩ (c7b_P_notQ hfs hv hc hh t)
        · rcases hzx with rfl | ⟨h', hh', u', t'⟩
          · exact absurd ⟨h, hh, p, u, t⟩ (c7b_reach_notQ' hfs hv hc hq₁ hz)
          · have := c7b_t3_unique hfs hv hc hh hh' t t' (.inr (.inr (.inr rfl)))
            rw [← this.2.1]; exact hz
        · rcases hzx with rfl | ⟨h', hh', u', t'⟩
          · exact .step hz (c7b_effW_t3 hh t).2
          · exact absurd ⟨h', hh', z, u', t'⟩ (c7b_U_notPQ t).1
      rcases c7b_t3_legs hfs hv hc hh t hyl hny with rfl | rfl | rfl
      · exact ⟨y, rp, .inl rfl⟩
      · exact ⟨p, rp, .inr ⟨h, hh, u, t⟩⟩
      · exact ⟨y, .step rp (c7b_effW_t3 hh t).1, .inl rfl⟩
    · have mem : ∀ v, v < fs.length → ¬ TrivAt (gaugeOf fs) h v → v = a ∨ v = b :=
        fun v hv' hnt => Classical.byContradiction fun hn' =>
          hnt (g.2.2.2.2.2 v (hl ▸ hv') (fun e => hn' (.inl e)) (fun e => hn' (.inr e)))
      have nq : ∀ v, v = a ∨ v = b → ¬ c7b_IsQ fs c v := by
        rintro v (rfl | rfl)
        · exact (c7b_gon2_notPQ hfs hv hc hh g).1
        · exact (c7b_gon2_notPQ hfs hv hc hh g.symm).1
      have rx : Quiver.Reach (effW fs c) x₁ x := by
        rcases hzx with rfl | ⟨h', hh', u', t'⟩
        · exact hz
        · exact absurd ⟨h', hh', z, u', t'⟩ (nq x (mem x hxl hnx))
      by_cases exy : y = x
      · exact ⟨x, rx, .inl exy.symm⟩
      · refine ⟨y, .step rx ?_, .inl rfl⟩
        rcases mem x hxl hnx with rfl | rfl <;> rcases mem y hyl hny with rfl | rfl
        · exact absurd rfl exy
        · exact c7b_effW_gon2 hh g
        · exact c7b_effW_gon2 hh g.symm
        · exact absurd rfl exy
  obtain ⟨z, hz, hzy⟩ := reach_closed hS (hconn x₁ hx₁ y hy) ⟨x₁, .refl _, .inl rfl⟩
  rcases hzy with rfl | ⟨h, hh, u, t⟩
  · exact hz
  · exact absurd ⟨h, hh, z, u, t⟩ hq

/-- The irrep of a 2-gon end plays a role. -/
theorem c7b_gon2_rep (G : Generic fs c) {h : SHyper} (hh : h ∈ c) {a b : Nat}
    (g : Gon2 (gaugeOf fs) h a b) :
    ∃ ρ, roleOf (c7b_kindF (fs.getD a .G2)) (c7b_rep (fs.getD a .G2) (wAt h a)) = some ρ ∧
      ρ ∈ roles (fs.getD a .G2) (wAt h a) := by
  have hl := len_gaugeOf fs
  have ha : a < fs.length := hl ▸ g.2.1
  have hb : b < fs.length := hl ▸ g.2.2.1
  have hbp := multi_charged_pair' fs hfs c hv hc hh ha hb g.1 g.2.2.2.1 g.2.2.2.2.1
    (fun d hd h1 h2 => g.2.2.2.2.2 d (hl ▸ hd) h1 h2)
  obtain ⟨ra, hra, -, -, -⟩ := btPairOK_exists hbp
  exact c7b_rep_role hra (fun H => G.noRare ⟨h, hh, a, ha, b, hb, g.1.symm, g.2.2.2.2.1, .inl H⟩)
    (fun H => G.noRare ⟨h, hh, a, ha, b, hb, g.1.symm, g.2.2.2.2.1, .inr H⟩)

end Model

theorem c7b_role_sd {k : Kind} {r : Rep} {ρ : Role} (h : roleOf k r = some ρ) :
    repSd k r = ρ.sdR ∧ repPr k r = ρ.prR := by
  unfold roleOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [repSd, repPr, Role.sdR, Role.prR]
  all_goals
    rename_i n
    rcases n with _ | _ | n <;> simp

/-- Pseudoreality of a 2-gon. -/
theorem c7b_pseudoreal_gon2 {gs : List SimpleData} {h : SHyper} {a b : Nat}
    (g : Gon2 gs h a b) : Pseudoreal gs h ↔
      ((fac gs a).selfDual (wAt h a) = true ∧ (fac gs b).selfDual (wAt h b) = true) ∧
      ((if (fac gs a).pseudoreal (wAt h a) then 1 else 0) +
        (if (fac gs b).pseudoreal (wAt h b) then 1 else 0)) % 2 = 1 := by
  unfold Pseudoreal numPseudo
  rw [ssum_two g.2.1 g.2.2.1 g.1 (fun x hx h1 h2 => by
    have := g.2.2.2.2.2 x hx h1 h2; unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 a g.2.1, h1 b g.2.2.1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun x hx => ?_, h3⟩
    by_cases e1 : x = a
    · subst e1; exact h1
    by_cases e2 : x = b
    · subst e2; exact h2
    have := g.2.2.2.2.2 x hx e1 e2; unfold TrivAt at this; rw [this]
    exact c7b_selfDual_zeroW _

theorem c7b_bool_pr (sa sb pa pb : Bool) :
    (sa && sb && (pa != pb)) = true ↔
      (sa = true ∧ sb = true) ∧ ((if pa then 1 else 0) + (if pb then 1 else 0)) % 2 = 1 := by
  cases sa <;> cases sb <;> cases pa <;> cases pb <;> simp

open Classical in
/-- The weight of one hyper in the effective graph. -/
noncomputable def c7b_wt (fs : List Factor) (a b : Nat) (h : SHyper) : Nat :=
  (if Gon2 (gaugeOf fs) h a b then ew (gaugeOf fs) h else 0) +
    (if V3 fs h a b ∨ V3 fs h b a then 1 else 0)

open Classical in
theorem c7b_effW_eq (fs : List Factor) (c : List SHyper) (a b : Nat) :
    effW fs c a b = lsum (c.map (c7b_wt fs a b)) := by
  unfold effW triW c7b_wt
  rw [edgeW_eq, ← Quiver.lsum_map_add]

open Classical in
theorem c7b_perm_c (fs : List Factor) (c : List SHyper) :
    c.Perm (c7b_multi fs c ++ c7b_Lc fs c) := by
  unfold c7b_multi c7b_Lc
  refine (List.perm_append_comm.trans ?_).symm
  have := List.filter_append_perm (fun h => decide (c7b_Loc fs h)) c
  simpa using this

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

omit hfs hv hc in
theorem c7b_idx_inj {x y : Nat} (hx : x < fs.length) (hqx : ¬ c7b_IsQ fs c x)
    (hy : y < fs.length) (hqy : ¬ c7b_IsQ fs c y) (e : c7b_idx fs c x = c7b_idx fs c y) :
    x = y := by
  have := (c7b_idx_spec fs c hx hqx).2
  rw [e, (c7b_idx_spec fs c hy hqy).2] at this
  exact this.symm

omit hfs hv hc in
theorem c7b_wt_local {h : SHyper} (hL : c7b_Loc fs h) (a b : Nat) : c7b_wt fs a b h = 0 := by
  obtain ⟨x, hx, -, H⟩ := hL
  have one : ∀ y z, y < (gaugeOf fs).length → z < (gaugeOf fs).length → y ≠ z →
      ¬ TrivAt (gaugeOf fs) h y → ¬ TrivAt (gaugeOf fs) h z → False := by
    intro y z hy hz hyz ny nz
    by_cases e : y = x
    · subst e; exact nz (H z hz (Ne.symm hyz))
    · exact ny (H y hy e)
  have hl := len_gaugeOf fs
  unfold c7b_wt
  rw [if_neg (fun g => one a b g.2.1 g.2.2.1 g.1 g.2.2.2.1 g.2.2.2.2.1), if_neg]
  rintro (⟨q, t⟩ | ⟨q, t⟩) <;>
    exact one _ _ (hl ▸ t.lt.1) (hl ▸ t.lt.2.1) (by have := t.1; omega) t.2.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.2.1

/-- The weight of one multi-charged hyper is its edge weight in the skeleton. -/
theorem c7b_wt_edge (G : Generic fs c) {h : SHyper} (hh : h ∈ c) (hnl : ¬ c7b_Loc fs h)
    {a b : Nat} (ha : a < fs.length) (hqa : ¬ c7b_IsQ fs c a) (hb : b < fs.length)
    (hqb : ¬ c7b_IsQ fs c b) :
    (if ((c7b_edge fs c h).a = c7b_idx fs c a ∧ (c7b_edge fs c h).b = c7b_idx fs c b) ∨
        ((c7b_edge fs c h).a = c7b_idx fs c b ∧ (c7b_edge fs c h).b = c7b_idx fs c a)
      then skEffW (c7b_sk fs c) (c7b_edge fs c h) else 0) = c7b_wt fs a b h := by
  have hl := len_gaugeOf fs
  have inj := fun {x y : Nat} hx hqx hy hqy => c7b_idx_inj (fs := fs) (c := c) (x := x) (y := y)
    hx hqx hy hqy
  by_cases ht : ∃ p q u, T3 fs h p q u
  · obtain ⟨p, q, u, t⟩ := ht
    rw [c7b_edge_t3 hfs hv hc hh t]
    have hpq := c7b_P_notQ hfs hv hc hh t
    have huq := (c7b_U_notPQ (c := c) t).1
    have hp := t.lt.1
    have hu := t.lt.2.2
    have ng : ¬ Gon2 (gaugeOf fs) h a b := by
      obtain ⟨hpq', hq, hu', hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
      exact not_gon2_three (by omega) hq hu' (by omega) hpu hqu hntp hntq hntu
    have v3 : ∀ x y, V3 fs h x y ↔ x = p ∧ y = u := by
      intro x y
      constructor
      · rintro ⟨q', t'⟩
        have := c7b_t3_same hfs hv hc hh t t'
        exact ⟨this.1, this.2.2⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨q, t⟩
    unfold c7b_wt
    rw [if_neg ng, v3, v3, Nat.zero_add]
    simp only
    by_cases e1 : (u = a ∧ p = b) ∨ (u = b ∧ p = a)
    · have e1' : (c7b_idx fs c u = c7b_idx fs c a ∧ c7b_idx fs c p = c7b_idx fs c b) ∨
          (c7b_idx fs c u = c7b_idx fs c b ∧ c7b_idx fs c p = c7b_idx fs c a) := by
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
      rw [if_pos e1', if_pos (by omega)]
      rfl
    · have e1' : ¬ ((c7b_idx fs c u = c7b_idx fs c a ∧ c7b_idx fs c p = c7b_idx fs c b) ∨
          (c7b_idx fs c u = c7b_idx fs c b ∧ c7b_idx fs c p = c7b_idx fs c a)) := by
        rintro (⟨x1, x2⟩ | ⟨x1, x2⟩)
        · exact e1 (.inl ⟨inj hu huq ha hqa x1, inj hp hpq hb hqb x2⟩)
        · exact e1 (.inr ⟨inj hu huq hb hqb x1, inj hp hpq ha hqa x2⟩)
      rw [if_neg e1', if_neg (by omega)]
  · have hg : ∃ a b, Gon2 (gaugeOf fs) h a b :=
      (c7b_cases hfs hv hc G.noTri hh hnl).resolve_left ht
    obtain ⟨a', b', g, e⟩ := c7b_edge_gon2 (c := c) ht hg
    rw [e]
    have ha' : a' < fs.length := hl ▸ g.2.1
    have hb' : b' < fs.length := hl ▸ g.2.2.1
    obtain ⟨qa, pa⟩ := c7b_gon2_notPQ hfs hv hc hh g
    obtain ⟨qb, pb⟩ := c7b_gon2_notPQ hfs hv hc hh g.symm
    have nv : ∀ x y, ¬ V3 fs h x y := fun x y ⟨q, t⟩ => ht ⟨x, q, y, t⟩
    have g2 : Gon2 (gaugeOf fs) h a b ↔ (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
      constructor
      · intro g'
        have m : ∀ v, v < (gaugeOf fs).length → ¬ TrivAt (gaugeOf fs) h v → v = a' ∨ v = b' :=
          fun v hv' hnt => Classical.byContradiction fun hn' =>
            hnt (g.2.2.2.2.2 v hv' (fun e => hn' (.inl e)) (fun e => hn' (.inr e)))
        have := m a g'.2.1 g'.2.2.2.1
        have := m b g'.2.2.1 g'.2.2.2.2.1
        have := g'.1
        have := g.1
        omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact g
        · exact g.symm
    -- the edge weight
    have hw : skEffW (c7b_sk fs c) ⟨c7b_idx fs c a', c7b_idx fs c b',
        c7b_rep (fs.getD a' .G2) (wAt h a'), c7b_rep (fs.getD b' .G2) (wAt h b'), h.half⟩ =
        ew (gaugeOf fs) h := by
      obtain ⟨ρa, ea, ma⟩ := c7b_gon2_rep hfs hv hc G hh g
      obtain ⟨ρb, eb, mb⟩ := c7b_gon2_rep hfs hv hc G hh g.symm
      have ka : kindAt (c7b_sk fs c) (c7b_idx fs c a') = c7b_kindF (fs.getD a' .G2) := by
        unfold c7b_sk; rw [c7b_setRes_kindAt, c7b_kindAt0 fs c (c7b_idx_spec fs c ha' qa).1,
          (c7b_idx_spec fs c ha' qa).2]
        unfold c7b_kind; rw [if_neg pa]
      have kb : kindAt (c7b_sk fs c) (c7b_idx fs c b') = c7b_kindF (fs.getD b' .G2) := by
        unfold c7b_sk; rw [c7b_setRes_kindAt, c7b_kindAt0 fs c (c7b_idx_spec fs c hb' qb).1,
          (c7b_idx_spec fs c hb' qb).2]
        unfold c7b_kind; rw [if_neg pb]
      obtain ⟨-, -, Sa, Pa⟩ := gon2_role_facts hfs hv hc hh g ma
      obtain ⟨-, -, Sb, Pb⟩ := gon2_role_facts hfs hv hc hh g.symm mb
      obtain ⟨sa, pa'⟩ := c7b_role_sd ea
      obtain ⟨sb, pb'⟩ := c7b_role_sd eb
      unfold skEffW ew
      simp only
      rw [ka, kb]
      cases hhalf : h.half
      · simp only [Bool.false_eq_true, if_false]
        have hpr := c7b_pseudoreal_gon2 g
        rw [fac_gaugeOf fs ha', fac_gaugeOf fs hb', Sa, Sb, Pa, Pb] at hpr
        rw [sa, sb, pa', pb']
        by_cases hP : Pseudoreal (gaugeOf fs) h
        · rw [if_pos hP, if_pos ((c7b_bool_pr _ _ _ _).mpr (hpr.mp hP))]
        · rw [if_neg hP, if_neg (fun H => hP (hpr.mpr ((c7b_bool_pr _ _ _ _).mp H)))]
      · rfl
    unfold c7b_wt
    rw [if_neg (show ¬ (V3 fs h a b ∨ V3 fs h b a) from by rintro (x | x) <;> exact nv _ _ x),
      Nat.add_zero]
    simp only
    by_cases e1 : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)
    · have e1' : (c7b_idx fs c a' = c7b_idx fs c a ∧ c7b_idx fs c b' = c7b_idx fs c b) ∨
          (c7b_idx fs c a' = c7b_idx fs c b ∧ c7b_idx fs c b' = c7b_idx fs c a) := by
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
      rw [if_pos e1', if_pos (g2.mpr e1), hw]
    · have e1' : ¬ ((c7b_idx fs c a' = c7b_idx fs c a ∧ c7b_idx fs c b' = c7b_idx fs c b) ∨
          (c7b_idx fs c a' = c7b_idx fs c b ∧ c7b_idx fs c b' = c7b_idx fs c a)) := by
        rintro (⟨x1, x2⟩ | ⟨x1, x2⟩)
        · exact e1 (.inl ⟨inj ha' qa ha hqa x1, inj hb' qb hb hqb x2⟩)
        · exact e1 (.inr ⟨inj ha' qa hb hqb x1, inj hb' qb ha hqa x2⟩)
      rw [if_neg e1', if_neg (fun x => e1 (g2.mp x))]

open Classical in
/-- **The effective graph of the skeleton** is the effective graph of the content on the
non-`q` factors. -/
theorem c7b_effAdj (G : Generic fs c) {a b : Nat} (ha : a < fs.length)
    (hqa : ¬ c7b_IsQ fs c a) (hb : b < fs.length) (hqb : ¬ c7b_IsQ fs c b) :
    effAdj (c7b_sk fs c) (c7b_idx fs c a) (c7b_idx fs c b) = effW fs c a b := by
  rw [c7b_effW_eq, Quiver.lsum_perm ((c7b_perm_c fs c).map _), List.map_append, lsum_app,
    Quiver.lsum_map_congr (c7b_Lc fs c) (g := fun _ => 0) (fun h hm => by
      unfold c7b_Lc at hm; simp only [List.mem_filter, decide_eq_true_eq] at hm
      exact c7b_wt_local hm.2 a b), Quiver.lsum_map_zero, Nat.add_zero]
  unfold effAdj
  show lsum (((c7b_multi fs c).map (c7b_edge fs c)).map _) = _
  rw [List.map_map]
  refine Quiver.lsum_map_congr _ fun h hm => ?_
  unfold c7b_multi at hm
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hm
  exact c7b_wt_edge hfs hv hc G hm.1 hm.2 ha hqa hb hqb

/-- **A generic content whose effective component at a non-isolated vertex `x₁` is a finite ADE
or affine `D̃`/`Ẽ` diagram is `InADE`** (general form: no plateau needed; the skeleton is
`c7b_sk fs c`). -/
theorem c7b_ade_tree (G : Generic fs c) {x₁ : Nat} (hnb : ∃ j, 0 < effW fs c x₁ j)
    {P : Quiver.Pattern} (hP : IsTreeADE P) {vs : List Nat} (hlen : vs.length = P.m)
    (hnd : vs.Nodup) (hmem : ∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) x₁ v)
    (hadj : ∀ i j, i < P.m → j < P.m →
      effW fs c (vs.getD i 0) (vs.getD j 0) = P.adj i j) : InADE fs c := by
  obtain ⟨hR, hB⟩ := c7b_realizes G
  have hx := c7b_reach_notQ hfs hv hc hnb (.refl x₁)
  have rch : ∀ v ∈ vs, v < fs.length ∧ ¬ c7b_IsQ fs c v :=
    fun v hv' => c7b_reach_notQ hfs hv hc hnb ((hmem v).mp hv')
  have hlen' : (c7b_sk fs c).nodes.length = (c7b_reps fs c).length := by
    unfold c7b_sk; rw [c7b_setRes_len, c7b_sk0_len]
  refine ⟨c7b_sk fs c, hB, ⟨P, hP, vs.map (c7b_idx fs c), ?_⟩, hR⟩
  have gd : ∀ i < P.m, (vs.map (c7b_idx fs c)).getD i 0 = c7b_idx fs c (vs.getD i 0) := by
    intro i hi
    have : i < vs.length := by omega
    simp [List.getD_eq_getElem?_getD, this]
  refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
  · exact Quiver.Large.nodup_map_on (fun x hx' y hy e =>
      c7b_idx_inj (rch x hx').1 (rch x hx').2 (rch y hy).1 (rch y hy).2 e) hnd
  · intro v hv'
    obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hv'
    rw [hlen']; exact (c7b_idx_spec fs c (rch x hx').1 (rch x hx').2).1
  · intro j hj
    rw [hlen'] at hj
    obtain ⟨h1, h2⟩ := c7b_φ_mem fs c hj
    have hr := c7b_conn hfs hv hc G.noTri G.conn hx.1 hx.2 h1 h2
    refine List.mem_map.mpr ⟨_, (hmem _).mpr hr, ?_⟩
    obtain ⟨i1, i2⟩ := c7b_idx_spec fs c h1 h2
    exact c7b_getD_inj (c7b_reps_nodup fs c) i1 hj i2
  · intro i j hi hj
    rw [gd i hi, gd j hj]
    have mi := rch _ (c7b_getD_mem (hlen ▸ hi))
    have mj := rch _ (c7b_getD_mem (hlen ▸ hj))
    rw [c7b_effAdj hfs hv hc G mi.1 mi.2 mj.1 mj.2]
    exact hadj i j hi hj

end Model

/-- **ADE components** (general form, for reuse): a generic content whose effective component
at a non-isolated vertex is finite or affine ADE is `InADE`, or the component is a cycle
`Ã_{m-1}` (data returned). -/
theorem c7b_compADE {fs : List Factor} {c : List SHyper} (G : Generic fs c) {x₁ : Nat}
    (hnb : ∃ j, 0 < effW fs c x₁ j) (hC : CompADE (effW fs c) x₁) :
    InADE fs c ∨ ∃ m, ∃ vs : List Nat, 0 < m ∧ vs.length = m ∧ vs.Nodup ∧
      (∀ v, v ∈ vs ↔ Quiver.Reach (effW fs c) x₁ v) ∧
      (∀ i j, i < m → j < m →
        effW fs c (vs.getD i 0) (vs.getD j 0) = (Quiver.cycle m).adj i j) := by
  obtain ⟨P, vs, hP, hlen, hnd, hmem, hadj⟩ := hC
  have tree : IsTreeADE P → InADE fs c := fun hT =>
    c7b_ade_tree G.adm G.valid G.conf G hnb hT hlen hnd hmem hadj
  rcases hP with hF | ⟨m, hm, rfl⟩ | hA
  · exact .inl (tree (.inl hF))
  · exact .inr ⟨m, vs, hm, hlen, hnd, hmem, hadj⟩
  · exact .inl (tree (.inr hA))

/-- **`ADEBridge` from the cycle case.** -/
theorem ade_bridge_of (hCy : CycleBridge) : ADEBridge := by
  intro fs c G x₁ hx₁ hpl hC
  obtain ⟨j, hj, -, -, -, hpos, -⟩ := id hpl
  rcases c7b_compADE G ⟨j, hpos⟩ hC with h | ⟨m, vs, hm, hlen, hnd, hmem, hadj⟩
  · exact .inl h
  · exact .inr (hCy fs c G x₁ hx₁ hpl m vs hm hlen hnd hmem hadj)

end Catalogue
end N2
