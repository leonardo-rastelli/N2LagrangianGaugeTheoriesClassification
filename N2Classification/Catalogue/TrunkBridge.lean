import N2Classification.Catalogue.C7ADE
import N2Classification.Catalogue.TrunkPath
import N2Classification.Catalogue.Search.TrunkEnds

/-!
# Census C7: the trunk bridge (`TrunkBridge`)

A generic content with the structure of `plateau_trunk_family` (label `6`, an `SO(8) – USp(6)`
trunk with half-hyper edges and an exotic end) realises `trunk ea eb L` for census ends `ea`
(exotic) and `eb`:

1. the label-`6` vertices of the effective graph form a path `v = z 0, u = z 1, …, z (L+1)`
   (`Catalogue/TrunkPath.lean`), every other vertex hangs from it through descending vertices;
2. with the rank `L + 7 − j` on `z j` and the clean label elsewhere, the skeleton `c7b_sk fs c`
   of the content (`Catalogue/C7Real.lean`) is a tree rooted at `v` (`TrkTree`), hence
   isomorphic to the skeleton of its extracted rooted tree (`Search/Extract.lean: trk_skMap`);
3. that rooted tree is, up to the order of the children of `v`, the spine `trk_spine A L W`
   (`Search/TrunkEnds.lean`) of the two end trees `A` (at `v`) and `W` (at `z (L+1)`);
4. both end trees satisfy the census relation `Br` (`trk_br`): their nodes are admissible, the
   labels decrease strictly, the edges are [BT] tree edges, the residuals fillable; so they are
   census ends (`trk_so8_end`, `trk_usp6_end`), `A` an exotic one by `ExoticEnd`;
5. the skeleton of the spine of the census ends is `trunk ea eb L` (`trk_toSkel_spine`).
-/

namespace N2
namespace Catalogue

open Semisimple Semisimple.Trunk Search
open Quiver (Reach)
open Quiver.CleanTrunk (TrunkV EndV DescV VTypeC)

/-! ## The skeleton of a content -/

section Basics
variable (fs : List Factor) (c : List SHyper)

theorem trk_sk_len : (c7b_sk fs c).nodes.length = (c7b_reps fs c).length := by
  unfold c7b_sk; rw [c7b_setRes_len, c7b_sk0_len]

theorem trk_sk_edges : (c7b_sk fs c).edges = (c7b_multi fs c).map (c7b_edge fs c) := rfl

theorem trk_sk_kind {i : Nat} (hi : i < (c7b_reps fs c).length) :
    kindAt (c7b_sk fs c) i = c7b_kind fs c (c7b_φ fs c i) := by
  unfold c7b_sk; rw [c7b_setRes_kindAt]; exact c7b_kindAt0 fs c hi

theorem trk_sk_res {i : Nat} (hi : i < (c7b_reps fs c).length) :
    trk_res (c7b_sk fs c) i = budget (kindAt (c7b_sk fs c) i) - load (c7b_sk fs c) i := by
  unfold trk_res c7b_sk
  rw [c7b_setRes_getD _ (by rw [c7b_sk0_len]; exact hi), c7b_setRes_kindAt, c7b_setRes_load]

theorem trk_idx_φ {i : Nat} (hi : i < (c7b_reps fs c).length) : c7b_idx fs c (c7b_φ fs c i) = i :=
  c7b_getD_inj (c7b_reps_nodup fs c) (c7b_pos_spec (c7b_getD_mem hi)).1 hi
    (c7b_pos_spec (c7b_getD_mem hi)).2

/-- Two nodes joined by an edge. -/
def TrkJ (i j : Nat) (e : Edge) : Prop := (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i)

instance (i j : Nat) (e : Edge) : Decidable (TrkJ i j e) := by unfold TrkJ; infer_instance

theorem trk_skEffW_pos (s : Skeleton) (e : Edge) : 1 ≤ skEffW s e := by
  unfold skEffW; split
  · exact Nat.le_refl _
  · split <;> omega

theorem trk_lsum_ite {α : Type} (P : α → Prop) [DecidablePred P] (w : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, 1 ≤ w a) →
      (l.filter fun a => decide (P a)).length ≤ lsum (l.map fun a => if P a then w a else 0) ∧
      (∀ a ∈ l, P a → w a ≤ lsum (l.map fun a => if P a then w a else 0)) ∧
      (0 < lsum (l.map fun a => if P a then w a else 0) → ∃ a ∈ l, P a)
  | [], _ => ⟨by simp, by simp, by simp [lsum]⟩
  | a :: l, hw => by
    obtain ⟨i1, i2, i3⟩ := trk_lsum_ite P w l fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have ha := hw a List.mem_cons_self
    simp only [List.filter_cons, List.map_cons, Quiver.lsum_cons]
    by_cases hp : P a
    · simp only [hp, decide_true, if_true, List.length_cons]
      refine ⟨by omega, fun b hb hpb => ?_, fun _ => ⟨a, List.mem_cons_self, hp⟩⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := i2 b hb hpb; omega
    · simp only [hp, decide_false, if_false, Nat.zero_add]
      refine ⟨i1, fun b hb hpb => ?_, fun h => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd hpb hp
        · exact i2 b hb hpb
      · obtain ⟨b, hb, hpb⟩ := i3 h; exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩

theorem trk_effAdj_eq (s : Skeleton) (i j : Nat) :
    effAdj s i j = lsum (s.edges.map fun e => if TrkJ i j e then skEffW s e else 0) := rfl

end Basics

section Model
variable {fs : List Factor} {c : List SHyper} (G : Generic fs c)
include G

/-- **The edges of the skeleton.** -/
theorem trk_sk_edge {e : Edge} (he : e ∈ (c7b_sk fs c).edges) :
    ∃ h ∈ c, ¬ c7b_Loc fs h ∧
    ((∃ p q u, T3 fs h p q u ∧ e = ⟨c7b_idx fs c u, c7b_idx fs c p, .F, .V, true⟩) ∨
     ((¬ ∃ p q u, T3 fs h p q u) ∧ ∃ a b, Gon2 (gaugeOf fs) h a b ∧
       e = ⟨c7b_idx fs c a, c7b_idx fs c b, c7b_rep (fs.getD a .G2) (wAt h a),
         c7b_rep (fs.getD b .G2) (wAt h b), h.half⟩)) := by
  rw [trk_sk_edges] at he
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp he
  unfold c7b_multi at hm
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hm
  refine ⟨h, hm.1, hm.2, ?_⟩
  by_cases ht : ∃ p q u, T3 fs h p q u
  · obtain ⟨p, q, u, t⟩ := ht
    exact .inl ⟨p, q, u, t, c7b_edge_t3 G.adm G.valid G.conf hm.1 t⟩
  · have hg := (c7b_cases G.adm G.valid G.conf G.noTri hm.1 hm.2).resolve_left ht
    obtain ⟨a, b, g, e⟩ := c7b_edge_gon2 (c := c) ht hg
    exact .inr ⟨ht, a, b, g, e⟩

/-- The ends of an edge are non-`q` factors adjacent in the effective graph. -/
theorem trk_sk_ends {e : Edge} (he : e ∈ (c7b_sk fs c).edges) :
    ∃ a b, e.a = c7b_idx fs c a ∧ e.b = c7b_idx fs c b ∧ a < fs.length ∧ ¬ c7b_IsQ fs c a ∧
      b < fs.length ∧ ¬ c7b_IsQ fs c b ∧ 0 < effW fs c a b := by
  have hl := len_gaugeOf fs
  obtain ⟨h, hh, -, ⟨p, q, u, t, rfl⟩ | ⟨-, a, b, g, rfl⟩⟩ := trk_sk_edge G he
  · exact ⟨u, p, rfl, rfl, t.lt.2.2, (c7b_U_notPQ (c := c) t).1, t.lt.1,
      c7b_P_notQ G.adm G.valid G.conf hh t, (c7b_effW_t3 hh t).2⟩
  · exact ⟨a, b, rfl, rfl, hl ▸ g.2.1, (c7b_gon2_notPQ G.adm G.valid G.conf hh g).1, hl ▸ g.2.2.1,
      (c7b_gon2_notPQ G.adm G.valid G.conf hh g.symm).1, c7b_effW_gon2 hh g⟩

/-- An edge at node `i` joins it to an adjacent factor. -/
theorem trk_sk_nbr {i : Nat} (hi : i < (c7b_reps fs c).length) {e : Edge}
    (he : e ∈ (c7b_sk fs c).edges) (hinc : trk_inc i e = true) :
    trk_oth i e < (c7b_reps fs c).length ∧
      0 < effW fs c (c7b_φ fs c i) (c7b_φ fs c (trk_oth i e)) := by
  obtain ⟨a, b, ea, eb, ha, hqa, hb, hqb, hab⟩ := trk_sk_ends G he
  obtain ⟨ia, φa⟩ := c7b_idx_spec fs c ha hqa
  obtain ⟨ib, φb⟩ := c7b_idx_spec fs c hb hqb
  rcases trk_ends hinc with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · rw [h2, eb, h1, ea, φa, φb]; exact ⟨ib, hab⟩
  · rw [h2, ea, h1, eb, φa, φb, effW_symm]; exact ⟨ia, hab⟩

/-- Adjacent factors are joined by an edge; with effective weight `1` by exactly one. -/
theorem trk_sk_join {a b : Nat} (ha : a < fs.length) (hqa : ¬ c7b_IsQ fs c a) (hb : b < fs.length)
    (hqb : ¬ c7b_IsQ fs c b) (hab : 0 < effW fs c a b) :
    (∃ e ∈ (c7b_sk fs c).edges, TrkJ (c7b_idx fs c a) (c7b_idx fs c b) e) ∧
    (effW fs c a b ≤ 1 →
      ((c7b_sk fs c).edges.filter fun e => decide (TrkJ (c7b_idx fs c a) (c7b_idx fs c b) e)).length
        = 1 ∧ ∀ e ∈ (c7b_sk fs c).edges, TrkJ (c7b_idx fs c a) (c7b_idx fs c b) e →
          skEffW (c7b_sk fs c) e = 1) := by
  have hE := c7b_effAdj G.adm G.valid G.conf G ha hqa hb hqb
  rw [trk_effAdj_eq] at hE
  obtain ⟨i1, i2, i3⟩ := trk_lsum_ite (TrkJ (c7b_idx fs c a) (c7b_idx fs c b))
    (skEffW (c7b_sk fs c)) (c7b_sk fs c).edges fun e _ => trk_skEffW_pos _ e
  rw [hE] at i1 i2 i3
  obtain ⟨e, he, hj⟩ := i3 hab
  refine ⟨⟨e, he, hj⟩, fun h1 => ⟨?_, fun e' he' hj' => ?_⟩⟩
  · have : 0 < ((c7b_sk fs c).edges.filter fun e =>
        decide (TrkJ (c7b_idx fs c a) (c7b_idx fs c b) e)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he, decide_eq_true hj⟩)
    omega
  · have := i2 e' he' hj'; have := trk_skEffW_pos (c7b_sk fs c) e'; omega

end Model

/-! ## Kinds, irreps and labels of the skeleton -/

theorem trk_kadmF {f : Factor} (hf : f.Adm) (hne : f ∉ [Factor.F4, .E6, .E7, .E8]) :
    KAdm (c7b_kindF f) = true := by
  cases f with
  | A n => simp only [Factor.Adm] at hf; simp [c7b_kindF, KAdm]; omega
  | B n =>
    simp only [Factor.Adm] at hf
    by_cases h : n = 2
    · subst h; rfl
    · simp [c7b_kindF, KAdm, h]; omega
  | C n => simp only [Factor.Adm] at hf; simp [c7b_kindF, KAdm]; omega
  | D n => simp only [Factor.Adm] at hf; simp [c7b_kindF, KAdm]; omega
  | G2 => rfl
  | F4 => simp at hne
  | E6 => simp at hne
  | E7 => simp at hne
  | E8 => simp at hne

theorem trk_role_mem {f : Factor} (hf : f.Adm) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    (h1 : ρ ≠ .su3Adj) (h2 : ρ ≠ .so9S) : ρ ∈ repRoles (c7b_kindF f) (c7b_rep f w) := by
  have ho := role_of_other hρ
  cases ρ with
  | suF N =>
    obtain ⟨n, rfl, rfl, hw⟩ := role_of_suF hρ
    simp only [Factor.Adm] at hf
    by_cases hn : n = 1
    · subst hn; rcases hw with rfl | rfl <;> decide
    · rcases hw with rfl | rfl <;> simp [c7b_rep, roles, c7b_repOf, c7b_kindF, repRoles, hn]
  | uspF m =>
    rcases role_of_uspF hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Factor.Adm] at hf
      by_cases hm : m = 2
      · subst hm; decide
      · simp [c7b_rep, roles, c7b_repOf, c7b_kindF, repRoles, hm]
    · decide
    · decide
  | soV N =>
    rcases role_of_soV hρ with ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, hw⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [Factor.Adm] at hf
      by_cases hn : n = 2
      · subst hn; decide
      · by_cases hn3 : n = 3
        · subst hn3; decide
        · simp [c7b_rep, roles, c7b_repOf, c7b_kindF, repRoles, hn, hn3]
    · simp only [Factor.Adm] at hf
      rcases hw with rfl | ⟨rfl, rfl | rfl⟩
      · by_cases hn : n = 4
        · subst hn; decide
        · simp [c7b_rep, roles, c7b_repOf, c7b_kindF, repRoles, hn]
      · decide
      · decide
    · decide
    · decide
    · decide
  | so7S =>
    have := ho.1 rfl; subst this
    simp [roles] at hρ; subst hρ; decide
  | so9S => exact absurd rfl h2
  | g2F =>
    have := ho.2.2.1 rfl; subst this
    simp [roles] at hρ; subst hρ; decide
  | su3Adj => exact absurd rfl h1


/-! ## Irreps at `SU(2)` and `USp(4)` -/

theorem trk_a1_adj {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles (.A 1) w) :
    c7b_rep (.A 1) w = .adj ↔ w = [2] := by
  constructor
  · intro hr
    have hm := trk_role_mem (f := .A 1) (by simp [Factor.Adm]) hρ
      (fun e => by subst e; have := (role_of_other hρ).2.2.2 rfl; cases this)
      (fun e => by subst e; have := (role_of_other hρ).2.1 rfl; cases this)
    rw [hr] at hm
    have : ρ = .soV 3 := by simpa [c7b_kindF, repRoles] using hm
    subst this
    rcases role_of_soV hρ with ⟨n, h, -⟩ | ⟨n, h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · cases h
    · cases h
    · exact h
    · cases h
    · cases h
  · rintro rfl; decide

theorem trk_u4_kind {f : Factor} (hU : isU4 f) : c7b_kindF f = .fac (.C 2) := by
  rcases hU with rfl | rfl <;> rfl

theorem trk_u4_rep {f : Factor} (hU : isU4 f) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w) :
    (c7b_rep f w = .F ↔ w = fundW f) ∧ (c7b_rep f w = .L2 ↔ w = vecW f) := by
  have hnr1 : ρ ≠ .su3Adj := fun e => by
    subst e; have := (role_of_other hρ).2.2.2 rfl; subst this; rcases hU with h | h <;> cases h
  have hnr2 : ρ ≠ .so9S := fun e => by
    subst e; have := (role_of_other hρ).2.1 rfl; subst this; rcases hU with h | h <;> cases h
  have hm := trk_role_mem (by rcases hU with rfl | rfl <;> simp [Factor.Adm]) hρ hnr1 hnr2
  rw [trk_u4_kind hU] at hm
  have hfun : c7b_rep f (fundW f) = .F := by rcases hU with rfl | rfl <;> decide
  have hvec : c7b_rep f (vecW f) = .L2 := by rcases hU with rfl | rfl <;> decide
  have hfv : fundW f ≠ vecW f := by rcases hU with rfl | rfl <;> decide
  -- the role determines the weight
  have rF : ρ = .uspF 2 → w = fundW f := by
    rintro rfl
    rcases role_of_uspF hρ with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -, rfl⟩
    · rfl
    · rcases hU with h | h <;> cases h
    · rfl
  have rV : ρ = .soV 5 → w = vecW f := by
    rintro rfl
    rcases role_of_soV hρ with ⟨n, rfl, hn, rfl⟩ | ⟨n, rfl, hn, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
      ⟨rfl, -, rfl⟩
    · rw [show n = 2 by omega]; rfl
    · omega
    · rcases hU with h | h <;> cases h
    · rcases hU with h | h <;> cases h
    · rfl
  generalize hr : c7b_rep f w = r at hm ⊢
  cases r <;> simp [repRoles] at hm
  · subst hm; have := rF rfl; subst this
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨(fun h => nomatch h), fun h => absurd h hfv⟩⟩
  · subst hm; have := rV rfl; subst this
    exact ⟨⟨(fun h => nomatch h), fun h => absurd (Eq.symm h) hfv⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem trk_uspGe2 {f : Factor} (hf : f.Adm) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    (hnr1 : ρ ≠ .su3Adj) (hnr2 : ρ ≠ .so9S) :
    uspGe2 (c7b_kindF f) (c7b_rep f w) = true ↔ ∃ m, 2 ≤ m ∧ Role.uspF m ∈ roles f w := by
  have hm := trk_role_mem hf hρ hnr1 hnr2
  constructor
  · intro h
    unfold uspGe2 at h
    split at h
    · rename_i n hk
      simp only [beq_iff_eq] at h
      rw [hk, h] at hm
      simp only [repRoles, List.mem_singleton] at hm
      subst hm
      refine ⟨n, ?_, hρ⟩
      cases f with
      | B k => simp only [c7b_kindF] at hk; split at hk <;> simp_all <;> omega
      | C k => simp only [c7b_kindF] at hk; split at hk <;> simp_all [Factor.Adm]
      | A k => simp only [c7b_kindF] at hk; split at hk <;> simp_all
      | D k => simp only [c7b_kindF] at hk; split at hk <;> simp_all
      | G2 => simp [c7b_kindF] at hk
      | F4 => simp [c7b_kindF] at hk
      | E6 => simp [c7b_kindF] at hk
      | E7 => simp [c7b_kindF] at hk
      | E8 => simp [c7b_kindF] at hk
    · cases h
  · rintro ⟨m, hm2, hu⟩
    have hm' := trk_role_mem hf hu (by simp) (by simp)
    rcases role_of_uspF hu with ⟨rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨rfl, -, -⟩
    · have hk : c7b_kindF (.C m) = .fac (.C m) := by simp [c7b_kindF]
      rw [hk] at hm' ⊢
      generalize c7b_rep (.C m) w = r at hm' ⊢
      cases r <;> simp_all [repRoles, uspGe2]
    · omega
    · have hk : c7b_kindF (.B 2) = .fac (.C 2) := rfl
      rw [hk] at hm' ⊢
      generalize c7b_rep (.B 2) w = r at hm' ⊢
      cases r <;> simp_all [repRoles, uspGe2]

section Model2
variable {fs : List Factor} {c : List SHyper} (G : Generic fs c)
include G

theorem trk_kadm {i : Nat} (hi : i < (c7b_reps fs c).length) :
    KAdm (kindAt (c7b_sk fs c) i) = true := by
  rw [trk_sk_kind fs c hi]
  unfold c7b_kind
  split
  · rfl
  · have ha := (c7b_φ_mem fs c hi).1
    exact trk_kadmF (G.adm _ (getD_mem ha)) (G.noExc _ ha)

omit G in
theorem trk_kind_P {x : Nat} (hx : x < fs.length) (hq : ¬ c7b_IsQ fs c x) (hp : c7b_IsP fs c x) :
    kindAt (c7b_sk fs c) (c7b_idx fs c x) = .so4 := by
  obtain ⟨h1, h2⟩ := c7b_idx_spec fs c hx hq
  rw [trk_sk_kind fs c h1, h2]; unfold c7b_kind; rw [if_pos hp]

omit G in
theorem trk_kind_nP {x : Nat} (hx : x < fs.length) (hq : ¬ c7b_IsQ fs c x) (hp : ¬ c7b_IsP fs c x) :
    kindAt (c7b_sk fs c) (c7b_idx fs c x) = c7b_kindF (fs.getD x .G2) := by
  obtain ⟨h1, h2⟩ := c7b_idx_spec fs c hx hq
  rw [trk_sk_kind fs c h1, h2]; unfold c7b_kind; rw [if_neg hp]

omit G in
theorem trk_multi {h : SHyper} (hh : h ∈ c) (hnl : ¬ c7b_Loc fs h) :
    c7b_edge fs c h ∈ (c7b_sk fs c).edges := by
  rw [trk_sk_edges]
  refine List.mem_map_of_mem ?_
  unfold c7b_multi
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨hh, hnl⟩

omit G in
theorem trk_t3_nloc {h : SHyper} {p q u : Nat} (t : T3 fs h p q u) : ¬ c7b_Loc fs h := by
  have hl := len_gaugeOf fs
  rintro ⟨z, -, -, H⟩
  have n1 := t.2.2.2.2.2.2.2.2.1
  have n2 := t.2.2.2.2.2.2.2.2.2.1
  by_cases e : p = z
  · subst e; exact n2 (H q (hl ▸ t.lt.2.1) (by have := t.1; omega))
  · exact n1 (H p (hl ▸ t.lt.1) e)

omit G in
theorem trk_gon2_nloc {h : SHyper} {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) : ¬ c7b_Loc fs h := by
  rintro ⟨x, -, -, H⟩
  by_cases e : a = x
  · subst e; exact g.2.2.2.2.1 (H b g.2.2.1 (Ne.symm g.1))
  · exact g.2.2.2.1 (H a g.2.1 e)

omit G in
theorem trk_gon2_nT3 {h : SHyper} {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) :
    ¬ ∃ p q u, T3 fs h p q u := by
  rintro ⟨p, q, u, t⟩
  obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
  exact not_gon2_three (by omega) hq hu (by omega) hpu hqu hntp hntq hntu g

omit G in
theorem trk_gon2_end {h : SHyper} {a b x : Nat} (g : Gon2 (gaugeOf fs) h a b)
    (hx : x < fs.length) (hnt : ¬ TrivAt (gaugeOf fs) h x) : x = a ∨ x = b := by
  have hl := len_gaugeOf fs
  refine Classical.byContradiction fun hn => hnt (g.2.2.2.2.2 x (hl ▸ hx) ?_ ?_)
  · exact fun e => hn (.inl e)
  · exact fun e => hn (.inr e)

/-- **The usage at a node** that is not a virtual `SO(4)` node: the virtual edges of the
3-gons at its `USp(4)`, and its 2-gons. -/
theorem trk_use_iff {x : Nat} (hx : x < fs.length) (hq : ¬ c7b_IsQ fs c x)
    (hp : ¬ c7b_IsP fs c x) (ent : Rep × Kind × Rep) :
    ent ∈ trk_use (c7b_sk fs c) (c7b_idx fs c x) ↔
      ((∃ h ∈ c, ∃ p q, T3 fs h p q x) ∧ ent = (.F, .so4, .V)) ∨
      (∃ h ∈ c, ∃ y, Gon2 (gaugeOf fs) h x y ∧
        ent = (c7b_rep (fs.getD x .G2) (wAt h x), c7b_kindF (fs.getD y .G2),
          c7b_rep (fs.getD y .G2) (wAt h y))) := by
  have hl := len_gaugeOf fs
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have inj := fun {a b : Nat} (ha : a < fs.length) (hqa : ¬ c7b_IsQ fs c a) (hb : b < fs.length)
    (hqb : ¬ c7b_IsQ fs c b) (e : c7b_idx fs c a = c7b_idx fs c b) =>
    c7b_idx_inj (fs := fs) (c := c) ha hqa hb hqb e
  unfold trk_use trk_incE
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hinc⟩, rfl⟩
    obtain ⟨h, hh, hnl, ⟨p', q', u', t, rfl⟩ | ⟨-, a, b, g, rfl⟩⟩ := trk_sk_edge G he
    · have hpq := c7b_P_notQ hfs hv hc hh t
      have huq := (c7b_U_notPQ (c := c) t).1
      rcases trk_ends hinc with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · have := inj hx hq t.lt.2.2 huq h1
        subst this
        refine .inl ⟨⟨h, hh, p', q', t⟩, ?_⟩
        rw [h2]
        simp [trk_hr, trk_tr, trk_kind_P t.lt.1 hpq ⟨h, hh, q', x, t⟩]
      · have := inj hx hq t.lt.1 hpq h1
        subst this
        exact absurd ⟨h, hh, q', u', t⟩ hp
    · obtain ⟨qa, pa⟩ := c7b_gon2_notPQ hfs hv hc hh g
      obtain ⟨qb, pb⟩ := c7b_gon2_notPQ hfs hv hc hh g.symm
      have ha := hl ▸ g.2.1
      have hb := hl ▸ g.2.2.1
      right
      rcases trk_ends hinc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have := inj hx hq ha qa h1
        subst this
        refine ⟨h, hh, b, g, ?_⟩
        rw [h2]
        simp [trk_hr, trk_tr, trk_kind_nP hb qb pb]
      · have := inj hx hq hb qb h1
        subst this
        refine ⟨h, hh, a, g.symm, ?_⟩
        rw [h2]
        simp [trk_hr, trk_tr, h3, trk_kind_nP ha qa pa]
  · rintro (⟨⟨h, hh, p', q', t⟩, rfl⟩ | ⟨h, hh, y, g, rfl⟩)
    · have hpq := c7b_P_notQ hfs hv hc hh t
      refine ⟨_, ⟨trk_multi hh (fun hL => ?_), ?_⟩, ?_⟩
      · obtain ⟨z, -, -, H⟩ := hL
        have n1 := t.2.2.2.2.2.2.2.2.1
        have n2 := t.2.2.2.2.2.2.2.2.2.1
        by_cases e : p' = z
        · subst e; exact n2 (H q' (hl ▸ t.lt.2.1) (by have := t.1; omega))
        · exact n1 (H p' (hl ▸ t.lt.1) e)
      · rw [c7b_edge_t3 hfs hv hc hh t]; exact trk_inc_iff.mpr (.inl rfl)
      · rw [c7b_edge_t3 hfs hv hc hh t]
        simp [trk_hr, trk_tr, trk_oth, trk_kind_P t.lt.1 hpq ⟨h, hh, q', x, t⟩]
    · obtain ⟨qy, py⟩ := c7b_gon2_notPQ hfs hv hc hh g.symm
      have hy := hl ▸ g.2.2.1
      obtain ⟨a, b, g', e⟩ := c7b_edge_gon2 (c := c) (trk_gon2_nT3 g) ⟨x, y, g⟩
      refine ⟨_, ⟨trk_multi hh (trk_gon2_nloc g), ?_⟩, ?_⟩
      · rw [e]
        rcases trk_gon2_end g' hx g.2.2.2.1 with rfl | rfl
        · exact trk_inc_iff.mpr (.inl rfl)
        · exact trk_inc_iff.mpr (.inr rfl)
      · rw [e]
        rcases trk_gon2_end g' hx g.2.2.2.1 with rfl | rfl
        · have := Gon2.unique g g'; subst this
          simp [trk_hr, trk_tr, trk_oth, trk_kind_nP hy qy py]
        · have := Gon2.unique g g'.symm; subst this
          have hne : c7b_idx fs c a ≠ c7b_idx fs c x := fun e' =>
            g.1 (inj hx hq hy qy e'.symm)
          simp [trk_hr, trk_tr, trk_oth, hne, trk_kind_nP hy qy py]

omit G in
theorem trk_rare1 {f : Factor} {w : List Nat} (h : Role.su3Adj ∈ roles f w) :
    f = .A 2 ∧ w = [1, 1] := by
  cases f <;> simp [roles] at h <;> (try split at h) <;> simp_all

omit G in
theorem trk_rare2 {f : Factor} {w : List Nat} (h : Role.so9S ∈ roles f w) :
    f = .B 4 ∧ w = [0, 0, 0, 1] := by
  cases f <;> simp [roles] at h <;> (try split at h) <;> simp_all

/-- The roles of a 2-gon (not rare). -/
theorem trk_gon2_roles {h : SHyper} (hh : h ∈ c) {x y : Nat} (g : Gon2 (gaugeOf fs) h x y) :
    ∃ ρ ∈ roles (fs.getD x .G2) (wAt h x), ρ ≠ .su3Adj ∧ ρ ≠ .so9S ∧
    ∃ ρ' ∈ roles (fs.getD y .G2) (wAt h y), ρ' ≠ .su3Adj ∧ ρ' ≠ .so9S ∧
      (btHalf ρ ρ' || btHalf ρ' ρ || (!h.half && (btFull ρ ρ' || btFull ρ' ρ))) = true := by
  have hl := len_gaugeOf fs
  obtain ⟨ρ, hρ, ρ', hρ', hcond⟩ := gon2_roles G.adm G.valid G.conf hh g
  have nr : ∀ {a b : Nat}, Gon2 (gaugeOf fs) h a b → ∀ {r : Role},
      r ∈ roles (fs.getD a .G2) (wAt h a) → r ≠ .su3Adj ∧ r ≠ .so9S := by
    intro a b g r hr
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e; obtain ⟨h1, h2⟩ := trk_rare1 hr
      exact G.noRare ⟨h, hh, a, hl ▸ g.2.1, b, hl ▸ g.2.2.1, g.1.symm, g.2.2.2.2.1, .inl ⟨h1, h2⟩⟩
    · subst e; obtain ⟨h1, h2⟩ := trk_rare2 hr
      exact G.noRare ⟨h, hh, a, hl ▸ g.2.1, b, hl ▸ g.2.2.1, g.1.symm, g.2.2.2.2.1, .inr ⟨h1, h2⟩⟩
  exact ⟨ρ, hρ, (nr g hρ).1, (nr g hρ).2, ρ', hρ', (nr g.symm hρ').1, (nr g.symm hρ').2, hcond⟩

/-- **The labels of the skeleton are the clean labels.** -/
theorem trk_lab_eq {i : Nat} (hi : i < (c7b_reps fs c).length) :
    trk_lab (c7b_sk fs c) i = Yc fs c (c7b_φ fs c i) := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  obtain ⟨hx, hq⟩ := c7b_φ_mem fs c hi
  have hi' := trk_idx_φ fs c hi
  generalize c7b_φ fs c i = x at hx hq hi' ⊢
  subst hi'
  unfold trk_lab
  by_cases hP : c7b_IsP fs c x
  · rw [trk_kind_P hx hq hP]
    obtain ⟨h, hh, q, u', t⟩ := hP
    rw [(t3_Yc hfs hv hc hh t).1]; rfl
  rw [trk_kind_nP hx hq hP]
  have huse := trk_use_iff G hx hq hP
  have hfa := hfs _ (getD_mem hx)
  by_cases fA : fs.getD x .G2 = .A 1
  · rw [(Yc_A1 fs c x fA).1]
    have key : ((trk_use (c7b_sk fs c) (c7b_idx fs c x)).any fun e => e.1 == .adj) = true ↔
        O3 fs c x := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨ent, hent, he⟩
        rcases (huse ent).mp hent with ⟨-, rfl⟩ | ⟨h, hh, y, g, rfl⟩
        · cases he
        · simp only [beq_iff_eq] at he
          obtain ⟨ρ, hρ, -⟩ := trk_gon2_roles G hh g
          rw [fA] at hρ he
          exact ⟨fA, h, hh, y, g, (trk_a1_adj hρ).mp he⟩
      · rintro ⟨-, h, hh, y, g, hw⟩
        refine ⟨_, (huse _).mpr (.inr ⟨h, hh, y, g, rfl⟩), ?_⟩
        simp only [fA, hw, beq_iff_eq]; decide
    rw [fA]
    show (if _ then 1 else 2) = _
    by_cases hO : O3 fs c x
    · rw [if_pos (key.mpr hO), if_pos hO]
    · rw [if_neg (fun h => hO (key.mp h)), if_neg hO]
  by_cases fU : isU4 (fs.getD x .G2)
  · rw [(Yc_U4 fs c x fU).1, trk_u4_kind fU]
    have kF : ((trk_use (c7b_sk fs c) (c7b_idx fs c x)).any fun e => e.1 == .F && e.2.1 != .so4)
        = true ↔ HF fs c x := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨ent, hent, he⟩
        rcases (huse ent).mp hent with ⟨-, rfl⟩ | ⟨h, hh, y, g, rfl⟩
        · cases he
        · simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨ρ, hρ, -⟩ := trk_gon2_roles G hh g
          exact ⟨fU, h, hh, y, g, ((trk_u4_rep fU hρ).1.mp he.1)⟩
      · rintro ⟨-, h, hh, y, g, hw⟩
        obtain ⟨ρ, hρ, -⟩ := trk_gon2_roles G hh g
        refine ⟨_, (huse _).mpr (.inr ⟨h, hh, y, g, rfl⟩), ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        exact ⟨(trk_u4_rep fU hρ).1.mpr hw, c7b_kindF_ne _⟩
    have kB : ((trk_use (c7b_sk fs c) (c7b_idx fs c x)).any fun e =>
        e.1 == .L2 && uspGe2 e.2.1 e.2.2) = true ↔ HB fs c x := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨ent, hent, he⟩
        rcases (huse ent).mp hent with ⟨-, rfl⟩ | ⟨h, hh, y, g, rfl⟩
        · cases he
        · simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨ρ, hρ, -, -, ρ', hρ', n1, n2, -⟩ := trk_gon2_roles G hh g
          have hy := (len_gaugeOf fs) ▸ g.2.2.1
          exact ⟨fU, h, hh, y, g, (trk_u4_rep fU hρ).2.mp he.1,
            (trk_uspGe2 (hfs _ (getD_mem hy)) hρ' n1 n2).mp he.2⟩
      · rintro ⟨-, h, hh, y, g, hw, hm⟩
        obtain ⟨ρ, hρ, -, -, ρ', hρ', n1, n2, -⟩ := trk_gon2_roles G hh g
        have hy := (len_gaugeOf fs) ▸ g.2.2.1
        refine ⟨_, (huse _).mpr (.inr ⟨h, hh, y, g, rfl⟩), ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨(trk_u4_rep fU hρ).2.mpr hw, (trk_uspGe2 (hfs _ (getD_mem hy)) hρ' n1 n2).mpr hm⟩
    have cond : (((trk_use (c7b_sk fs c) (c7b_idx fs c x)).any fun e => e.1 == .F && e.2.1 != .so4)
        && !((trk_use (c7b_sk fs c) (c7b_idx fs c x)).any fun e =>
          e.1 == .L2 && uspGe2 e.2.1 e.2.2)) = true ↔ HF fs c x ∧ ¬ HB fs c x := by
      rw [Bool.and_eq_true, Bool.not_eq_true', ← kF, ← kB]; simp
    show (if _ then 4 else 3) = _
    by_cases hc : HF fs c x ∧ ¬ HB fs c x
    · rw [if_pos (cond.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (cond.mp h)), if_neg hc]
  by_cases fG : fs.getD x .G2 = .G2
  · rw [(Yc_G2 fs c x fG).1, fG]; rfl
  rw [(Yc_gen fs c x fA fU fG).1]
  generalize hf : fs.getD x .G2 = f at fA fU fG hfa ⊢
  cases f with
  | A n =>
    simp only [Factor.Adm] at hfa
    have : n ≠ 1 := fun e => fA (by rw [e])
    simp only [c7b_kindF, Factor.ylab, Factor.isSO, Factor.vdim]
    simp [labelOf, this] <;> omega
  | B n =>
    simp only [Factor.Adm] at hfa
    have : n ≠ 2 := fun e => fU (by rw [e]; exact .inl rfl)
    simp only [c7b_kindF, Factor.ylab, Factor.isSO, Factor.vdim]
    simp [labelOf, this] <;> omega
  | C n =>
    simp only [Factor.Adm] at hfa
    have : n ≠ 2 := fun e => fU (by rw [e]; exact .inr rfl)
    simp only [c7b_kindF, Factor.ylab, Factor.isSO, Factor.vdim]
    simp [labelOf, this] <;> omega
  | D n =>
    simp only [Factor.Adm] at hfa
    simp only [c7b_kindF, Factor.ylab, Factor.isSO, Factor.vdim]
    simp [labelOf] <;> omega
  | G2 => exact absurd rfl fG
  | F4 => exact absurd (getD_mem hx) (by rw [hf]; exact fun h => G.noExc x hx (by rw [hf]; simp))
  | E6 => exact absurd (getD_mem hx) (by rw [hf]; exact fun h => G.noExc x hx (by rw [hf]; simp))
  | E7 => exact absurd (getD_mem hx) (by rw [hf]; exact fun h => G.noExc x hx (by rw [hf]; simp))
  | E8 => exact absurd (getD_mem hx) (by rw [hf]; exact fun h => G.noExc x hx (by rw [hf]; simp))

end Model2

/-! ## Kernel checks on small kinds -/

/-- The conditions of a 2-gon of a trunk content, as a test on kinds and irreps. -/
def trk_condB (ka kb : Kind) (ra rb : Rep) (h : Bool) : Bool :=
  KAdm ka && KAdm kb && ka != .so4 && kb != .so4 &&
  (repRoles ka ra).any (fun ρa => (repRoles kb rb).any fun ρb =>
    ρa != .su3Adj && ρa != .so9S && ρb != .su3Adj && ρb != .so9S &&
    (btHalf ρa ρb || btHalf ρb ρa || (!h && (btFull ρa ρb || btFull ρb ρa)))) &&
  (h || !(repSd ka ra && repSd kb rb && (repPr ka ra != repPr kb rb))) &&
  !((ka == .fac .G2 && kb == .fac (.A 3)) || (ka == .fac (.A 3) && kb == .fac .G2))

/-- The modulus of the residuals (`fillOK`). -/
def trk_fm : Kind → Nat
  | .fac (.A 1) => 1
  | .fac (.A _) => 2
  | .fac (.C _) => 1
  | .fac (.B _) => 4
  | .fac (.D _) => 4
  | .fac .G2 => 4
  | .so4 => 8
  | _ => 1

theorem trk_kernel_edge : ((kindsUpTo 6).all fun ka => (kindsUpTo 6).all fun kb =>
    allReps.all fun ra => allReps.all fun rb => [true, false].all fun h =>
      !trk_condB ka kb ra rb h || edgeOK ka kb ra rb h) = true := by
  decide +kernel

theorem trk_kernel_symm : ((kindsUpTo 6).all fun ka => (kindsUpTo 6).all fun kb =>
    allReps.all fun ra => allReps.all fun rb => [true, false].all fun h =>
      edgeOK ka kb ra rb h == edgeOK kb ka rb ra h) = true := by
  decide +kernel

theorem trk_kernel_fill : ((kindsUpTo 6).all fun k => budget k % trk_fm k == 0 &&
    (kindsUpTo 6).all fun kb => (edgeOpts k kb).all fun e =>
      cost k e.1 kb e.2.1 e.2.2 % trk_fm k == 0) = true := by
  decide +kernel

theorem trk_fillOK_of {k : Kind} {r : Nat} (hk : KAdm k = true) (hr : r % trk_fm k = 0)
    (hs : k = .so4 → r < 8) : fillOK k r = true := by
  match k, hk with
  | .fac (.A n), _ =>
    by_cases h : n = 1
    · subst h; simp [fillOK]
    · simp only [trk_fm] at hr
      simp [fillOK, h]
      omega
  | .fac (.B n), _ => simp [fillOK, trk_fm] at hr ⊢; omega
  | .fac (.C n), _ => simp [fillOK]
  | .fac (.D n), _ => simp [fillOK, trk_fm] at hr ⊢; omega
  | .fac .G2, _ => simp [fillOK, trk_fm] at hr ⊢; omega
  | .so4, _ => simp [fillOK, trk_fm] at hr ⊢; have := hs rfl; omega

theorem trk_edgeOK_symm {ka kb : Kind} (hka : ka ∈ kindsUpTo 6) (hkb : kb ∈ kindsUpTo 6)
    (ra rb : Rep) (h : Bool) : edgeOK ka kb ra rb h = edgeOK kb ka rb ra h := by
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp trk_kernel_symm _ hka) _ hkb) _ (mem_allReps ra)) _
    (mem_allReps rb)) h (by cases h <;> simp)
  simpa using this

theorem trk_cost_mod {ka kb : Kind} (hka : ka ∈ kindsUpTo 6) (hkb : kb ∈ kindsUpTo 6)
    {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    cost ka ra kb rb h % trk_fm ka = 0 := by
  have := List.all_eq_true.mp trk_kernel_fill ka hka
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have := List.all_eq_true.mp (List.all_eq_true.mp this.2 kb hkb) _ (mem_edgeOpts he)
  simpa using this

theorem trk_budget_mod {k : Kind} (hk : k ∈ kindsUpTo 6) : budget k % trk_fm k = 0 := by
  have := List.all_eq_true.mp trk_kernel_fill k hk
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

/-! ## The setting -/

/-- The trunk path of a content. -/
noncomputable abbrev trk_zz (fs : List Factor) (c : List SHyper) (v u : Nat) : Nat → Nat :=
  trk_z (effW fs c) (Yc fs c) v u

/-- **The setting of the bridge**: a generic content, the effective component of the exotic end
vertex `v` (next to the trunk vertex `u`) is everything, and its label-`6` path has `L` interior
vertices. -/
structure TrkSetup (fs : List Factor) (c : List SHyper) (v u L : Nat) : Prop where
  gen : Generic fs c
  reach : ∀ y, y < fs.length → ¬ c7b_IsQ fs c y → Reach (effW fs c) v y
  creach : ∀ y, Reach (effW fs c) v y → y < fs.length ∧ ¬ c7b_IsQ fs c y
  le6 : ∀ x, Reach (effW fs c) v x → Yc fs c x ≤ 6
  eff1 : ∀ i j, Reach (effW fs c) v i → effW fs c i j ≤ 1
  vt : ∀ x, Reach (effW fs c) v x → VTypeC fs.length (effW fs c) (Yc fs c) 6 x
  good : ∀ x, Reach (effW fs c) v x → Yc fs c x = 6 → Good (fs.getD x .G2)
  half6 : ∀ z w, Reach (effW fs c) v z → w < fs.length → 0 < effW fs c z w → Yc fs c z = 6 →
    Yc fs c w = 6 → ∃ h ∈ c, (Gon2 (gaugeOf fs) h z w ∨ Gon2 (gaugeOf fs) h w z) ∧ h.half = true
  exo : ExoticEnd fs c v u
  vu : 0 < effW fs c v u
  L1 : 1 ≤ L
  p1 : ∀ i ≤ L + 1, Yc fs c (trk_zz fs c v u i) = 6
  p2 : ∀ i ≤ L, 0 < effW fs c (trk_zz fs c v u i) (trk_zz fs c v u (i + 1))
  p3 : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → trk_zz fs c v u i = trk_zz fs c v u j → i = j
  pT : ∀ i, 1 ≤ i → i ≤ L → TrunkV fs.length (effW fs c) (Yc fs c) 6 (trk_zz fs c v u i)
  pE : EndV fs.length (effW fs c) (Yc fs c) 6 (trk_zz fs c v u (L + 1))
  nb : ∀ i ≤ L + 1, ∀ y, 0 < effW fs c (trk_zz fs c v u i) y → Yc fs c y = 6 →
    ∃ j ≤ L + 1, y = trk_zz fs c v u j ∧ (j + 1 = i ∨ j = i + 1)
  hang : ∀ y, Reach (effW fs c) v y →
    (∃ j ≤ L + 1, y = trk_zz fs c v u j) ∨ (Yc fs c y < 6 ∧ DescV fs.length (effW fs c) (Yc fs c) y)

theorem trk_setup {fs : List Factor} {c : List SHyper} (G : Generic fs c) {x₁ : Nat}
    (hx₁ : x₁ < fs.length) (TS : TrunkStructure fs c x₁) : ∃ v u L, TrkSetup fs c v u L := by
  obtain ⟨-, hle, heff, hvt, -, hgood, hhalf, v, u, hrv, hEv, hTu, hvu, hexo⟩ := TS
  have hsym : ∀ i j, effW fs c i j = effW fs c j i := effW_symm fs c
  have toX : ∀ y, Reach (effW fs c) v y → Reach (effW fs c) x₁ y := fun y hy =>
    Quiver.Large.reach_trans hrv hy
  have hqv := c7b_reach_notQ G.adm G.valid G.conf ⟨u, hvu⟩ (Reach.refl v)
  have reach : ∀ y, y < fs.length → ¬ c7b_IsQ fs c y → Reach (effW fs c) v y := fun y hy hq =>
    c7b_conn G.adm G.valid G.conf G.noTri G.conn hqv.1 hqv.2 hy hq
  have hC : ∀ x y, Reach (effW fs c) v x → 0 < effW fs c x y → Reach (effW fs c) v y :=
    fun x y hx hA => Reach.step hx hA
  obtain ⟨L, hL1, h1, h2, h3, hT, hE'⟩ := trk_path hsym (effW_supp fs c) (effW_loop fs c)
    (Reach (effW fs c) v) hC (fun x hx => hvt x (toX x hx)) (fun x hx => hle x (toX x hx))
    (Reach.refl v) hEv hTu hvu
  have nb := trk_path_nbrs hsym (effW_supp fs c) (Reach (effW fs c) v) hEv h1 h2 h3 hT hE'
  have hang := trk_hang hsym (effW_supp fs c) (Reach (effW fs c) v) hC
    (fun x hx => hvt x (toX x hx)) (fun x hx => hle x (toX x hx)) nb (fun i hi => h1 i hi)
  exact ⟨v, u, L, G, reach, fun y hy => c7b_reach_notQ G.adm G.valid G.conf ⟨u, hvu⟩ hy,
    fun x hx => hle x (toX x hx), fun i j hi => heff i j (toX i hi), fun x hx => hvt x (toX x hx),
    fun x hx => hgood x (toX x hx), fun z w hz => hhalf z w (toX z hz), hexo, hvu, hL1,
    fun i hi => (h1 i hi).2, h2, h3, hT, hE', nb, hang⟩

/-! ## The skeleton is a tree -/

/-- The rank of a node of the skeleton. -/
noncomputable def trk_rk (fs : List Factor) (c : List SHyper) (v u L : Nat) (i : Nat) : Nat :=
  trk_Rk (Yc fs c) (trk_zz fs c v u) L (c7b_φ fs c i)

section Tree
variable {fs : List Factor} {c : List SHyper} {v u L : Nat} (H : TrkSetup fs c v u L)
include H

theorem TrkSetup.rkp :
    (∀ a b, Reach (effW fs c) v a → 0 < effW fs c a b →
      trk_Rk (Yc fs c) (trk_zz fs c v u) L a ≠ trk_Rk (Yc fs c) (trk_zz fs c v u) L b) ∧
    (∀ x, Reach (effW fs c) v x → x ≠ v → ∃ p, 0 < effW fs c x p ∧
      trk_Rk (Yc fs c) (trk_zz fs c v u) L x < trk_Rk (Yc fs c) (trk_zz fs c v u) L p ∧
      ∀ y, 0 < effW fs c x y → trk_Rk (Yc fs c) (trk_zz fs c v u) L x <
        trk_Rk (Yc fs c) (trk_zz fs c v u) L y → y = p) ∧
    (∀ x, Reach (effW fs c) v x → trk_Rk (Yc fs c) (trk_zz fs c v u) L x ≤ L + 7) ∧
    trk_Rk (Yc fs c) (trk_zz fs c v u) L v = L + 7 ∧
    (∀ x, Reach (effW fs c) v x → trk_Rk (Yc fs c) (trk_zz fs c v u) L x ≤ 6 →
      (¬ ∃ j, j ≤ L + 1 ∧ trk_zz fs c v u j = x) ∨ x = trk_zz fs c v u (L + 1)) :=
  trk_Rk_props (effW_symm fs c) (effW_supp fs c) H.p3 H.p1 H.nb H.p2 H.hang

theorem TrkSetup.zreach : ∀ i ≤ L + 1, Reach (effW fs c) v (trk_zz fs c v u i) := by
  intro i
  induction i with
  | zero => intro _; exact Reach.refl v
  | succ i ih => intro hi; exact Reach.step (ih (by omega)) (H.p2 i (by omega))

theorem TrkSetup.node {i : Nat} (hi : i < (c7b_reps fs c).length) :
    c7b_φ fs c i < fs.length ∧ ¬ c7b_IsQ fs c (c7b_φ fs c i) ∧ Reach (effW fs c) v (c7b_φ fs c i) := by
  obtain ⟨h1, h2⟩ := c7b_φ_mem fs c hi
  exact ⟨h1, h2, H.reach _ h1 h2⟩

theorem TrkSetup.vnode : c7b_idx fs c v < (c7b_reps fs c).length ∧
    c7b_φ fs c (c7b_idx fs c v) = v := by
  obtain ⟨h1, h2⟩ := H.creach v (Reach.refl v)
  exact c7b_idx_spec fs c h1 h2

theorem TrkSetup.idx {x : Nat} (hx : Reach (effW fs c) v x) :
    c7b_idx fs c x < (c7b_reps fs c).length ∧ c7b_φ fs c (c7b_idx fs c x) = x := by
  obtain ⟨h1, h2⟩ := H.creach x hx
  exact c7b_idx_spec fs c h1 h2

theorem TrkSetup.rk_idx {x : Nat} (hx : Reach (effW fs c) v x) :
    trk_rk fs c v u L (c7b_idx fs c x) = trk_Rk (Yc fs c) (trk_zz fs c v u) L x := by
  unfold trk_rk; rw [(H.idx hx).2]

/-- Off the path the rank is the label. -/
theorem TrkSetup.rk_off {x : Nat} (hx : Reach (effW fs c) v x) (h6 : Yc fs c x ≠ 6) :
    trk_Rk (Yc fs c) (trk_zz fs c v u) L x = Yc fs c x := by
  refine trk_Rk_off fun ⟨j, hj, e⟩ => h6 ?_
  rw [← e]; exact H.p1 j hj

/-- **The skeleton of the content is a tree** rooted at the exotic end vertex. -/
theorem TrkSetup.tree :
    TrkTree (c7b_sk fs c) (trk_rk fs c v u L) (c7b_idx fs c v) := by
  have G := H.gen
  have hl := len_gaugeOf fs
  obtain ⟨R1, R2, R3, R4, -⟩ := H.rkp
  have hN := trk_sk_len fs c
  refine ⟨?_, fun e he => ?_, fun i hi => ?_, fun i hi hir => ?_, fun e he hlt => ?_⟩
  · rw [hN]; exact H.vnode.1
  · obtain ⟨a, b, ea, eb, ha, hqa, hb, hqb, hab⟩ := trk_sk_ends G he
    have ra := H.reach a ha hqa
    rw [ea, eb, hN, H.rk_idx ra, H.rk_idx (H.reach b hb hqb)]
    exact ⟨(c7b_idx_spec fs c ha hqa).1, (c7b_idx_spec fs c hb hqb).1, R1 a b ra hab⟩
  · rw [hN] at hi
    obtain ⟨-, -, hr⟩ := H.node hi
    unfold trk_rk; rw [H.vnode.2, R4]; exact R3 _ hr
  · rw [hN] at hi
    obtain ⟨hxl, hxq, hr⟩ := H.node hi
    have hxv : c7b_φ fs c i ≠ v := fun e => hir (by
      rw [← trk_idx_φ fs c hi, e])
    obtain ⟨p, hxp, hlt, huniq⟩ := R2 _ hr hxv
    have hrp : Reach (effW fs c) v p := Reach.step hr hxp
    obtain ⟨hpl, hpq⟩ := H.creach p hrp
    have hip : i ≠ c7b_idx fs c p := fun e => by
      have := (H.idx hrp).2; rw [← e] at this; rw [this] at hlt; omega
    have hjoin := trk_sk_join G hxl hxq hpl hpq hxp
    have e1 : trk_upE (c7b_sk fs c) (trk_rk fs c v u L) i = (c7b_sk fs c).edges.filter fun e =>
        decide (TrkJ (c7b_idx fs c (c7b_φ fs c i)) (c7b_idx fs c p) e) := by
      unfold trk_upE
      apply List.filter_congr
      intro e he
      rw [trk_idx_φ fs c hi, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hinc, hrk⟩
        obtain ⟨ho, hadj⟩ := trk_sk_nbr G hi he hinc
        have hy := H.node ho
        unfold trk_rk at hrk
        have hyp := huniq _ hadj hrk
        have : trk_oth i e = c7b_idx fs c p := by
          rw [← hyp, trk_idx_φ fs c ho]
        rcases trk_ends hinc with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
        · exact .inl ⟨h1.symm, h2 ▸ this⟩
        · exact .inr ⟨h2 ▸ this, h1.symm⟩
      · intro hj
        have hinc : trk_inc i e = true := by
          rcases hj with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact trk_inc_iff.mpr (.inl h1)
          · exact trk_inc_iff.mpr (.inr h2)
        refine ⟨hinc, ?_⟩
        have ho : trk_oth i e = c7b_idx fs c p := by
          unfold trk_oth
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1, h2]
          · rw [if_neg (by rw [h1]; exact Ne.symm hip), h1]
        rw [ho, H.rk_idx hrp]; unfold trk_rk; exact hlt
    rw [e1]
    exact (hjoin.2 (H.eff1 _ _ hr)).1
  · obtain ⟨h, hh, -, ⟨p', q', u', t, rfl⟩ | ⟨-, a, b, g, rfl⟩⟩ := trk_sk_edge G he
    · exfalso
      simp only at hlt
      have hru := H.reach u' t.lt.2.2 (c7b_U_notPQ (c := c) t).1
      have hrp := H.reach p' t.lt.1 (c7b_P_notQ G.adm G.valid G.conf hh t)
      rw [H.rk_idx hru, H.rk_idx hrp] at hlt
      have yp := (t3_Yc G.adm G.valid G.conf hh t).1
      have yu := (Yc_U4 fs c u' t.2.2.2.2.2.2.2.1).1
      have yu' : 3 ≤ Yc fs c u' := by rw [yu]; split <;> omega
      have yu'' : Yc fs c u' ≤ 4 := by rw [yu]; split <;> omega
      rw [H.rk_off hru (by omega), H.rk_off hrp (by omega)] at hlt
      omega
    · simp only
      obtain ⟨qa, pa⟩ := c7b_gon2_notPQ G.adm G.valid G.conf hh g
      obtain ⟨qb, pb⟩ := c7b_gon2_notPQ G.adm G.valid G.conf hh g.symm
      obtain ⟨ia, φa⟩ := c7b_idx_spec fs c (hl ▸ g.2.1) qa
      obtain ⟨ib, φb⟩ := c7b_idx_spec fs c (hl ▸ g.2.2.1) qb
      rw [trk_sk_kind fs c ia, trk_sk_kind fs c ib, φa, φb]
      unfold c7b_kind
      rw [if_neg pa, if_neg pb]
      exact ⟨c7b_kindF_ne _, c7b_kindF_ne _⟩


theorem TrkSetup.kind6 {i : Nat} (hi : i < (c7b_reps fs c).length) :
    kindAt (c7b_sk fs c) i ∈ kindsUpTo 6 := by
  have hk := trk_kadm H.gen hi
  refine mem_kindsUpTo hk ?_
  have := (labelOf_mem hk (trk_use (c7b_sk fs c) i)).2
  have hl : labelOf (kindAt (c7b_sk fs c) i) (trk_use (c7b_sk fs c) i) = Yc fs c (c7b_φ fs c i) :=
    trk_lab_eq H.gen hi
  have := H.le6 _ (H.node hi).2.2
  omega

/-- **Every edge of the skeleton is a tree edge** of the census. -/
theorem TrkSetup.edgeOK {e : Edge} (he : e ∈ (c7b_sk fs c).edges) :
    edgeOK (kindAt (c7b_sk fs c) e.a) (kindAt (c7b_sk fs c) e.b) e.ra e.rb e.half = true := by
  have G := H.gen
  have hl := len_gaugeOf fs
  obtain ⟨R1, -⟩ := H.rkp
  obtain ⟨h, hh, -, ⟨p', q', u', t, rfl⟩ | ⟨-, a, b, g, rfl⟩⟩ := trk_sk_edge G he
  · simp only
    rw [trk_kind_nP t.lt.2.2 (c7b_U_notPQ (c := c) t).1 (c7b_U_notPQ (c := c) t).2,
      trk_u4_kind t.2.2.2.2.2.2.2.1,
      trk_kind_P t.lt.1 (c7b_P_notQ G.adm G.valid G.conf hh t) ⟨h, hh, q', u', t⟩]
    rfl
  · simp only
    obtain ⟨qa, pa⟩ := c7b_gon2_notPQ G.adm G.valid G.conf hh g
    obtain ⟨qb, pb⟩ := c7b_gon2_notPQ G.adm G.valid G.conf hh g.symm
    have ha := hl ▸ g.2.1
    have hb := hl ▸ g.2.2.1
    have ia := (c7b_idx_spec fs c ha qa).1
    have ib := (c7b_idx_spec fs c hb qb).1
    have k6a := H.kind6 ia
    have k6b := H.kind6 ib
    rw [trk_kind_nP ha qa pa] at k6a ⊢
    rw [trk_kind_nP hb qb pb] at k6b ⊢
    have hker := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp trk_kernel_edge _ k6a) _ k6b) _
      (mem_allReps (c7b_rep (fs.getD a .G2) (wAt h a)))) _
      (mem_allReps (c7b_rep (fs.getD b .G2) (wAt h b)))) h.half (by cases h.half <;> simp)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hker
    refine hker.resolve_left ?_
    rw [Bool.eq_false_iff]
    intro hn
    apply hn
    obtain ⟨ρ, hρ, n1, n2, ρ', hρ', n1', n2', hcond⟩ := trk_gon2_roles G hh g
    have m1 := trk_role_mem (G.adm _ (getD_mem ha)) hρ n1 n2
    have m2 := trk_role_mem (G.adm _ (getD_mem hb)) hρ' n1' n2'
    -- the effective weight is one
    have hw : skEffW (c7b_sk fs c) ⟨c7b_idx fs c a, c7b_idx fs c b, c7b_rep (fs.getD a .G2) (wAt h a),
        c7b_rep (fs.getD b .G2) (wAt h b), h.half⟩ = 1 :=
      ((trk_sk_join G ha qa hb qb (c7b_effW_gon2 hh g)).2
        (H.eff1 _ _ (H.reach a ha qa))).2 _ he (.inl ⟨rfl, rfl⟩)
    unfold skEffW at hw
    simp only [trk_kind_nP ha qa pa, trk_kind_nP hb qb pb] at hw
    -- no `G₂ – SU(4)` edge
    have hng : ¬ ((c7b_kindF (fs.getD a .G2) = .fac .G2 ∧ c7b_kindF (fs.getD b .G2) = .fac (.A 3)) ∨
        (c7b_kindF (fs.getD a .G2) = .fac (.A 3) ∧ c7b_kindF (fs.getD b .G2) = .fac .G2)) := by
      have kG : ∀ {f : Factor}, c7b_kindF f = .fac .G2 → f = .G2 := by
        intro f hf; unfold c7b_kindF at hf; split at hf <;> simp_all
      have kA : ∀ {f : Factor}, c7b_kindF f = .fac (.A 3) → f = .A 3 := by
        intro f hf; unfold c7b_kindF at hf; split at hf <;> simp_all
      have y4 : ∀ {x : Nat}, (fs.getD x .G2 = .G2 ∨ fs.getD x .G2 = .A 3) → Yc fs c x = 4 := by
        intro x hx
        rcases hx with hx | hx
        · exact (Yc_G2 fs c x hx).1
        · rw [(Yc_gen fs c x (by rw [hx]; simp) (by rw [hx]; simp [isU4])
            (by rw [hx]; simp)).1, hx]; rfl
      have ra := H.reach a ha qa
      have rb := H.reach b hb qb
      intro hk
      have e4 : Yc fs c a = 4 ∧ Yc fs c b = 4 := by
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨y4 (.inl (kG h1)), y4 (.inr (kA h2))⟩
        · exact ⟨y4 (.inr (kA h1)), y4 (.inl (kG h2))⟩
      apply R1 a b ra (c7b_effW_gon2 hh g)
      rw [H.rk_off ra (by omega), H.rk_off rb (by omega)]; omega
    have c3 : ((repRoles (c7b_kindF (fs.getD a .G2)) (c7b_rep (fs.getD a .G2) (wAt h a))).any
        fun ρa => (repRoles (c7b_kindF (fs.getD b .G2)) (c7b_rep (fs.getD b .G2) (wAt h b))).any
          fun ρb => ρa != .su3Adj && ρa != .so9S && ρb != .su3Adj && ρb != .so9S &&
            (btHalf ρa ρb || btHalf ρb ρa || (!h.half && (btFull ρa ρb || btFull ρb ρa)))) = true := by
      refine List.any_eq_true.mpr ⟨ρ, m1, List.any_eq_true.mpr ⟨ρ', m2, ?_⟩⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨⟨⟨n1, n2⟩, n1'⟩, n2'⟩, hcond⟩
    have c4 : (h.half || !(repSd (c7b_kindF (fs.getD a .G2)) (c7b_rep (fs.getD a .G2) (wAt h a)) &&
        repSd (c7b_kindF (fs.getD b .G2)) (c7b_rep (fs.getD b .G2) (wAt h b)) &&
        (repPr (c7b_kindF (fs.getD a .G2)) (c7b_rep (fs.getD a .G2) (wAt h a)) !=
          repPr (c7b_kindF (fs.getD b .G2)) (c7b_rep (fs.getD b .G2) (wAt h b))))) = true := by
      cases hh' : h.half
      · simp only [hh', Bool.false_eq_true, if_false] at hw
        split at hw
        · omega
        · rename_i hc
          simp only [Bool.false_or, Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr hc
      · rfl
    have c5 : (!((c7b_kindF (fs.getD a .G2) == .fac .G2 && c7b_kindF (fs.getD b .G2) == .fac (.A 3)) ||
        (c7b_kindF (fs.getD a .G2) == .fac (.A 3) && c7b_kindF (fs.getD b .G2) == .fac .G2))) = true := by
      have hn := hng
      simp only [not_or, not_and] at hn
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq]
      refine ⟨?_, ?_⟩
      · by_cases h1 : c7b_kindF (fs.getD a .G2) = .fac .G2
        · exact .inr (hn.1 h1)
        · exact .inl h1
      · by_cases h1 : c7b_kindF (fs.getD a .G2) = .fac (.A 3)
        · exact .inr (hn.2 h1)
        · exact .inl h1
    unfold trk_condB
    rw [trk_kadmF (G.adm _ (getD_mem ha)) (G.noExc _ ha), trk_kadmF (G.adm _ (getD_mem hb)) (G.noExc _ hb),
      c3, c4, c5]
    simp [c7b_kindF_ne]


omit H in
theorem trk_lsum_dvd {m : Nat} : ∀ l : List Nat, (∀ x ∈ l, m ∣ x) → m ∣ lsum l
  | [], _ => Nat.dvd_zero _
  | x :: l, h => by
    rw [Quiver.lsum_cons]
    exact Nat.dvd_add (h x List.mem_cons_self) (trk_lsum_dvd l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The edges at a node, seen from it, are tree edges. -/
theorem TrkSetup.edgeOK_at {i : Nat} {e : Edge} (he : e ∈ trk_incE (c7b_sk fs c) i) :
    Search.edgeOK (kindAt (c7b_sk fs c) i) (kindAt (c7b_sk fs c) (trk_oth i e)) (trk_hr i e)
      (trk_tr i e) e.half = true ∧ kindAt (c7b_sk fs c) i ∈ kindsUpTo 6 ∧
      kindAt (c7b_sk fs c) (trk_oth i e) ∈ kindsUpTo 6 := by
  obtain ⟨hes, hinc⟩ := List.mem_filter.mp he
  have hok := H.edgeOK hes
  obtain ⟨ha, hb, -⟩ := H.tree.edge e hes
  rw [trk_sk_len] at ha hb
  have ka := H.kind6 ha
  have kb := H.kind6 hb
  rcases trk_ends hinc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · subst h1; rw [h2]
    simp only [trk_hr, trk_tr, if_pos rfl]
    exact ⟨hok, ka, kb⟩
  · subst h1; rw [h2]
    simp only [trk_hr, trk_tr, if_neg h3]
    exact ⟨by rw [trk_edgeOK_symm kb ka]; exact hok, kb, ka⟩

theorem TrkSetup.fill {i : Nat} (hi : i < (c7b_reps fs c).length) :
    fillOK (kindAt (c7b_sk fs c) i) (trk_res (c7b_sk fs c) i) = true := by
  have G := H.gen
  have hl : ∀ e ∈ (c7b_sk fs c).edges, e.a ≠ e.b := fun e he => H.tree.loop he
  have hk6 := H.kind6 hi
  have hB := List.all_eq_true.mp (c7b_realizes G).2 i (List.mem_range.mpr (by rw [trk_sk_len]; exact hi))
  simp only [beq_iff_eq] at hB
  have hres := trk_sk_res fs c hi
  have hload := trk_load (c7b_sk fs c) hl i
  have hdl : trk_fm (kindAt (c7b_sk fs c) i) ∣ load (c7b_sk fs c) i := by
    rw [hload]
    refine trk_lsum_dvd _ fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hok, k1, k2⟩ := H.edgeOK_at he
    exact Nat.dvd_of_mod_eq_zero (trk_cost_mod k1 k2 hok)
  have hdb := Nat.dvd_of_mod_eq_zero (trk_budget_mod hk6)
  refine trk_fillOK_of (trk_kadm G hi) ?_ fun hso => ?_
  · rw [hres]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdb hdl)
  · -- a virtual `SO(4)` node carries its `½(4,2,2)` edge
    have hP : c7b_IsP fs c (c7b_φ fs c i) := by
      have := trk_sk_kind fs c hi
      rw [hso] at this; unfold c7b_kind at this
      split at this
      · assumption
      · exact absurd this.symm (c7b_kindF_ne _)
    obtain ⟨h, hh, q, u', t⟩ := hP
    have hpq := c7b_P_notQ G.adm G.valid G.conf hh t
    have hidx := trk_idx_φ fs c hi
    have hem := trk_multi hh (trk_t3_nloc t)
    rw [c7b_edge_t3 G.adm G.valid G.conf hh t] at hem
    have hin : (⟨c7b_idx fs c u', c7b_idx fs c (c7b_φ fs c i), .F, .V, true⟩ : Edge) ∈
        trk_incE (c7b_sk fs c) i :=
      List.mem_filter.mpr ⟨hem, trk_inc_iff.mpr (.inr hidx)⟩
    have hc := lsum_le_of_mem (List.mem_map_of_mem (f := trk_cost (c7b_sk fs c) i) hin)
    rw [← hload] at hc
    have hne : c7b_idx fs c u' ≠ i := by
      intro e
      have := c7b_idx_inj (fs := fs) (c := c) t.lt.2.2 (c7b_U_notPQ (c := c) t).1 t.lt.1 hpq
        (e.trans hidx.symm)
      exact t.2.2.2.1 this.symm
    have hcost : trk_cost (c7b_sk fs c) i ⟨c7b_idx fs c u', c7b_idx fs c (c7b_φ fs c i), .F, .V, true⟩ =
        8 := by
      unfold trk_cost
      simp only [trk_hr, trk_tr, trk_oth, if_neg hne, hso]
      rw [trk_kind_nP t.lt.2.2 (c7b_U_notPQ (c := c) t).1 (c7b_U_notPQ (c := c) t).2,
        trk_u4_kind t.2.2.2.2.2.2.2.1]
      rfl
    rw [hres, hso]
    rw [hcost] at hc
    show budget .so4 - _ < 8
    simp only [budget]; omega

/-! ## The trunk -/

omit H in
theorem trk_rep_D4 {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles (.D 4) w) : c7b_rep (.D 4) w = .V := by
  have hm := trk_role_mem (f := .D 4) (by simp [Factor.Adm]) hρ (by rw [roles_D4 hρ]; simp)
    (by rw [roles_D4 hρ]; simp)
  generalize c7b_rep (.D 4) w = r at hm ⊢
  cases r <;> simp_all [repRoles, c7b_kindF]

omit H in
theorem trk_rep_C3 {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles (.C 3) w) : c7b_rep (.C 3) w = .F := by
  have hm := trk_role_mem (f := .C 3) (by simp [Factor.Adm]) hρ (by rw [roles_C3 hρ]; simp)
    (by rw [roles_C3 hρ]; simp)
  generalize c7b_rep (.C 3) w = r at hm ⊢
  cases r <;> simp_all [repRoles, c7b_kindF]

/-- The kind of a trunk factor. -/
def trk_zf (j : Nat) : Factor := if j % 2 = 0 then .D 4 else .C 3

omit H in
theorem trk_rr_zf (j : Nat) : (trk_rr j).1 = (if j % 2 = 0 then Rep.V else Rep.F) ∧
    (trk_rr j).2 = (if j % 2 = 0 then Rep.F else Rep.V) := by
  unfold trk_rr; split <;> simp_all

omit H in
theorem TrkSetup.z0 : trk_zz fs c v u 0 = v := rfl
omit H in
theorem TrkSetup.z1 : trk_zz fs c v u 1 = u := rfl

/-- The half-hyper 2-gon between consecutive trunk factors. -/
theorem TrkSetup.zgon {j : Nat} (hj : j ≤ L) : ∃ h ∈ c, Gon2 (gaugeOf fs) h (trk_zz fs c v u j)
    (trk_zz fs c v u (j + 1)) ∧ h.half = true := by
  have hl := len_gaugeOf fs
  have hA := H.p2 j hj
  obtain ⟨h, hh, g | g, hf⟩ := H.half6 _ _ (H.zreach j (by omega)) ((effW_supp fs c _ _ hA).2) hA
    (H.p1 j (by omega)) (H.p1 (j + 1) (by omega))
  · exact ⟨h, hh, g, hf⟩
  · exact ⟨h, hh, g.symm, hf⟩

/-- **The trunk factors alternate**: `SO(8)` at even, `USp(6)` at odd positions. -/
theorem TrkSetup.zkind : ∀ j ≤ L + 1, fs.getD (trk_zz fs c v u j) .G2 = trk_zf j := by
  intro j
  induction j with
  | zero => intro _; exact H.exo.2.1
  | succ j ih =>
    intro hj
    have hk := ih (by omega)
    obtain ⟨h, hh, g, hf⟩ := H.zgon (j := j) (by omega)
    obtain ⟨ρ, hρ, -, -, ρ', hρ', -, -, hcond⟩ := trk_gon2_roles H.gen hh g
    rw [hf] at hcond
    simp only [Bool.not_true, Bool.false_and, Bool.or_false, Bool.or_eq_true] at hcond
    have hg := H.good _ (H.zreach (j + 1) hj) (H.p1 (j + 1) hj)
    rw [hk] at hρ
    unfold trk_zf at hk hρ ⊢
    by_cases hp : j % 2 = 0
    · rw [if_pos hp] at hρ
      rw [if_neg (by omega)]
      have := roles_D4 hρ; subst this
      rcases hg with hg | hg
      · exact hg
      · rw [hg] at hρ'; have := roles_D4 hρ'; subst this; simp [btHalf] at hcond
    · rw [if_neg hp] at hρ
      rw [if_pos (by omega)]
      have := roles_C3 hρ; subst this
      rcases hg with hg | hg
      · rw [hg] at hρ'; have := roles_C3 hρ'; subst this; simp [btHalf] at hcond
      · exact hg

theorem TrkSetup.zlt {j : Nat} (hj : j ≤ L + 1) :
    trk_zz fs c v u j < fs.length ∧ ¬ c7b_IsQ fs c (trk_zz fs c v u j) :=
  H.creach _ (H.zreach j hj)

theorem TrkSetup.znP {j : Nat} (hj : j ≤ L + 1) : ¬ c7b_IsP fs c (trk_zz fs c v u j) := by
  rintro ⟨h, hh, q, u', t⟩
  have := t.2.2.2.2.2.1
  rw [H.zkind j hj] at this; unfold trk_zf at this; split at this <;> cases this

theorem TrkSetup.zkindAt {j : Nat} (hj : j ≤ L + 1) :
    kindAt (c7b_sk fs c) (c7b_idx fs c (trk_zz fs c v u j)) = .fac (trk_zf j) := by
  rw [trk_kind_nP (H.zlt hj).1 (H.zlt hj).2 (H.znP hj), H.zkind j hj]
  unfold trk_zf; split <;> rfl

/-- **The trunk edges.** -/
theorem TrkSetup.tedge {j : Nat} (hj : j ≤ L) : ∃ e ∈ (c7b_sk fs c).edges,
    TrkJ (c7b_idx fs c (trk_zz fs c v u j)) (c7b_idx fs c (trk_zz fs c v u (j + 1))) e ∧
    e.half = true ∧ trk_hr (c7b_idx fs c (trk_zz fs c v u j)) e = (trk_rr j).1 ∧
    trk_tr (c7b_idx fs c (trk_zz fs c v u j)) e = (trk_rr j).2 ∧
    ((c7b_sk fs c).edges.filter fun e => decide (TrkJ (c7b_idx fs c (trk_zz fs c v u j))
      (c7b_idx fs c (trk_zz fs c v u (j + 1))) e)).length = 1 := by
  have G := H.gen
  have hl := len_gaugeOf fs
  obtain ⟨h, hh, g, hf⟩ := H.zgon hj
  obtain ⟨ha, hqa⟩ := H.zlt (j := j) (by omega)
  obtain ⟨hb, hqb⟩ := H.zlt (j := j + 1) (by omega)
  have kj := H.zkind j (by omega)
  have kj1 := H.zkind (j + 1) (by omega)
  obtain ⟨ρ, hρ, -, -, ρ', hρ', -⟩ := trk_gon2_roles G hh g
  have rep : ∀ {k : Nat} {w : List Nat} {ρ : Role}, ρ ∈ roles (trk_zf k) w →
      c7b_rep (trk_zf k) w = if k % 2 = 0 then Rep.V else Rep.F := by
    intro k w ρ hρ
    unfold trk_zf at hρ ⊢
    split
    · rename_i hk; rw [if_pos hk] at hρ; exact trk_rep_D4 hρ
    · rename_i hk; rw [if_neg hk] at hρ; exact trk_rep_C3 hρ
  rw [kj] at hρ; rw [kj1] at hρ'
  have r1 := rep hρ
  have r2 := rep hρ'
  have hne : c7b_idx fs c (trk_zz fs c v u (j + 1)) ≠ c7b_idx fs c (trk_zz fs c v u j) := fun e =>
    g.1 (c7b_idx_inj ha hqa hb hqb e.symm)
  obtain ⟨a', b', g', e⟩ := c7b_edge_gon2 (c := c) (trk_gon2_nT3 g) ⟨_, _, g⟩
  have hem := trk_multi hh (trk_gon2_nloc g)
  rw [e] at hem
  refine ⟨_, hem, ?_, hf, ?_⟩
  · rcases trk_gon2_end g' ha g.2.2.2.1 with rfl | rfl
    · have := Gon2.unique g g'; rw [this]; exact .inl ⟨rfl, rfl⟩
    · have := Gon2.unique g g'.symm; rw [this]; exact .inr ⟨rfl, rfl⟩
  · have hjoin := (trk_sk_join G ha hqa hb hqb (H.p2 j hj)).2 (H.eff1 _ _ (H.zreach j (by omega)))
    obtain ⟨rr1, rr2⟩ := trk_rr_zf j
    have p1 : (if (j + 1) % 2 = 0 then Rep.V else Rep.F) = (if j % 2 = 0 then Rep.F else Rep.V) := by
      by_cases hp : j % 2 = 0
      · rw [if_pos hp, if_neg (by omega)]
      · rw [if_neg hp, if_pos (by omega)]
    rcases trk_gon2_end g' ha g.2.2.2.1 with rfl | rfl
    · have := Gon2.unique g g'; subst this
      simp only [trk_hr, trk_tr, if_pos rfl]
      rw [kj, kj1, r1, r2, rr1, rr2, p1]
      exact ⟨rfl, rfl, hjoin.1⟩
    · have := Gon2.unique g g'.symm; subst this
      simp only [trk_hr, trk_tr, if_neg hne]
      rw [kj, kj1, r1, r2, rr1, rr2, p1]
      exact ⟨rfl, rfl, hjoin.1⟩

omit H in
theorem trk_oth_J {i j : Nat} {e : Edge} (hj : TrkJ i j e) (hne : i ≠ j) :
    trk_inc i e = true ∧ trk_oth i e = j := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨trk_inc_iff.mpr (.inl h1), by simp [trk_oth, h1, h2]⟩
  · refine ⟨trk_inc_iff.mpr (.inr h2), ?_⟩
    simp only [trk_oth]; rw [if_neg (by rw [h1]; exact Ne.symm hne), h1]

omit H in
theorem trk_J_of {i : Nat} {e : Edge} (hi : trk_inc i e = true) : TrkJ i (trk_oth i e) e := by
  rcases trk_ends hi with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · rw [h2]; exact .inl ⟨h1.symm, rfl⟩
  · rw [h2]; exact .inr ⟨rfl, h1.symm⟩

omit H in
theorem trk_filter_one {l : List Edge} {P : Edge → Bool} (h : (l.filter P).length = 1) {e : Edge}
    (he : e ∈ l) (hp : P e = true) : l.filter P = [e] := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  have : e ∈ l.filter P := List.mem_filter.mpr ⟨he, hp⟩
  rw [ha, List.mem_singleton] at this
  rw [ha, this]

/-- **An interior trunk vertex**: one child (the next trunk vertex), label `6`, residual `0`. -/
theorem TrkSetup.inner {k : Nat} (hk1 : 1 ≤ k) (hkL : k ≤ L) (f : Nat) :
    trk_ext (c7b_sk fs c) (f + 1) (c7b_idx fs c (trk_zz fs c v u k))
      (c7b_idx fs c (trk_zz fs c v u (k - 1))) =
    .node (.fac (trk_zf k)) 6 0 [((trk_rr k).1, (trk_rr k).2, true,
      trk_ext (c7b_sk fs c) f (c7b_idx fs c (trk_zz fs c v u (k + 1)))
        (c7b_idx fs c (trk_zz fs c v u k)))] := by
  have G := H.gen
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- the three trunk factors
  obtain ⟨h0, q0⟩ := H.zlt (j := k') (by omega)
  obtain ⟨h1, q1⟩ := H.zlt (j := k' + 1) (by omega)
  obtain ⟨h2, q2⟩ := H.zlt (j := k' + 2) (by omega)
  have i1 := (c7b_idx_spec fs c h1 q1).1
  have inj := fun {a b : Nat} (ha : a ≤ L + 1) (hb : b ≤ L + 1)
    (e : c7b_idx fs c (trk_zz fs c v u a) = c7b_idx fs c (trk_zz fs c v u b)) =>
    H.p3 a b ha hb (c7b_idx_inj (H.zlt ha).1 (H.zlt ha).2 (H.zlt hb).1 (H.zlt hb).2 e)
  have φ1 := (c7b_idx_spec fs c h1 q1).2
  have k0 := H.zkindAt (j := k') (by omega)
  have k1 := H.zkindAt (j := k' + 1) (by omega)
  have k2 := H.zkindAt (j := k' + 1 + 1) (by omega)
  obtain ⟨e₁, he₁, hj₁, hf₁, hr₁, ht₁, hc₁⟩ := H.tedge (j := k' + 1) (by omega)
  obtain ⟨e₀, he₀, hj₀, hf₀, hr₀, ht₀, hc₀⟩ := H.tedge (j := k') (by omega)
  have hinj := @inj
  generalize hi_eq : c7b_idx fs c (trk_zz fs c v u (k' + 1)) = i at *
  generalize hp_eq : c7b_idx fs c (trk_zz fs c v u k') = p at *
  generalize hq_eq : c7b_idx fs c (trk_zz fs c v u (k' + 1 + 1)) = q at *
  have hip : i ≠ p := fun e => by
    have := inj (a := k' + 1) (b := k') (by omega) (by omega) (by rw [hi_eq, hp_eq]; exact e); omega
  have hiq : i ≠ q := fun e => by
    have := inj (a := k' + 1) (b := k' + 1 + 1) (by omega) (by omega) (by rw [hi_eq, hq_eq]; exact e)
    omega
  have hpq : p ≠ q := fun e => by
    have := inj (a := k') (b := k' + 1 + 1) (by omega) (by omega) (by rw [hp_eq, hq_eq]; exact e)
    omega
  -- its neighbours
  have hT := H.pT (k' + 1) (by omega) (by omega)
  have a0 : 0 < effW fs c (trk_zz fs c v u (k' + 1)) (trk_zz fs c v u k') := by
    rw [effW_symm]; exact H.p2 k' (by omega)
  have a2 := H.p2 (k' + 1) (by omega)
  have zne : trk_zz fs c v u k' ≠ trk_zz fs c v u (k' + 2) := fun e => by
    have := H.p3 _ _ (by omega) (by omega) e; omega
  have nbrs := trk_trunk_nbrs hT (effW_supp fs c) a0 a2 zne
  -- the edges at `i`
  have oth_of : ∀ e ∈ (c7b_sk fs c).edges, trk_inc i e = true → trk_oth i e = p ∨ trk_oth i e = q := by
    intro e he hinc
    obtain ⟨ho, hadj⟩ := trk_sk_nbr G i1 he hinc
    rw [φ1] at hadj
    have hφ := trk_idx_φ fs c ho
    rcases nbrs _ hadj with e1 | e1
    · left; rw [← hφ, e1, hp_eq]
    · right; rw [← hφ, e1, hq_eq]
  have hch : trk_ch (c7b_sk fs c) i p = [e₁] := by
    have : trk_ch (c7b_sk fs c) i p = (c7b_sk fs c).edges.filter fun e => decide (TrkJ i q e) := by
      unfold trk_ch
      apply List.filter_congr
      intro e he
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨hinc, hne⟩
        rcases oth_of e he hinc with h | h
        · exact absurd h hne
        · rw [← h]; exact trk_J_of hinc
      · intro hj
        obtain ⟨hinc, ho⟩ := trk_oth_J hj hiq
        exact ⟨hinc, by rw [ho]; exact Ne.symm hpq⟩
    rw [this]
    exact trk_filter_one hc₁ he₁ (decide_eq_true hj₁)
  have hoth₁ : trk_oth i e₁ = q := (trk_oth_J hj₁ hiq).2
  -- the residual
  have hres : trk_res (c7b_sk fs c) i = 0 := by
    rw [trk_sk_res fs c i1]
    have hl : ∀ e ∈ (c7b_sk fs c).edges, e.a ≠ e.b := fun e he => H.tree.loop he
    rw [trk_load _ hl]
    have hp' := List.filter_append_perm (fun e => decide (trk_oth i e = p)) (trk_incE (c7b_sk fs c) i)
    have f1 : (trk_incE (c7b_sk fs c) i).filter (fun e => decide (trk_oth i e = p)) = [e₀] := by
      have : (trk_incE (c7b_sk fs c) i).filter (fun e => decide (trk_oth i e = p)) =
          (c7b_sk fs c).edges.filter fun e => decide (TrkJ p i e) := by
        unfold trk_incE; rw [List.filter_filter]
        apply List.filter_congr
        intro e he
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨ho, hinc⟩
          have := trk_J_of hinc; rw [ho] at this
          rcases this with ⟨a, b⟩ | ⟨a, b⟩
          · exact .inr ⟨a, b⟩
          · exact .inl ⟨a, b⟩
        · intro hj
          have hj' : TrkJ i p e := by rcases hj with ⟨a, b⟩ | ⟨a, b⟩; exact .inr ⟨a, b⟩; exact .inl ⟨a, b⟩
          obtain ⟨hinc, ho⟩ := trk_oth_J hj' hip
          exact ⟨ho, hinc⟩
      rw [this]
      exact trk_filter_one hc₀ he₀ (decide_eq_true hj₀)
    have f2 : (trk_incE (c7b_sk fs c) i).filter (fun e => !decide (trk_oth i e = p)) = [e₁] := by
      rw [← hch]; unfold trk_incE trk_ch; rw [List.filter_filter]
      apply List.filter_congr; intro e _
      cases trk_inc i e <;> by_cases h : trk_oth i e = p <;> simp [h]
    rw [f1, f2] at hp'
    rw [Search.lsum_perm' (hp'.symm.map _)]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Quiver.lsum_cons]
    -- the two costs
    have hab₀ := H.tree.loop he₀
    have hinc₀ : trk_inc p e₀ = true := (trk_oth_J hj₀ (Ne.symm hip)).1
    have ho₀ : trk_oth p e₀ = i := (trk_oth_J hj₀ (Ne.symm hip)).2
    have hh := trk_hr_oth hab₀ hinc₀
    rw [ho₀] at hh
    have hoi₀ : trk_oth i e₀ = p := by rw [← ho₀, trk_oth_oth hab₀ hinc₀]
    unfold trk_cost
    rw [hh.1, hh.2, hoi₀, hoth₁, hr₁, ht₁, hf₀, hf₁, ht₀, hr₀, k0, k1, k2]
    by_cases hp0 : k' % 2 = 0
    · have e1 : (k' + 1) % 2 = 1 := by omega
      have e2 : (k' + 1 + 1) % 2 = 0 := by omega
      simp [trk_zf, trk_rr, hp0, e1, e2, cost, budget, ell, dim, lsum]
    · have e1 : (k' + 1) % 2 = 0 := by omega
      have e2 : (k' + 1 + 1) % 2 = 1 := by omega
      simp [trk_zf, trk_rr, hp0, e1, e2, cost, budget, ell, dim, lsum]
  rw [trk_ext_succ, hch, hres, k1, trk_lab_eq G i1, φ1, H.p1 (k' + 1) (by omega)]
  simp only [List.map_cons, List.map_nil, hr₁, ht₁, hf₁, hoth₁]

omit H in
theorem trk_midK_zf {k : Nat} (hk : 1 ≤ k) : trk_midK (k - 1) = .fac (trk_zf k) := by
  unfold trk_midK trk_zf
  by_cases h : k % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]

/-- **The chain of trunk vertices** below `u` in the extracted tree. -/
theorem TrkSetup.chain : ∀ m ≤ L,
    trk_ext (c7b_sk fs c) (7 + m) (c7b_idx fs c (trk_zz fs c v u (L + 1 - m)))
      (c7b_idx fs c (trk_zz fs c v u (L - m))) =
    trk_chain (trk_ext (c7b_sk fs c) 7 (c7b_idx fs c (trk_zz fs c v u (L + 1)))
      (c7b_idx fs c (trk_zz fs c v u L))) m (L - m) := by
  intro m
  induction m with
  | zero => intro _; simp [trk_chain]
  | succ m ih =>
    intro hm
    obtain ⟨k, hk⟩ : ∃ k, L - m = k + 1 := ⟨L - m - 1, by omega⟩
    have e1 : L + 1 - (m + 1) = k + 1 := by omega
    have e2 : L - (m + 1) = k := by omega
    have e3 : L + 1 - m = k + 1 + 1 := by omega
    rw [e1, e2, show 7 + (m + 1) = (7 + m) + 1 by omega]
    have hin := H.inner (k := k + 1) (by omega) (by omega) (7 + m)
    simp only [Nat.add_sub_cancel] at hin
    rw [hin]
    have ih' := ih (by omega)
    rw [e3, hk] at ih'
    rw [ih']
    simp only [trk_chain]
    rw [← trk_midK_zf (k := k + 1) (by omega)]
    simp

/-- The root edges: those to the end tree at `v`, and the trunk edge to `u`. -/
theorem TrkSetup.root_ch {e₀ : Edge} (he₀ : e₀ ∈ (c7b_sk fs c).edges)
    (hj₀ : TrkJ (c7b_idx fs c v) (c7b_idx fs c u) e₀)
    (hc₀ : ((c7b_sk fs c).edges.filter fun e =>
      decide (TrkJ (c7b_idx fs c v) (c7b_idx fs c u) e)).length = 1) :
    (trk_incE (c7b_sk fs c) (c7b_idx fs c v)).Perm
      (e₀ :: trk_ch (c7b_sk fs c) (c7b_idx fs c v) (c7b_idx fs c u)) ∧
    trk_ch (c7b_sk fs c) (c7b_idx fs c v) (c7b_sk fs c).nodes.length =
      trk_incE (c7b_sk fs c) (c7b_idx fs c v) := by
  have T := H.tree
  have hvu : c7b_idx fs c v ≠ c7b_idx fs c u := fun e => by
    have := H.p3 0 1 (by omega) (by omega)
      (c7b_idx_inj (H.zlt (j := 0) (by omega)).1 (H.zlt (j := 0) (by omega)).2
        (H.zlt (j := 1) (by omega)).1 (H.zlt (j := 1) (by omega)).2 e)
    omega
  refine ⟨?_, ?_⟩
  · have hp' := List.filter_append_perm (fun e => decide (trk_oth (c7b_idx fs c v) e =
      c7b_idx fs c u)) (trk_incE (c7b_sk fs c) (c7b_idx fs c v))
    have f1 : (trk_incE (c7b_sk fs c) (c7b_idx fs c v)).filter
        (fun e => decide (trk_oth (c7b_idx fs c v) e = c7b_idx fs c u)) = [e₀] := by
      refine trk_filter_one ?_ (List.mem_filter.mpr ⟨he₀, (trk_oth_J hj₀ hvu).1⟩)
        (decide_eq_true (trk_oth_J hj₀ hvu).2)
      rw [← hc₀]; congr 1
      unfold trk_incE; rw [List.filter_filter]
      apply List.filter_congr; intro e _
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨ho, hi⟩; rw [← ho]; exact trk_J_of hi
      · intro hj; obtain ⟨hi, ho⟩ := trk_oth_J hj hvu; exact ⟨ho, hi⟩
    have f2 : (trk_incE (c7b_sk fs c) (c7b_idx fs c v)).filter
        (fun e => !decide (trk_oth (c7b_idx fs c v) e = c7b_idx fs c u)) =
        trk_ch (c7b_sk fs c) (c7b_idx fs c v) (c7b_idx fs c u) := by
      unfold trk_incE trk_ch; rw [List.filter_filter]
      apply List.filter_congr; intro e _
      cases trk_inc (c7b_idx fs c v) e <;>
        by_cases h : trk_oth (c7b_idx fs c v) e = c7b_idx fs c u <;> simp [h]
    rw [f1, f2] at hp'
    exact hp'.symm
  · unfold trk_ch trk_incE
    apply List.filter_congr; intro e he
    by_cases hi : trk_inc (c7b_idx fs c v) e = true
    · have := (T.inc he hi).2.1
      simp only [hi, Bool.true_and, bne_iff_ne, ne_eq]
      omega
    · simp [Bool.eq_false_iff.mpr hi]

/-- On the end trees the rank is the label. -/
theorem TrkSetup.rk_lab {i : Nat} (hi : i < (c7b_reps fs c).length)
    (h6 : trk_rk fs c v u L i ≤ 6) : Yc fs c (c7b_φ fs c i) = trk_rk fs c v u L i := by
  obtain ⟨-, -, -, -, R5⟩ := H.rkp
  have hr := (H.node hi).2.2
  rcases R5 _ hr h6 with hoff | he
  · unfold trk_rk; rw [trk_Rk_off hoff]
  · unfold trk_rk; rw [he, trk_Rk_z H.p3 (Nat.le_refl _), H.p1 (L + 1) (Nat.le_refl _)]; omega

/-- The subtrees hanging from the ends. -/
def TrkQ (fs : List Factor) (c : List SHyper) (v u L : Nat) (i p : Nat) : Prop :=
  i < (c7b_reps fs c).length ∧ ((i = c7b_idx fs c v ∧ p = c7b_idx fs c u) ∨
    (i ≠ c7b_idx fs c v ∧ p = trk_par (c7b_sk fs c) (trk_rk fs c v u L) i ∧
      trk_rk fs c v u L i ≤ 6))

/-- **The end trees satisfy the hypotheses of `trk_br`.** -/
theorem TrkSetup.Q_ok (i p : Nat) (hQ : TrkQ fs c v u L i p) :
    KAdm (kindAt (c7b_sk fs c) i) = true ∧ fillOK (kindAt (c7b_sk fs c) i) (trk_res (c7b_sk fs c) i)
      = true ∧
    ∀ e ∈ trk_ch (c7b_sk fs c) i p, TrkQ fs c v u L (trk_oth i e) i ∧
      trk_lab (c7b_sk fs c) (trk_oth i e) < trk_lab (c7b_sk fs c) i ∧
      (∃ e₀, TrkOne (c7b_sk fs c) (trk_oth i e) i e₀) ∧
      Search.edgeOK (kindAt (c7b_sk fs c) i) (kindAt (c7b_sk fs c) (trk_oth i e)) (trk_hr i e)
        (trk_tr i e) e.half = true := by
  have T := H.tree
  have G := H.gen
  have hN := trk_sk_len fs c
  obtain ⟨hi, hcase⟩ := hQ
  refine ⟨trk_kadm G hi, H.fill hi, fun e he => ?_⟩
  have hinc : trk_inc i e = true := by
    have := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true] at this; exact this.1
  have hes := (List.mem_filter.mp he).1
  -- `e` goes down
  have hdown : e ∈ trk_down (c7b_sk fs c) (trk_rk fs c v u L) i := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hr, rfl, -⟩
    · refine trk_mem_down.mpr ⟨hes, hinc, ?_⟩
      obtain ⟨-, ho, hne⟩ := T.inc hes hinc
      have := T.bound _ ho; omega
    · rw [← T.ch_down (by rw [hN]; exact hi) (.inr ⟨hr, rfl⟩)]; exact he
  obtain ⟨hcr, hcp, hlt, hc, -⟩ := T.child hdown
  rw [hN] at hc
  -- the child is on an end tree
  have h6 : trk_rk fs c v u L (trk_oth i e) ≤ 6 ∧
      (i = c7b_idx fs c v → trk_rk fs c v u L (trk_oth i e) < 6) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hr, -, hle⟩
    · have hne : trk_oth (c7b_idx fs c v) e ≠ c7b_idx fs c u := by
        have := (List.mem_filter.mp he).2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this; exact this.2
      obtain ⟨-, hadj⟩ := trk_sk_nbr G hi hes hinc
      rw [H.vnode.2] at hadj
      have hy := H.node hc
      have hy6 : Yc fs c (c7b_φ fs c (trk_oth (c7b_idx fs c v) e)) ≠ 6 := by
        intro h6
        obtain ⟨j, hj, e1, e2⟩ := H.nb 0 (by omega) _ hadj h6
        have hj1 : j = 1 := by omega
        subst hj1
        apply hne
        rw [← trk_idx_φ fs c hc, e1]; rfl
      unfold trk_rk
      rw [H.rk_off hy.2.2 hy6]
      have := H.le6 _ hy.2.2
      exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun h => absurd h hr⟩
  refine ⟨⟨hc, .inr ⟨hcr, hcp.symm, h6.1⟩⟩, ?_, ?_, ?_⟩
  · rw [trk_lab_eq G hc, trk_lab_eq G hi, H.rk_lab hc h6.1]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨hr, -, hle⟩
    · rw [H.vnode.2, ← TrkSetup.z0 (fs := fs) (c := c) (v := v) (u := u), H.p1 0 (by omega)]; exact h6.2 rfl
    · rw [H.rk_lab hi hle]; exact hlt
  · obtain ⟨e₀, -, one⟩ := T.one (by rw [hN]; exact hc) hcr
    rw [hcp] at one
    exact ⟨e₀, one⟩
  · exact (H.edgeOK_at (List.mem_filter.mpr ⟨hes, hinc⟩)).1

theorem TrkSetup.lab_end {j : Nat} (hj : j ≤ L + 1) :
    trk_lab (c7b_sk fs c) (c7b_idx fs c (trk_zz fs c v u j)) = 6 := by
  have hi := (H.idx (H.zreach j hj)).1
  rw [trk_lab_eq H.gen hi, (H.idx (H.zreach j hj)).2, H.p1 j hj]

theorem TrkSetup.zidx_ne {i j : Nat} (hi : i ≤ L + 1) (hj : j ≤ L + 1) (hij : i ≠ j) :
    c7b_idx fs c (trk_zz fs c v u i) ≠ c7b_idx fs c (trk_zz fs c v u j) := fun e =>
  hij (H.p3 i j hi hj (c7b_idx_inj (H.zlt hi).1 (H.zlt hi).2 (H.zlt hj).1 (H.zlt hj).2 e))

theorem TrkSetup.hB : budgetOK (c7b_sk fs c) = true := (c7b_realizes H.gen).2

theorem TrkSetup.hw : ∀ e ∈ (c7b_sk fs c).edges,
    e.a < (c7b_sk fs c).nodes.length ∧ e.b < (c7b_sk fs c).nodes.length :=
  fun e he => ⟨(H.tree.edge e he).1, (H.tree.edge e he).2.1⟩

/-- **The end tree at `v` satisfies `Br`** (an `SO(8)` end). -/
theorem TrkSetup.brA : Br (L + 8) so8End
    (trk_ext (c7b_sk fs c) (L + 8) (c7b_idx fs c v) (c7b_idx fs c u)) := by
  have T := H.tree
  obtain ⟨e₀, he₀, hj₀, hf₀, hr₀, ht₀, hc₀⟩ := H.tedge (j := 0) (by omega)
  have hne := H.zidx_ne (i := 0) (j := 1) (by omega) (by omega) (by omega)
  have k0 := H.zkindAt (j := 0) (by omega)
  have k1 := H.zkindAt (j := 1) (by omega)
  have l0 := H.lab_end (j := 0) (by omega)
  have hq : TrkQ fs c v u L (c7b_idx fs c v) (c7b_idx fs c u) := ⟨H.vnode.1, .inl ⟨rfl, rfl⟩⟩
  rw [TrkSetup.z0] at l0
  refine trk_br (c7b_sk fs c) H.hB (fun e he => T.loop he) H.hw (TrkQ fs c v u L)
    (fun i p hq => H.Q_ok i p hq) (L + 8) _ _ so8End (by omega) hq ?_
  rw [TrkSetup.z0] at k0 hne hj₀ hr₀ ht₀ hc₀
  rw [TrkSetup.z1] at k1 hne hj₀ hc₀
  refine ⟨by rw [k0]; rfl, e₀, ⟨he₀, (trk_oth_J hj₀ hne).1, (trk_oth_J hj₀ hne).2,
    (H.root_ch he₀ hj₀ hc₀).1⟩, ?_, ?_, by rw [l0]; rfl⟩
  · rw [hr₀, ht₀, k1]; rfl
  · rw [hr₀, ht₀, k0, k1, hf₀]; rfl

/-- The state of the far end. -/
def trk_stW (L : Nat) : St := if L % 2 = 1 then so8End else usp6End

/-- **The end tree at `z (L+1)` satisfies `Br`.** -/
theorem TrkSetup.brW : Br 7 (trk_stW L)
    (trk_ext (c7b_sk fs c) 7 (c7b_idx fs c (trk_zz fs c v u (L + 1)))
      (c7b_idx fs c (trk_zz fs c v u L))) := by
  have T := H.tree
  have hN := trk_sk_len fs c
  obtain ⟨e₀, he₀, hj₀, hf₀, hr₀, ht₀, hc₀⟩ := H.tedge (j := L) (Nat.le_refl _)
  have hne := H.zidx_ne (i := L + 1) (j := L) (by omega) (by omega) (by omega)
  have kL := H.zkindAt (j := L) (by omega)
  have kw := H.zkindAt (j := L + 1) (by omega)
  have lw := H.lab_end (j := L + 1) (by omega)
  have hrw := H.zreach (L + 1) (Nat.le_refl _)
  have hwl := (H.idx hrw).1
  have hwr : c7b_idx fs c (trk_zz fs c v u (L + 1)) ≠ c7b_idx fs c v := by
    have := H.zidx_ne (i := L + 1) (j := 0) (by omega) (by omega) (by omega)
    rwa [TrkSetup.z0] at this
  have rkw : trk_rk fs c v u L (c7b_idx fs c (trk_zz fs c v u (L + 1))) = 6 := by
    rw [H.rk_idx hrw, trk_Rk_z H.p3 (Nat.le_refl _)]; omega
  have rkL : trk_rk fs c v u L (c7b_idx fs c (trk_zz fs c v u L)) = 7 := by
    rw [H.rk_idx (H.zreach L (by omega)), trk_Rk_z H.p3 (by omega)]; omega
  -- the parent edge
  have hJ : TrkJ (c7b_idx fs c (trk_zz fs c v u (L + 1))) (c7b_idx fs c (trk_zz fs c v u L)) e₀ := by
    rcases hj₀ with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inr ⟨a, b⟩
    · exact .inl ⟨a, b⟩
  obtain ⟨hinc, hoth⟩ := trk_oth_J hJ hne
  obtain ⟨e', hup, one⟩ := T.one (by rw [hN]; exact hwl) hwr
  have hmem : e₀ ∈ trk_upE (c7b_sk fs c) (trk_rk fs c v u L) (c7b_idx fs c (trk_zz fs c v u (L + 1))) :=
    trk_mem_upE.mpr ⟨he₀, hinc, by rw [hoth, rkw, rkL]; omega⟩
  rw [hup, List.mem_singleton] at hmem
  subst hmem
  have hpar : trk_par (c7b_sk fs c) (trk_rk fs c v u L) (c7b_idx fs c (trk_zz fs c v u (L + 1))) =
      c7b_idx fs c (trk_zz fs c v u L) := by rw [← hoth]; exact one.2.2.1.symm
  rw [hpar] at one
  have hq : TrkQ fs c v u L (c7b_idx fs c (trk_zz fs c v u (L + 1)))
      (c7b_idx fs c (trk_zz fs c v u L)) := ⟨hwl, .inr ⟨hwr, hpar.symm, by omega⟩⟩
  refine trk_br (c7b_sk fs c) H.hB (fun e he => T.loop he) H.hw (TrkQ fs c v u L)
    (fun i p hq => H.Q_ok i p hq) 7 _ _ (trk_stW L) (by omega) hq ?_
  -- the irreps of the parent edge, seen from the far end
  have hinc₀ : trk_inc (c7b_idx fs c (trk_zz fs c v u L)) e₀ = true :=
    (trk_oth_J hj₀ (Ne.symm hne)).1
  have hh := trk_hr_oth (T.loop he₀) hinc₀
  rw [(trk_oth_J hj₀ (Ne.symm hne)).2] at hh
  obtain ⟨rr1, rr2⟩ := trk_rr_zf L
  refine ⟨?_, e₀, one, ?_, ?_, ?_⟩
  · rw [kw]; unfold trk_stW trk_zf
    by_cases h : L % 2 = 1
    · rw [if_pos h, if_pos (by omega)]; rfl
    · rw [if_neg h, if_neg (by omega)]; rfl
  · rw [hh.1, hh.2, ht₀, hr₀, kL, rr1, rr2]; unfold trk_stW trk_zf
    by_cases h : L % 2 = 1
    · rw [if_pos h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [if_neg h, if_pos (by omega), if_pos (by omega), if_pos (by omega)]; rfl
  · rw [hh.1, hh.2, ht₀, hr₀, kL, kw, rr1, rr2, hf₀]; unfold trk_stW trk_zf
    by_cases h : L % 2 = 1
    · have h0 : L % 2 = 1 := h
      have h1 : (L + 1) % 2 = 0 := by omega
      simp [h0, h1, cost, so8End, ell, dim]
    · have h0 : L % 2 = 0 := by omega
      have h1 : (L + 1) % 2 = 1 := by omega
      simp [h0, h1, cost, usp6End, ell, dim]
  · rw [lw]; unfold trk_stW; split <;> rfl

theorem TrkSetup.rk_root : trk_rk fs c v u L (c7b_idx fs c v) = L + 7 := by
  rw [H.rk_idx (Reach.refl v)]; exact H.rkp.2.2.2.1

/-- **The extracted tree is the spine of the two end trees** (up to the order of the children of
`v`). -/
theorem TrkSetup.T_spine : SimF (L + 8)
    (trk_ext (c7b_sk fs c) (L + 8) (c7b_idx fs c v) (c7b_sk fs c).nodes.length)
    (trk_spine (trk_ext (c7b_sk fs c) (L + 8) (c7b_idx fs c v) (c7b_idx fs c u)) L
      (trk_ext (c7b_sk fs c) 7 (c7b_idx fs c (trk_zz fs c v u (L + 1)))
        (c7b_idx fs c (trk_zz fs c v u L)))) := by
  have T := H.tree
  have hN := trk_sk_len fs c
  obtain ⟨e₀, he₀, hj₀, hf₀, hr₀, ht₀, hc₀⟩ := H.tedge (j := 0) (by omega)
  have hne := H.zidx_ne (i := 0) (j := 1) (by omega) (by omega) (by omega)
  have hch := H.chain L (Nat.le_refl _)
  simp only [Nat.add_sub_cancel_left, Nat.sub_self] at hch
  simp only [Nat.zero_add] at hj₀ hc₀
  rw [TrkSetup.z0] at hne hj₀ hr₀ ht₀ hc₀ hch
  rw [TrkSetup.z1] at hne hj₀ hc₀ hch
  obtain ⟨hp1, hp2⟩ := H.root_ch he₀ hj₀ hc₀
  have hroot := T.ch_down H.tree.root (.inl ⟨rfl, rfl⟩)
  rw [show L + 8 = (L + 7) + 1 by omega, trk_ext_succ, trk_ext_succ]
  simp only [trk_spine]
  refine ⟨rfl, rfl, rfl, _, ?_, rel2_refl fun ce hce => ⟨rfl, rfl, rfl, simF_refl ?_⟩⟩
  · rw [hp2]
    have hg : (trk_hr (c7b_idx fs c v) e₀, trk_tr (c7b_idx fs c v) e₀, e₀.half,
        trk_ext (c7b_sk fs c) (L + 7) (trk_oth (c7b_idx fs c v) e₀) (c7b_idx fs c v)) =
        ((trk_rr 0).1, (trk_rr 0).2, true, trk_chain (trk_ext (c7b_sk fs c) 7
          (c7b_idx fs c (trk_zz fs c v u (L + 1))) (c7b_idx fs c (trk_zz fs c v u L))) L 0) := by
      rw [hr₀, ht₀, hf₀, (trk_oth_J hj₀ hne).2, show L + 7 = 7 + L by omega, hch]
    refine (hp1.map _).trans ?_
    rw [List.map_cons, hg]
    exact (List.perm_append_singleton _ _).symm
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hce
    rw [hroot] at he
    obtain ⟨hcr, hcp, hlt, hc, -⟩ := T.child he
    refine trk_fuelOK T _ _ _ hc (T.ch_down hc (.inr ⟨hcr, hcp.symm⟩)) ?_
    rw [H.rk_root] at hlt; omega

omit H in
theorem trk_rel_eff {fs : List Factor} {c : List SHyper} {h : SHyper} (hh : h ∈ c) {a b : Nat}
    (r : Semisimple.Trunk.Rel fs h a b) : 0 < effW fs c a b := by
  rcases r with g | ⟨q, t⟩ | ⟨q, t⟩
  · exact c7b_effW_gon2 hh g
  · exact (c7b_effW_t3 hh t).1
  · exact (c7b_effW_t3 hh t).2

/-- A neighbour of `x` other than `p` gives a child edge of `x` away from `p`. -/
theorem TrkSetup.nbr_ch {x y p : Nat} (hx : Reach (effW fs c) v x) (hxy : 0 < effW fs c x y)
    (hyp : y ≠ p) (hp : Reach (effW fs c) v p) :
    ∃ e ∈ trk_ch (c7b_sk fs c) (c7b_idx fs c x) (c7b_idx fs c p),
      trk_oth (c7b_idx fs c x) e = c7b_idx fs c y := by
  have hy := Reach.step hx hxy
  obtain ⟨hxl, hxq⟩ := H.creach x hx
  obtain ⟨hyl, hyq⟩ := H.creach y hy
  obtain ⟨hpl, hpq⟩ := H.creach p hp
  obtain ⟨⟨e, he, hj⟩, -⟩ := trk_sk_join H.gen hxl hxq hyl hyq hxy
  have hne : c7b_idx fs c x ≠ c7b_idx fs c y := fun h => by
    have := c7b_idx_inj hxl hxq hyl hyq h; subst this; rw [effW_loop] at hxy; omega
  obtain ⟨hinc, ho⟩ := trk_oth_J hj hne
  refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, ho⟩
  simp only [hinc, ho, Bool.true_and, bne_iff_ne, ne_eq]
  exact fun h => hyp (c7b_idx_inj hyl hyq hpl hpq h)

/-- **The end tree at `v` is exotic.** -/
theorem TrkSetup.exoB : trk_exoB
    (trk_ext (c7b_sk fs c) (L + 8) (c7b_idx fs c v) (c7b_idx fs c u)) = true := by
  have G := H.gen
  have hrv : Reach (effW fs c) v v := Reach.refl v
  have hru : Reach (effW fs c) v u := Reach.step hrv H.vu
  rw [show L + 8 = (L + 7) + 1 by omega, trk_ext_succ]
  simp only [trk_exoB, List.length_map, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_map, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  -- the children of `v` towards its neighbours
  have ch : ∀ y, 0 < effW fs c v y → y ≠ u →
      ∃ e ∈ trk_ch (c7b_sk fs c) (c7b_idx fs c v) (c7b_idx fs c u),
        trk_oth (c7b_idx fs c v) e = c7b_idx fs c y :=
    fun y hy hyu => H.nbr_ch hrv hy hyu hru
  have lenk : ∀ l : List Nat, l.Nodup → (∀ y ∈ l, 0 < effW fs c v y ∧ y ≠ u) →
      l.length ≤ (trk_ch (c7b_sk fs c) (c7b_idx fs c v) (c7b_idx fs c u)).length := by
    intro l hnd hl
    have := trk_nodup_le (l := l.map (c7b_idx fs c))
      (m := (trk_ch (c7b_sk fs c) (c7b_idx fs c v) (c7b_idx fs c u)).map
        (trk_oth (c7b_idx fs c v))) ?_ ?_
    · simpa using this
    · refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
      refine (List.nodup_iff_pairwise_ne.mp hnd).imp_of_mem fun ha hb hab e => hab ?_
      have r1 := H.creach _ (Reach.step hrv (hl _ ha).1)
      have r2 := H.creach _ (Reach.step hrv (hl _ hb).1)
      exact c7b_idx_inj r1.1 r1.2 r2.1 r2.2 e
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨e, he, ho⟩ := ch y (hl y hy).1 (hl y hy).2
      exact List.mem_map.mpr ⟨e, he, ho⟩
  obtain ⟨-, -, -, -, hE⟩ := H.exo
  rcases hE with ⟨x₁, x₂, x₃, hnd, -, hx⟩ | ⟨x₁, x₂, g, h12, h1u, h2u, hgv, -, -, ⟨k₁, hk₁, E₁⟩,
      ⟨k₂, hk₂, E₂⟩, -, k₃, hk₃, a, b, hf, E₃, -⟩
  · left
    have hnd' := List.nodup_cons.mp hnd
    refine lenk [x₁, x₂, x₃] hnd'.2 fun y hy => ⟨?_, fun e => hnd'.1 (e ▸ hy)⟩
    obtain ⟨-, k, hk, E⟩ := hx y hy
    exact trk_rel_eff hk E.rel
  · right
    have a₁ := trk_rel_eff hk₁ E₁.rel
    have a₂ := trk_rel_eff hk₂ E₂.rel
    have a₃ := trk_rel_eff hk₃ E₃.rel
    refine ⟨lenk [x₁, x₂] (by simp [h12]) fun y hy => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨a₁, h1u⟩
      · exact ⟨a₂, h2u⟩
    · obtain ⟨e, he, ho⟩ := ch x₂ a₂ h2u
      refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
      simp only [ho, show L + 7 = (L + 6) + 1 by omega, trk_ext_succ, RT.ch, ne_eq,
        List.map_eq_nil_iff]
      obtain ⟨e', he', -⟩ := H.nbr_ch (Reach.step hrv a₂) a₃ hgv hrv
      exact List.ne_nil_of_mem he'

end Tree

/-! ## The bridge -/

/-- **The trunk bridge**: a generic content with the structure of `plateau_trunk_family` is a
member `trunk ea eb L` of a trunk family with an exotic end `ea`. -/
theorem trk_trunk_bridge : TrunkBridge := by
  intro fs c G x₁ hx₁ TS
  obtain ⟨v, u, L, H⟩ := trk_setup G hx₁ TS
  have hrk : trk_rk fs c v u L (c7b_idx fs c v) < L + 8 := by rw [H.rk_root]; omega
  have R1 := realizes_map (trk_skMap H.tree hrk) (c7b_realizes G).1
  have R2 := realizes_of_simF H.T_spine R1
  obtain ⟨ta, ea, hea, sA, sA', hex⟩ := trk_so8_end H.brA
  have hW := H.brW
  unfold trk_stW at hW
  by_cases hL : L % 2 = 1
  · rw [if_pos hL] at hW
    obtain ⟨tb, eb, heb, sB, sB', -⟩ := trk_so8_end hW
    have R3 := realizes_of_simF (trk_simF_spine sA sB L) R2
    have R4 := realizes_of_simF (trk_simF_spine sA' sB' L) R3
    rw [trk_toSkel_spine, trk_fromSkel_eq (.inl hea), trk_fromSkel_eq (.inl heb)] at R4
    exact ⟨ea, hex H.exoB, L, .inl ⟨eb, heb, hL, R4⟩⟩
  · rw [if_neg hL] at hW
    obtain ⟨tb, eb, heb, sB, sB'⟩ := trk_usp6_end hW
    have R3 := realizes_of_simF (trk_simF_spine sA sB L) R2
    have R4 := realizes_of_simF (trk_simF_spine sA' sB' L) R3
    rw [trk_toSkel_spine, trk_fromSkel_eq (.inl hea), trk_fromSkel_eq (.inr heb)] at R4
    exact ⟨ea, hex H.exoB, L, .inr ⟨eb, heb, by omega, R4⟩⟩

end Catalogue
end N2
