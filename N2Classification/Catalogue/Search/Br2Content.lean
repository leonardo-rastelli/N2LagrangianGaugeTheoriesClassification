import N2Classification.Catalogue.C7ADE
import N2Classification.Catalogue.TrunkFinal
import N2Classification.Catalogue.Search.Reduce
import N2Classification.Catalogue.Search.Br2Br
import N2Classification.Catalogue.Search.Br2Tree

/-!
# The P6 bridge on the skeleton of a content

For a generic content, the skeleton `c7b_sk fs c` (`Catalogue/C7Real.lean`):
* node `i` stands for the factor `c7b_φ i`; its incident 2-gon usage is described by the
  multi-charged hypers at that factor (`br2_use_mem`, `br2_use_gon2`);
* its clean labels are the clean labels of the content (`br2_lab`);
* its edges are tree edges when the effective graph is simple and has no `G₂ – SU(4)` row
  (`br2_edgeOK`).
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

set_option linter.unusedSectionVars false

section Basic
variable {fs : List Factor} {c : List SHyper}

theorem br2_len : (c7b_sk fs c).nodes.length = (c7b_reps fs c).length := by
  unfold c7b_sk; rw [c7b_setRes_len, c7b_sk0_len]

theorem br2_kind {i : Nat} (hi : i < (c7b_reps fs c).length) :
    kindAt (c7b_sk fs c) i = c7b_kind fs c (c7b_φ fs c i) := by
  unfold c7b_sk; rw [c7b_setRes_kindAt, c7b_kindAt0 fs c hi]

theorem br2_idx_φ {i : Nat} (hi : i < (c7b_reps fs c).length) : c7b_idx fs c (c7b_φ fs c i) = i := by
  obtain ⟨h1, h2⟩ := c7b_φ_mem fs c hi
  obtain ⟨i1, i2⟩ := c7b_idx_spec fs c h1 h2
  exact c7b_getD_inj (c7b_reps_nodup fs c) i1 hi i2

theorem br2_kind_idx {x : Nat} (hx : x < fs.length) (hq : ¬ c7b_IsQ fs c x) :
    kindAt (c7b_sk fs c) (c7b_idx fs c x) = c7b_kind fs c x := by
  obtain ⟨i1, i2⟩ := c7b_idx_spec fs c hx hq
  rw [br2_kind i1, i2]

theorem br2_edges : (c7b_sk fs c).edges = (c7b_multi fs c).map (c7b_edge fs c) := rfl

theorem br2_idx_inj {x y : Nat} (hx : x < fs.length) (hqx : ¬ c7b_IsQ fs c x)
    (hy : y < fs.length) (hqy : ¬ c7b_IsQ fs c y) (e : c7b_idx fs c x = c7b_idx fs c y) : x = y := by
  have := (c7b_idx_spec fs c hx hqx).2
  rw [e, (c7b_idx_spec fs c hy hqy).2] at this
  exact this.symm

end Basic

section Use
variable {fs : List Factor} {c : List SHyper}

open Classical in
theorem br2_multi_mem {h : SHyper} (hm : h ∈ c7b_multi fs c) : h ∈ c ∧ ¬ c7b_Loc fs h := by
  unfold c7b_multi at hm; simpa [List.mem_filter] using hm

open Classical in
theorem br2_gon2_multi {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) :
    h ∈ c7b_multi fs c := by
  unfold c7b_multi
  refine List.mem_filter.mpr ⟨hh, ?_⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  rintro ⟨x, -, -, H⟩
  by_cases e : a = x
  · subst e; exact g.2.2.2.2.1 (H b g.2.2.1 (Ne.symm g.1))
  · exact g.2.2.2.1 (H a g.2.1 e)

/-- The edge of a 2-gon. -/
theorem br2_edge_gon2 {h : SHyper} (hh : h ∈ c) {a b : Nat} (g : Gon2 (gaugeOf fs) h a b) :
    ∃ a' b', ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧ Gon2 (gaugeOf fs) h a' b' ∧
      c7b_edge fs c h = ⟨c7b_idx fs c a', c7b_idx fs c b',
        c7b_rep (fs.getD a' .G2) (wAt h a'), c7b_rep (fs.getD b' .G2) (wAt h b'), h.half⟩ := by
  have hl := len_gaugeOf fs
  have ht : ¬ ∃ p q u, T3 fs h p q u := by
    rintro ⟨p, q, u, t⟩
    obtain ⟨hpq, hq, hu', hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
    exact not_gon2_three (by omega) hq hu' (by omega) hpu hqu hntp hntq hntu g
  obtain ⟨a', b', g', e⟩ := c7b_edge_gon2 (c := c) ht ⟨a, b, g⟩
  refine ⟨a', b', ?_, g', e⟩
  have m : ∀ v, v < (gaugeOf fs).length → ¬ TrivAt (gaugeOf fs) h v → v = a' ∨ v = b' :=
    fun v hv' hnt => Classical.byContradiction fun hn' =>
      hnt (g'.2.2.2.2.2 v hv' (fun e => hn' (.inl e)) (fun e => hn' (.inr e)))
  have := m a g.2.1 g.2.2.2.1
  have := m b g.2.2.1 g.2.2.2.2.1
  have := g.1
  have := g'.1
  omega

theorem br2_φ_idx {x : Nat} (hx : x < fs.length) (hq : ¬ c7b_IsQ fs c x) :
    c7b_φ fs c (c7b_idx fs c x) = x := (c7b_idx_spec fs c hx hq).2

/-- **The 2-gon usage at a node.** -/
theorem br2_use_mem (G : Generic fs c) {i : Nat} (hi : i < (c7b_reps fs c).length)
    {u : Rep × Kind × Rep} (hu : u ∈ trk_use (c7b_sk fs c) i) :
    (∃ h ∈ c, ∃ j, Gon2 (gaugeOf fs) h (c7b_φ fs c i) j ∧
      u = (c7b_rep (fs.getD (c7b_φ fs c i) .G2) (wAt h (c7b_φ fs c i)),
        kindAt (c7b_sk fs c) (c7b_idx fs c j), c7b_rep (fs.getD j .G2) (wAt h j))) ∨
    (∃ h ∈ c, ∃ p q, T3 fs h p q (c7b_φ fs c i) ∧ u = (.F, .so4, .V)) ∨
    (∃ h ∈ c, ∃ q u', T3 fs h (c7b_φ fs c i) q u' ∧ u = (.V, .fac (.C 2), .F)) := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have hl := len_gaugeOf fs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hes, hinc⟩ := List.mem_filter.mp he
  rw [br2_edges] at hes
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hes
  obtain ⟨hh, hnl⟩ := br2_multi_mem hm
  rcases c7b_cases hfs hv hc G.noTri hh hnl with ⟨p, q, u', t⟩ | ⟨a, b, g⟩
  · rw [c7b_edge_t3 hfs hv hc hh t] at hinc ⊢
    have hpq := c7b_P_notQ hfs hv hc hh t
    have huq := (c7b_U_notPQ (c := c) t).1
    have hup := (c7b_U_notPQ (c := c) t).2
    rcases trk_ends hinc with ⟨h1, ho⟩ | ⟨h1, ho, hne⟩
    · simp only at h1 ho
      right; left
      refine ⟨h, hh, p, q, by rw [h1, br2_φ_idx t.lt.2.2 huq]; exact t, ?_⟩
      subst h1
      simp only [trk_hr, trk_tr, trk_oth, if_true]
      rw [br2_kind_idx t.lt.1 hpq]; unfold c7b_kind; rw [if_pos ⟨h, hh, q, u', t⟩]
    · simp only at h1 ho hne
      right; right
      refine ⟨h, hh, q, u', by rw [h1, br2_φ_idx t.lt.1 hpq]; exact t, ?_⟩
      subst h1
      simp only [trk_hr, trk_tr, trk_oth, if_neg hne]
      rw [br2_kind_idx t.lt.2.2 huq]; unfold c7b_kind; rw [if_neg hup]
      rcases t.2.2.2.2.2.2.2.1 with e | e <;> rw [e] <;> rfl
  · obtain ⟨a', b', -, g', e⟩ := br2_edge_gon2 hh g
    rw [e] at hinc ⊢
    have ha := hl ▸ g'.2.1
    have hb := hl ▸ g'.2.2.1
    have qa := (c7b_gon2_notPQ hfs hv hc hh g').1
    have qb := (c7b_gon2_notPQ hfs hv hc hh g'.symm).1
    left
    rcases trk_ends hinc with ⟨h1, ho⟩ | ⟨h1, ho, hne⟩
    · simp only at h1 ho
      have hx : c7b_φ fs c i = a' := by rw [h1, br2_φ_idx ha qa]
      refine ⟨h, hh, b', by rw [hx]; exact g', ?_⟩
      rw [hx]; subst h1
      simp only [trk_hr, trk_tr, trk_oth, if_true]
    · simp only at h1 ho hne
      have hx : c7b_φ fs c i = b' := by rw [h1, br2_φ_idx hb qb]
      refine ⟨h, hh, a', by rw [hx]; exact g'.symm, ?_⟩
      rw [hx]; subst h1
      simp only [trk_hr, trk_tr, trk_oth, if_neg hne]

/-- A 2-gon at the factor of a node gives a usage entry there. -/
theorem br2_use_gon2 (G : Generic fs c) {i : Nat} (hi : i < (c7b_reps fs c).length) {h : SHyper}
    (hh : h ∈ c) {j : Nat} (g : Gon2 (gaugeOf fs) h (c7b_φ fs c i) j) :
    (c7b_rep (fs.getD (c7b_φ fs c i) .G2) (wAt h (c7b_φ fs c i)),
      kindAt (c7b_sk fs c) (c7b_idx fs c j), c7b_rep (fs.getD j .G2) (wAt h j)) ∈
      trk_use (c7b_sk fs c) i := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have hl := len_gaugeOf fs
  have hes : c7b_edge fs c h ∈ (c7b_sk fs c).edges := by
    rw [br2_edges]; exact List.mem_map_of_mem (br2_gon2_multi hh g)
  obtain ⟨a', b', hab, g', e⟩ := br2_edge_gon2 hh g
  rw [e] at hes
  have hx := hl ▸ g.2.1
  have hj := hl ▸ g.2.2.1
  have qx := (c7b_gon2_notPQ hfs hv hc hh g).1
  have qj := (c7b_gon2_notPQ hfs hv hc hh g.symm).1
  have hix : c7b_idx fs c (c7b_φ fs c i) = i := br2_idx_φ hi
  have hne : c7b_idx fs c j ≠ i := fun h' => g.1 (by rw [← h', br2_φ_idx hj qj])
  unfold trk_use trk_incE
  refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hes, ?_⟩, ?_⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [trk_inc, hix]
    · simp [trk_inc, hix]
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [trk_hr, trk_tr, trk_oth, hix, if_true]
    · simp only [trk_hr, trk_tr, trk_oth, hix, if_neg hne]

/-! ## Clean labels -/

theorem br2_rep_A1 {w : List Nat} : c7b_rep (.A 1) w = .adj ↔ w = [2] := by
  constructor
  · intro h
    unfold c7b_rep at h
    by_cases h1 : w = [1]
    · subst h1; simp [roles, c7b_repOf, ω, single] at h
    by_cases h2 : w = [2]
    · exact h2
    · simp [roles, h1, h2, ω, single] at h
  · rintro rfl; decide

theorem br2_rep_U4 {f : Factor} (hU : isU4 f) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w) :
    (c7b_rep f w = .F ↔ w = fundW f) ∧ (c7b_rep f w = .L2 ↔ w = vecW f) := by
  rcases hU with rfl | rfl
  · by_cases h1 : w = [1, 0]
    · subst h1; decide
    by_cases h2 : w = [0, 1]
    · subst h2; decide
    · simp [roles, h1, h2, ω, single] at hρ
  · by_cases h1 : w = [1, 0]
    · subst h1; decide
    by_cases h2 : w = [0, 1]
    · subst h2; decide
    · simp [roles, h1, h2, ω, single] at hρ

theorem br2_rep_usp {f : Factor} (hf : f.Adm) {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w) :
    uspGe2 (c7b_kindF f) (c7b_rep f w) = true ↔ ∃ m, 2 ≤ m ∧ Role.uspF m ∈ roles f w := by
  cases f with
  | A n =>
    have : c7b_kindF (.A n) = .fac (.A n) := by simp [c7b_kindF]
    rw [this]
    simp only [uspGe2, Bool.false_eq_true, false_iff]
    rintro ⟨m, hm, h⟩
    simp only [roles, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> split at h <;> simp_all
  | B n =>
    by_cases hn : n = 2
    · subst hn
      by_cases h1 : w = [1, 0]
      · subst h1; simp [roles, ω, single, c7b_kindF, c7b_rep, c7b_repOf, uspGe2]
      by_cases h2 : w = [0, 1]
      · subst h2; simp [roles, ω, single, c7b_kindF, c7b_rep, c7b_repOf, uspGe2]
      · simp [roles, h1, h2, ω, single] at hρ
    · have : c7b_kindF (.B n) = .fac (.B n) := by simp [c7b_kindF, hn]
      rw [this]
      simp only [uspGe2, Bool.false_eq_true, false_iff]
      rintro ⟨m, hm, h⟩
      simp only [roles, List.mem_append] at h
      rcases h with ((h | h) | h) | h <;> split at h <;> simp_all
  | C n =>
    have hk : c7b_kindF (.C n) = .fac (.C n) := by simp [c7b_kindF]
    rw [hk]
    simp only [Factor.Adm] at hf
    simp only [uspGe2, beq_iff_eq]
    by_cases h1 : w = ω n 0
    · subst h1
      have e : c7b_rep (.C n) (ω n 0) = .F := by
        unfold c7b_rep; simp [roles]; rfl
      rw [e]; exact ⟨fun _ => ⟨n, hf, by simp [roles]⟩, fun _ => rfl⟩
    · have hr : roles (.C n) w = (if n = 2 ∧ w = [0, 1] then [.soV 5] else []) := by
        simp [roles, h1]
      by_cases h2 : n = 2 ∧ w = [0, 1]
      · obtain ⟨rfl, rfl⟩ := h2
        simp [roles, ω, single, c7b_rep, c7b_repOf]
      · rw [hr, if_neg h2] at hρ; simp at hρ
  | D n =>
    have : c7b_kindF (.D n) = .fac (.D n) := by simp [c7b_kindF]
    rw [this]
    simp only [uspGe2, Bool.false_eq_true, false_iff]
    rintro ⟨m, hm, h⟩
    simp only [roles, List.mem_append] at h
    rcases h with h | h <;> split at h <;> simp_all
  | G2 =>
    have : c7b_kindF .G2 = .fac .G2 := by simp [c7b_kindF]
    rw [this]
    simp only [uspGe2, Bool.false_eq_true, false_iff]
    rintro ⟨m, hm, h⟩
    simp only [roles] at h; split at h <;> simp_all
  | F4 => simp [roles] at hρ
  | E6 => simp [roles] at hρ
  | E7 => simp [roles] at hρ
  | E8 => simp [roles] at hρ


/-- **The clean label of a node is the clean label of its factor.** -/
theorem br2_lab (G : Generic fs c) {i : Nat} (hi : i < (c7b_reps fs c).length) :
    trk_lab (c7b_sk fs c) i = Yc fs c (c7b_φ fs c i) := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have hl := len_gaugeOf fs
  obtain ⟨hx, hq⟩ := c7b_φ_mem fs c hi
  unfold trk_lab; rw [br2_kind hi]; unfold c7b_kind
  by_cases hP : c7b_IsP fs c (c7b_φ fs c i)
  · rw [if_pos hP]
    obtain ⟨h, hh, q, u, t⟩ := hP
    show 2 = _
    unfold Yc; rw [if_pos t.2.2.2.2.2.1, if_neg]
    rintro ⟨-, h', hh', j, g, -⟩
    exact (c7b_gon2_notPQ hfs hv hc hh' g).2 ⟨h, hh, q, u, t⟩
  rw [if_neg hP]
  have huse := fun {u} (hu : u ∈ trk_use (c7b_sk fs c) i) => br2_use_mem G hi hu
  -- the partner of a 2-gon is a factor node
  have pk : ∀ {h : SHyper} {j : Nat}, h ∈ c → Gon2 (gaugeOf fs) h (c7b_φ fs c i) j →
      kindAt (c7b_sk fs c) (c7b_idx fs c j) = c7b_kindF (fs.getD j .G2) := by
    intro h j hh g
    rw [br2_kind_idx (hl ▸ g.2.2.1) (c7b_gon2_notPQ hfs hv hc hh g.symm).1]
    unfold c7b_kind; rw [if_neg (c7b_gon2_notPQ hfs hv hc hh g.symm).2]
  have role : ∀ {h : SHyper} {a b : Nat}, h ∈ c → Gon2 (gaugeOf fs) h a b →
      ∃ ρ, ρ ∈ roles (fs.getD a .G2) (wAt h a) := by
    intro h a b hh g
    obtain ⟨ρ, -, hρ⟩ := c7b_gon2_rep hfs hv hc G hh g
    exact ⟨ρ, hρ⟩
  by_cases hA : fs.getD (c7b_φ fs c i) .G2 = .A 1
  · rw [hA]
    have hk : c7b_kindF (.A 1) = .fac (.A 1) := by simp [c7b_kindF]
    rw [hk]; unfold Yc; rw [if_pos hA]
    have key : (trk_use (c7b_sk fs c) i).any (fun x => x.1 == .adj) = true ↔
        O3 fs c (c7b_φ fs c i) := by
      rw [List.any_eq_true]; constructor
      · rintro ⟨u, hu, hadj⟩
        rcases huse hu with ⟨h, hh, j, g, rfl⟩ | ⟨h, hh, p, q, t, rfl⟩ | ⟨h, hh, q, u', t, rfl⟩
        · simp only [beq_iff_eq] at hadj; rw [hA] at hadj
          exact ⟨hA, h, hh, j, g, br2_rep_A1.mp hadj⟩
        · simp at hadj
        · simp at hadj
      · rintro ⟨-, h, hh, j, g, hw⟩
        refine ⟨_, br2_use_gon2 G hi hh g, ?_⟩
        simp only [beq_iff_eq]; rw [hA, hw]; decide
    show (if (trk_use (c7b_sk fs c) i).any (fun x => x.1 == .adj) then 1 else 2) = _
    by_cases ho : O3 fs c (c7b_φ fs c i)
    · rw [if_pos (key.mpr ho), if_pos ho]
    · rw [if_neg (fun h => ho (key.mp h)), if_neg ho]
  by_cases hU : isU4 (fs.getD (c7b_φ fs c i) .G2)
  · have hk : c7b_kindF (fs.getD (c7b_φ fs c i) .G2) = .fac (.C 2) := by
      rcases hU with e | e <;> rw [e] <;> rfl
    rw [hk]; unfold Yc; rw [if_neg hA, if_pos hU]
    have key1 : (trk_use (c7b_sk fs c) i).any (fun x => x.1 == .F && x.2.1 != .so4) = true ↔
        HF fs c (c7b_φ fs c i) := by
      rw [List.any_eq_true]; constructor
      · rintro ⟨u, hu, hF⟩
        rcases huse hu with ⟨h, hh, j, g, rfl⟩ | ⟨h, hh, p, q, t, rfl⟩ | ⟨h, hh, q, u', t, rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hF
          obtain ⟨ρ, hρ⟩ := role hh g
          exact ⟨hU, h, hh, j, g, ((br2_rep_U4 hU hρ).1.mp hF.1)⟩
        · simp at hF
        · simp at hF
      · rintro ⟨-, h, hh, j, g, hw⟩
        refine ⟨_, br2_use_gon2 G hi hh g, ?_⟩
        obtain ⟨ρ, hρ⟩ := role hh g
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        exact ⟨(br2_rep_U4 hU hρ).1.mpr hw, by rw [pk hh g]; exact c7b_kindF_ne _⟩
    have key2 : (trk_use (c7b_sk fs c) i).any (fun x => x.1 == .L2 && uspGe2 x.2.1 x.2.2) = true ↔
        HB fs c (c7b_φ fs c i) := by
      rw [List.any_eq_true]; constructor
      · rintro ⟨u, hu, hB⟩
        rcases huse hu with ⟨h, hh, j, g, rfl⟩ | ⟨h, hh, p, q, t, rfl⟩ | ⟨h, hh, q, u', t, rfl⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hB
          obtain ⟨ρ, hρ⟩ := role hh g
          obtain ⟨ρ', hρ'⟩ := role hh g.symm
          rw [pk hh g] at hB
          refine ⟨hU, h, hh, j, g, (br2_rep_U4 hU hρ).2.mp hB.1, ?_⟩
          exact (br2_rep_usp (hfs _ (getD_mem (hl ▸ g.2.2.1))) hρ').mp hB.2
        · simp at hB
        · simp at hB
      · rintro ⟨-, h, hh, j, g, hw, hm⟩
        refine ⟨_, br2_use_gon2 G hi hh g, ?_⟩
        obtain ⟨ρ, hρ⟩ := role hh g
        obtain ⟨ρ', hρ'⟩ := role hh g.symm
        simp only [Bool.and_eq_true, beq_iff_eq]
        rw [pk hh g]
        exact ⟨(br2_rep_U4 hU hρ).2.mpr hw,
          (br2_rep_usp (hfs _ (getD_mem (hl ▸ g.2.2.1))) hρ').mpr hm⟩
    show (if (trk_use (c7b_sk fs c) i).any (fun x => x.1 == .F && x.2.1 != .so4) &&
        !((trk_use (c7b_sk fs c) i).any fun x => x.1 == .L2 && uspGe2 x.2.1 x.2.2) then 4 else 3) = _
    generalize (trk_use (c7b_sk fs c) i).any (fun x => x.1 == .F && x.2.1 != .so4) = b1 at key1 ⊢
    generalize ((trk_use (c7b_sk fs c) i).any fun x => x.1 == .L2 && uspGe2 x.2.1 x.2.2) = b2 at key2 ⊢
    cases b1 <;> cases b2 <;> simp at key1 key2 <;> simp [key1, key2]
  unfold Yc; rw [if_neg hA, if_neg hU]
  have hadm := hfs _ (getD_mem hx)
  have hne := G.noExc _ hx
  generalize fs.getD (c7b_φ fs c i) .G2 = f at hA hU hadm hne ⊢
  cases f with
  | A n =>
    simp only [Factor.Adm] at hadm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by
      have : n ≠ 1 := fun e => hA (by rw [e]); omega⟩
    simp [c7b_kindF, labelOf, Factor.ylab, Factor.vdim, Factor.isSO]
  | B n =>
    simp only [Factor.Adm] at hadm
    have : n ≠ 2 := fun e => hU (.inl (by rw [e]))
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp [c7b_kindF, labelOf, Factor.ylab, Factor.vdim, Factor.isSO]; omega
  | C n =>
    simp only [Factor.Adm] at hadm
    have : n ≠ 2 := fun e => hU (.inr (by rw [e]))
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp [c7b_kindF, labelOf, Factor.ylab, Factor.vdim, Factor.isSO]; omega
  | D n =>
    simp only [Factor.Adm] at hadm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp [c7b_kindF, labelOf, Factor.ylab, Factor.vdim, Factor.isSO]; omega
  | G2 => simp [c7b_kindF, labelOf]
  | F4 => simp at hne
  | E6 => simp at hne
  | E7 => simp at hne
  | E8 => simp at hne

/-! ## Tree edges -/

theorem br2_roles_rep {f : Factor} {w : List Nat} {ρ : Role} (hρ : ρ ∈ roles f w)
    (h1 : ¬ (f = .A 2 ∧ w = [1, 1])) (h2 : ¬ (f = .B 4 ∧ w = [0, 0, 0, 1])) :
    ρ ∈ repRoles (c7b_kindF f) (c7b_rep f w) := by
  cases f with
  | A n =>
    have hk : c7b_kindF (.A n) = .fac (.A n) := by simp [c7b_kindF]
    rw [hk]
    by_cases hs : w = ω n 0 ∨ w = ω n (n - 1)
    · have : c7b_rep (.A n) w = .F := by unfold c7b_rep; simp [roles, hs]; rfl
      rw [this]
      simp only [roles, List.mem_append] at hρ
      rcases hρ with (((h | h) | h) | h) | h <;> split at h <;> simp_all [repRoles, ω, single] <;> (try split) <;> simp_all
    · simp only [roles, List.mem_append] at hρ
      rcases hρ with (((h | h) | h) | h) | h <;> split at h <;> simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF]
  | B n =>
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ (n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4) by omega) with
      rfl | rfl | rfl | ⟨h2', h3', h4'⟩ <;>
    simp only [roles, List.mem_append] at hρ <;>
    rcases hρ with ((h | h) | h) | h <;> split at h <;> (try simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF]) <;> (try split) <;> (try simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF])
  | C n =>
    simp only [roles, List.mem_append] at hρ
    rcases hρ with h | h <;> split at h <;> simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF]
  | D n =>
    rcases (show n = 4 ∨ n ≠ 4 by omega) with rfl | h4'
    · simp only [roles, List.mem_append] at hρ
      rcases hρ with h | h <;> split at h <;> simp at h <;> subst h
      · rename_i hw; simp [ω, single] at hw; subst hw; decide
      · rename_i hw; rcases hw with ⟨-, rfl | rfl⟩ <;> decide
    · simp only [roles, List.mem_append] at hρ
      rcases hρ with h | h <;> split at h <;> (try simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF]) <;> (try split) <;> (try simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF])
  | G2 => simp only [roles] at hρ; split at hρ <;> simp_all [repRoles, ω, single, c7b_rep, roles, c7b_repOf, c7b_kindF]
  | _ => simp [roles] at hρ

theorem br2_half_w2 {ka kb : Kind} {ra rb : Rep} {ρa ρb : Role} (hh : btHalf ρa ρb = true)
    (ha : ρa ∈ repRoles ka ra) (hb : ρb ∈ repRoles kb rb) :
    repSd ka ra = true ∧ repSd kb rb = true ∧ (repPr ka ra != repPr kb rb) = true := by
  rcases br2_role ha with ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  rcases br2_role hb with ⟨n', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨m', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨m', rfl, rfl, rfl⟩ | ⟨m', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> simp_all [btHalf, repSd, repPr]

theorem br2_dim_pos {k : Kind} {r : Rep} {ρ : Role} (h : ρ ∈ repRoles k r) (hk : KAdm k = true) :
    0 < dim k r := by
  rcases br2_role h with ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> (try simp_all [dim, KAdm]) <;> (try split) <;> (try simp_all) <;> omega

theorem br2_kadmF {f : Factor} (hf : f.Adm) (hne : f ∉ [Factor.F4, .E6, .E7, .E8]) :
    KAdm (c7b_kindF f) = true := by
  cases f with
  | A n => simp_all [c7b_kindF, KAdm, Factor.Adm]
  | B n =>
    by_cases h : n = 2
    · subst h; rfl
    · simp only [Factor.Adm] at hf; simp [c7b_kindF, KAdm, h]; omega
  | C n => simp_all [c7b_kindF, KAdm, Factor.Adm]
  | D n => simp_all [c7b_kindF, KAdm, Factor.Adm]
  | G2 => rfl
  | _ => simp at hne

theorem br2_kadm (G : Generic fs c) {i : Nat} (hi : i < (c7b_reps fs c).length) :
    KAdm (kindAt (c7b_sk fs c) i) = true := by
  obtain ⟨hx, -⟩ := c7b_φ_mem fs c hi
  rw [br2_kind hi]; unfold c7b_kind
  split
  · rfl
  · exact br2_kadmF (G.adm _ (getD_mem hx)) (G.noExc _ hx)

/-- **The edges of the skeleton are tree edges** when the effective graph is simple and there
are at least three factors (no `G₂ – SU(4)` row). -/
theorem br2_edgeOK (G : Generic fs c) (hw1 : ∀ e ∈ (c7b_sk fs c).edges, skEffW (c7b_sk fs c) e = 1)
    (h3 : 3 ≤ fs.length) :
    ∀ e ∈ (c7b_sk fs c).edges, edgeOK (kindAt (c7b_sk fs c) e.a) (kindAt (c7b_sk fs c) e.b)
      e.ra e.rb e.half = true := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have hl := len_gaugeOf fs
  intro e he
  have hw := hw1 e he
  rw [br2_edges] at he
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp he
  obtain ⟨hh, hnl⟩ := br2_multi_mem hm
  rcases c7b_cases hfs hv hc G.noTri hh hnl with ⟨p, q, u, t⟩ | ⟨a, b, g⟩
  · rw [c7b_edge_t3 hfs hv hc hh t]
    simp only
    rw [br2_kind_idx t.lt.2.2 (c7b_U_notPQ (c := c) t).1, br2_kind_idx t.lt.1 (c7b_P_notQ hfs hv hc hh t)]
    unfold c7b_kind
    rw [if_neg (c7b_U_notPQ (c := c) t).2, if_pos ⟨h, hh, q, u, t⟩]
    rcases t.2.2.2.2.2.2.2.1 with e | e <;> rw [e] <;> decide
  · obtain ⟨a', b', -, g', e⟩ := br2_edge_gon2 hh g
    rw [e] at hw ⊢
    simp only at hw ⊢
    have ha := hl ▸ g'.2.1
    have hb := hl ▸ g'.2.2.1
    obtain ⟨qa, pa⟩ := c7b_gon2_notPQ hfs hv hc hh g'
    obtain ⟨qb, pb⟩ := c7b_gon2_notPQ hfs hv hc hh g'.symm
    have ka : kindAt (c7b_sk fs c) (c7b_idx fs c a') = c7b_kindF (fs.getD a' .G2) := by
      rw [br2_kind_idx ha qa]; unfold c7b_kind; rw [if_neg pa]
    have kb : kindAt (c7b_sk fs c) (c7b_idx fs c b') = c7b_kindF (fs.getD b' .G2) := by
      rw [br2_kind_idx hb qb]; unfold c7b_kind; rw [if_neg pb]
    unfold skEffW at hw; simp only at hw
    rw [ka, kb]; rw [ka, kb] at hw
    have nr : ∀ {x y : Nat}, x < fs.length → y < fs.length → y ≠ x →
        ¬ TrivAt (gaugeOf fs) h y → ¬ (fs.getD x .G2 = .A 2 ∧ wAt h x = [1, 1]) ∧
          ¬ (fs.getD x .G2 = .B 4 ∧ wAt h x = [0, 0, 0, 1]) := by
      intro x y hx hy hyx hnt
      exact ⟨fun H => G.noRare ⟨h, hh, x, hx, y, hy, hyx, hnt, .inl H⟩,
        fun H => G.noRare ⟨h, hh, x, hx, y, hy, hyx, hnt, .inr H⟩⟩
    have hbp := multi_charged_pair' fs hfs c hv hc hh ha hb g'.1 g'.2.2.2.1 g'.2.2.2.2.1
      (fun d hd h1 h2 => g'.2.2.2.2.2 d (hl ▸ hd) h1 h2)
    obtain ⟨ρa, hρa, ρb, hρb, hbt⟩ := btPairOK_exists hbp
    have ra := br2_roles_rep hρa (nr ha hb g'.1.symm g'.2.2.2.2.1).1 (nr ha hb g'.1.symm g'.2.2.2.2.1).2
    have rb := br2_roles_rep hρb (nr hb ha g'.1 g'.2.2.2.1).1 (nr hb ha g'.1 g'.2.2.2.1).2
    have Ka := br2_kadmF (hfs _ (getD_mem ha)) (G.noExc _ ha)
    have Kb := br2_kadmF (hfs _ (getD_mem hb)) (G.noExc _ hb)
    unfold edgeOK
    rw [Ka, Kb, if_neg (by simp [c7b_kindF_ne])]
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    refine ⟨⟨br2_dim_pos ra Ka, br2_dim_pos rb Kb⟩, ρa, ra, ρb, rb, ?_⟩
    unfold pairOK
    cases hhalf : h.half
    · rw [hhalf] at hbt hw
      simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true] at hbt
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq]
      rcases hbt with (hb1 | hb1) | hb1
      · exfalso
        obtain ⟨s1, s2, s3⟩ := br2_half_w2 hb1 ra rb
        rw [s1, s2, s3] at hw; simp at hw
      · exfalso
        obtain ⟨s1, s2, s3⟩ := br2_half_w2 hb1 rb ra
        have s3' : (repPr (c7b_kindF (fs.getD a' .G2)) (c7b_rep (fs.getD a' .G2) (wAt h a')) !=
            repPr (c7b_kindF (fs.getD b' .G2)) (c7b_rep (fs.getD b' .G2) (wAt h b'))) = true := by
          rw [bne_iff_ne] at s3 ⊢; exact Ne.symm s3
        rw [s1, s2, s3'] at hw; simp at hw
      · have g2 : ∀ {x y : Nat} {ρx ρy : Role}, x < fs.length → y < fs.length → y ≠ x →
            ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y →
            ρx ∈ roles (fs.getD x .G2) (wAt h x) → ρy ∈ roles (fs.getD y .G2) (wAt h y) →
            (btFull ρx ρy = true ∨ btFull ρy ρx = true) → ρx ≠ .g2F := by
          intro x y ρx ρy hx hy hyx ntx nty hx' hy' hf hg
          subst hg
          have hG := (role_of_other hx').2.2.1 rfl
          have hs : ρy = .suF 4 := by
            rcases hf with hf | hf
            · cases ρy <;> simp_all [btFull]
            · cases ρy <;> simp_all [btFull]
          subst hs
          obtain ⟨n, hA, hn, -⟩ := role_of_suF hy'
          have : n = 3 := by omega
          subst this
          have := (g2_su4_connected hfs hv hc G.conn hh hx hy hyx hG hA ntx nty).1
          omega
        exact ⟨⟨by simpa using hb1, g2 ha hb g'.1.symm g'.2.2.2.1 g'.2.2.2.2.1 hρa hρb hb1⟩,
          g2 hb ha g'.1 g'.2.2.2.2.1 g'.2.2.2.1 hρb hρa hb1.symm⟩
    · simp only [if_true]
      rw [hhalf] at hbt
      simpa using hbt

end Use

/-! ## The effective graph of the skeleton -/

section Graph
open Quiver Quiver.CleanTrunk Semisimple.Trunk
variable {fs : List Factor} {c : List SHyper}

/-- The effective graph on the nodes of the skeleton. -/
noncomputable def br2_A (fs : List Factor) (c : List SHyper) : Nat → Nat → Nat :=
  resA (c7b_reps fs c) (effW fs c)

theorem br2_comp (G : Generic fs c) {i₀ : Nat} (hi₀ : i₀ < (c7b_reps fs c).length) :
    CompList fs.length (effW fs c) (c7b_φ fs c i₀) (c7b_reps fs c) := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  obtain ⟨hx, hq⟩ := c7b_φ_mem fs c hi₀
  refine ⟨c7b_reps_nodup fs c, fun v => ?_, fun v hv' => ((c7b_mem_reps fs c).mp hv').1⟩
  rw [c7b_mem_reps]
  constructor
  · rintro ⟨h1, h2⟩; exact c7b_conn hfs hv hc G.noTri G.conn hx hq h1 h2
  · intro hr
    exact ⟨reach_lt (effW_supp fs c) hx hr, c7b_reach_notQ' hfs hv hc hq hr⟩

theorem br2_A_eq (G : Generic fs c) {i j : Nat} (hi : i < (c7b_reps fs c).length)
    (hj : j < (c7b_reps fs c).length) : br2_A fs c i j = effW fs c (c7b_φ fs c i) (c7b_φ fs c j) := by
  unfold br2_A resA; rw [if_pos ⟨hi, hj⟩]; rfl

theorem br2_edges_lt (G : Generic fs c) :
    ∀ e ∈ (c7b_sk fs c).edges, e.a < (c7b_reps fs c).length ∧ e.b < (c7b_reps fs c).length := by
  obtain ⟨⟨φ, ψ, -, -, he, -⟩, -⟩ := c7b_realizes G
  intro e h; rw [← br2_len]; exact he e h

theorem br2_effAdj (G : Generic fs c) (i j : Nat) : effAdj (c7b_sk fs c) i j = br2_A fs c i j := by
  by_cases h : i < (c7b_reps fs c).length ∧ j < (c7b_reps fs c).length
  · rw [br2_A_eq G h.1 h.2]
    obtain ⟨hx, hqx⟩ := c7b_φ_mem fs c h.1
    obtain ⟨hy, hqy⟩ := c7b_φ_mem fs c h.2
    have := c7b_effAdj G.adm G.valid G.conf G hx hqx hy hqy
    rw [br2_idx_φ h.1, br2_idx_φ h.2] at this
    exact this
  · have h0 : br2_A fs c i j = 0 := by unfold br2_A resA; rw [if_neg h]
    rw [h0]; unfold effAdj
    rw [Quiver.lsum_map_congr _ (g := fun _ => 0) (fun e he => ?_), Quiver.lsum_map_zero]
    have := br2_edges_lt G e he
    rw [if_neg]; omega

theorem br2_cq (G : Generic fs c) {i₀ : Nat} (hi₀ : i₀ < (c7b_reps fs c).length) :
    CQ (c7b_reps fs c).length (br2_A fs c) (fun i => Yc fs c (c7b_φ fs c i)) :=
  CQ.restrict (br2_comp G hi₀) (content_cq_eff G.adm G.valid G.conf)

theorem br2_conn (G : Generic fs c) {i₀ : Nat} (hi₀ : i₀ < (c7b_reps fs c).length) :
    Connected (c7b_reps fs c).length (br2_A fs c) :=
  CompList.conn (br2_comp G hi₀) (effW_symm fs c)

/-- An embedded cycle makes the component a cycle `Ã`. -/
theorem br2_cyc (G : Generic fs c) {i₀ : Nat} (hi₀ : i₀ < (c7b_reps fs c).length) {m : Nat}
    (hm : 0 < m) {f : Nat → Nat} (he : Graph.EmbF (c7b_reps fs c).length (br2_A fs c) (cycle m) f) :
    CompADE (effW fs c) (c7b_φ fs c i₀) := by
  have hiso := CQ.cycle_iso (br2_cq G hi₀) (br2_conn G hi₀) hm he.embeds
  exact CompList.compADE (br2_comp G hi₀) (.inr (.inl ⟨m, hm, rfl⟩)) hiso

theorem br2_A_symm (i j : Nat) : br2_A fs c i j = br2_A fs c j i := by
  unfold br2_A resA
  by_cases h1 : i < (c7b_reps fs c).length <;> by_cases h2 : j < (c7b_reps fs c).length <;>
    simp [h1, h2, effW_symm]

theorem br2_A_loop (i : Nat) : br2_A fs c i i = 0 := by
  unfold br2_A resA; split
  · exact effW_loop fs c _
  · rfl

/-- **The tree hypotheses** in the non-`ADE` case. -/
theorem br2_G (G : Generic fs c) {r : Nat} (hr : r < (c7b_reps fs c).length)
    (hC : ¬ CompADE (effW fs c) (c7b_φ fs c r)) : Br2G (c7b_reps fs c).length (br2_A fs c) r where
  symm := br2_A_symm
  supp := fun i j h => by
    unfold br2_A resA at h; split at h
    · rename_i h'; exact h'
    · omega
  loop := br2_A_loop
  le1 := fun i j => Nat.le_of_not_lt fun h2 => by
    have hp : 0 < br2_A fs c i j := by omega
    have hs : i < (c7b_reps fs c).length ∧ j < (c7b_reps fs c).length := by
      unfold br2_A resA at hp; split at hp
      · rename_i h'; exact h'
      · omega
    have hij : i ≠ j := fun e => by rw [e, br2_A_loop] at h2; omega
    exact hC (br2_cyc G hr (m := 2) (by omega)
      (Graph.cycle2_embF br2_A_symm hs.1 hs.2 hij (by omega)))
  root := hr
  conn := fun x hx => br2_conn G hr r x hr hx
  cyc := fun m f hm he => hC (br2_cyc G hr (by omega) he)

end Graph

/-! ## The rooted tree -/

section Rooted
open Quiver Quiver.CleanTrunk Semisimple.Trunk
variable {fs : List Factor} {c : List SHyper}

theorem br2_foldr_ge (g : Nat → Nat) : ∀ {l : List Nat} {x : Nat}, x ∈ l →
    g x ≤ l.foldr (fun x m => max (g x) m) 0
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (br2_foldr_ge g h) (Nat.le_max_right _ _)

/-- The rank: depth from the bottom. -/
noncomputable def br2_rk (n : Nat) (A : Nat → Nat → Nat) (r x : Nat) : Nat :=
  (List.range n).foldr (fun x m => max (br2_d A r x) m) 0 - br2_d A r x

theorem br2_rk_lt {n : Nat} {A : Nat → Nat → Nat} {r x y : Nat} (hx : x < n) (hy : y < n) :
    br2_rk n A r x < br2_rk n A r y ↔ br2_d A r y < br2_d A r x := by
  have h1 := br2_foldr_ge (br2_d A r) (List.mem_range.mpr hx)
  have h2 := br2_foldr_ge (br2_d A r) (List.mem_range.mpr hy)
  unfold br2_rk; omega

theorem br2_inc_adj (G : Generic fs c) {x : Nat} {e : Edge} (he : e ∈ (c7b_sk fs c).edges)
    (hi : trk_inc x e = true) : 0 < br2_A fs c x (trk_oth x e) := by
  have hp := effAdj_pos he
  rw [br2_effAdj G] at hp
  rcases trk_ends hi with ⟨rfl, ho⟩ | ⟨rfl, ho, -⟩ <;> rw [ho]
  · exact hp
  · rw [br2_A_symm]; exact hp

/-- Clean labels do not increase away from a root of maximal label. -/
theorem br2_mono (G : Generic fs c) {r : Nat} (hr : r < (c7b_reps fs c).length)
    (H : Br2G (c7b_reps fs c).length (br2_A fs c) r)
    (hmax : ∀ x < (c7b_reps fs c).length, Yc fs c (c7b_φ fs c x) ≤ Yc fs c (c7b_φ fs c r)) :
    ∀ k x, br2_d (br2_A fs c) r x = k → x < (c7b_reps fs c).length → x ≠ r →
      Yc fs c (c7b_φ fs c x) ≤ Yc fs c (c7b_φ fs c (br2_par (c7b_reps fs c).length (br2_A fs c) r x)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro x hk hx hxr
    obtain ⟨p1, p2, p3⟩ := H.par hx hxr
    by_cases hpr : br2_par (c7b_reps fs c).length (br2_A fs c) r x = r
    · rw [hpr]; exact hmax x hx
    obtain ⟨q1, q2, q3⟩ := H.par p1 hpr
    have hle := ih _ (by omega) _ rfl p1 hpr
    have hne : x ≠ br2_par (c7b_reps fs c).length (br2_A fs c) r
        (br2_par (c7b_reps fs c).length (br2_A fs c) r x) := fun e => by
      rw [← e] at q3; omega
    exact Quiver.Clean.wconc' (br2_cq G hr).bal p1 hx q1 hne (by rw [br2_A_symm]; exact p2) q2 hle

/-- No plateau on the skeleton. -/
theorem br2_noPlat (G : Generic fs c) (hP : ¬ HasPlateau fs c) {x y₁ y₂ : Nat}
    (hx : x < (c7b_reps fs c).length) (h₁ : y₁ < (c7b_reps fs c).length)
    (h₂ : y₂ < (c7b_reps fs c).length) (hne : y₁ ≠ y₂) (hA₁ : 0 < br2_A fs c x y₁)
    (hA₂ : 0 < br2_A fs c x y₂) (e₁ : Yc fs c (c7b_φ fs c y₁) = Yc fs c (c7b_φ fs c x))
    (e₂ : Yc fs c (c7b_φ fs c y₂) = Yc fs c (c7b_φ fs c x)) : False := by
  rw [br2_A_eq G hx h₁] at hA₁
  rw [br2_A_eq G hx h₂] at hA₂
  refine hP ⟨_, (c7b_φ_mem fs c hx).1, _, (c7b_φ_mem fs c h₁).1, _, (c7b_φ_mem fs c h₂).1,
    fun e => hne (c7b_getD_inj (c7b_reps_nodup fs c) h₁ h₂ e), hA₁, hA₂, e₁, e₂⟩

theorem br2_edge_kinds (G : Generic fs c) {e : Edge} (he : e ∈ (c7b_sk fs c).edges) :
    kindAt (c7b_sk fs c) e.a ≠ .so4 ∧
      (kindAt (c7b_sk fs c) e.b = .so4 → isU4 (fs.getD (c7b_φ fs c e.a) .G2)) := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have hl := len_gaugeOf fs
  rw [br2_edges] at he
  obtain ⟨h, hm, rfl⟩ := List.mem_map.mp he
  obtain ⟨hh, hnl⟩ := br2_multi_mem hm
  rcases c7b_cases hfs hv hc G.noTri hh hnl with ⟨p, q, u, t⟩ | ⟨a, b, g⟩
  · rw [c7b_edge_t3 hfs hv hc hh t]
    simp only
    rw [br2_kind_idx t.lt.2.2 (c7b_U_notPQ (c := c) t).1, br2_φ_idx t.lt.2.2 (c7b_U_notPQ (c := c) t).1]
    unfold c7b_kind
    rw [if_neg (c7b_U_notPQ (c := c) t).2]
    exact ⟨c7b_kindF_ne _, fun _ => t.2.2.2.2.2.2.2.1⟩
  · obtain ⟨a', b', -, g', e⟩ := br2_edge_gon2 hh g
    rw [e]; simp only
    rw [br2_kind_idx (hl ▸ g'.2.1) (c7b_gon2_notPQ hfs hv hc hh g').1,
      br2_kind_idx (hl ▸ g'.2.2.1) (c7b_gon2_notPQ hfs hv hc hh g'.symm).1]
    unfold c7b_kind
    rw [if_neg (c7b_gon2_notPQ hfs hv hc hh g').2, if_neg (c7b_gon2_notPQ hfs hv hc hh g'.symm).2]
    exact ⟨c7b_kindF_ne _, fun h' => absurd h' (c7b_kindF_ne _)⟩

theorem br2_filter_le {α : Type} {P Q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, Q a = true → P a = true) →
    (l.filter Q).length ≤ (l.filter P).length
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have ih := br2_filter_le (P := P) (Q := Q) (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.filter_cons]
    by_cases hq : Q a = true
    · rw [if_pos hq, if_pos (h a List.mem_cons_self hq)]; simp; omega
    · rw [if_neg hq]; split <;> simp <;> omega

theorem br2_conn_le (s : Skeleton) (i j : Nat) : ∀ l : List Edge,
    (l.filter fun e => decide ((e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i))).length ≤
      lsum (l.map fun e => if (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i) then skEffW s e else 0)
  | [] => Nat.le_refl _
  | e :: l => by
    have ih := br2_conn_le s i j l
    rw [List.filter_cons, List.map_cons, Quiver.lsum_cons]
    have hw : 1 ≤ skEffW s e := by unfold skEffW; split <;> (try split) <;> omega
    by_cases hP : (e.a = i ∧ e.b = j) ∨ (e.a = j ∧ e.b = i)
    · rw [if_pos (by simpa using hP), List.length_cons, if_pos hP]; omega
    · rw [if_neg (by simpa using hP), if_neg hP]; omega

/-- **The skeleton is a tree** rooted at `r`. -/
theorem br2_trkTree (G : Generic fs c) {r : Nat} (hr : r < (c7b_reps fs c).length)
    (hC : ¬ CompADE (effW fs c) (c7b_φ fs c r))
    (hmax : ∀ x < (c7b_reps fs c).length, Yc fs c (c7b_φ fs c x) ≤ Yc fs c (c7b_φ fs c r)) :
    TrkTree (c7b_sk fs c) (br2_rk (c7b_reps fs c).length (br2_A fs c) r) r := by
  have H := br2_G G hr hC
  have hlen := br2_len (fs := fs) (c := c)
  have hd0 : br2_d (br2_A fs c) r r = 0 := br2_d_root
  have rkd : ∀ {x y}, x < (c7b_reps fs c).length → y < (c7b_reps fs c).length →
      (br2_rk (c7b_reps fs c).length (br2_A fs c) r x < br2_rk (c7b_reps fs c).length (br2_A fs c) r y ↔
        br2_d (br2_A fs c) r y < br2_d (br2_A fs c) r x) := fun hx hy => br2_rk_lt hx hy
  -- an up edge goes to the parent
  have upar : ∀ {x : Nat} {e : Edge}, x < (c7b_reps fs c).length → e ∈ (c7b_sk fs c).edges →
      trk_inc x e = true → br2_d (br2_A fs c) r (trk_oth x e) < br2_d (br2_A fs c) r x →
      x ≠ r ∧ trk_oth x e = br2_par (c7b_reps fs c).length (br2_A fs c) r x := by
    intro x e hx he hi hlt
    have hA := br2_inc_adj G he hi
    have hxr : x ≠ r := fun h => by rw [h, hd0] at hlt; omega
    have := (H.adj_le hA).1
    have hle := (H.adj_le hA).2
    exact ⟨hxr, H.par_uniq hx hxr (H.tree hx).1 hA (by omega)⟩
  refine ⟨by rw [hlen]; exact hr, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨ha, hb⟩ := br2_edges_lt G e he
    rw [hlen]
    refine ⟨ha, hb, fun h => ?_⟩
    have hA := effAdj_pos he
    rw [br2_effAdj G] at hA
    have := (H.tree ha).2 _ hA
    rcases Nat.lt_or_gt_of_ne this with h' | h'
    · have := (rkd ha hb).mpr h'; omega
    · have := (rkd hb ha).mpr h'; omega
  · intro x hx; unfold br2_rk; rw [hd0]; omega
  · intro x hx hxr
    rw [hlen] at hx
    obtain ⟨p1, p2, p3⟩ := H.par hx hxr
    refine Nat.le_antisymm ?_ ?_
    · refine Nat.le_trans (br2_filter_le (P := fun e => decide ((e.a = x ∧ e.b = br2_par (c7b_reps fs c).length (br2_A fs c) r x) ∨
          (e.a = br2_par (c7b_reps fs c).length (br2_A fs c) r x ∧ e.b = x))) ?_) ?_
      · intro e he hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        have hlt := (rkd hx (H.supp _ _ (br2_inc_adj G he hq.1)).2).mp hq.2
        obtain ⟨-, ho⟩ := upar hx he hq.1 hlt
        simp only [decide_eq_true_eq]
        rcases trk_ends hq.1 with ⟨rfl, ho'⟩ | ⟨rfl, ho', -⟩ <;> rw [ho'] at ho
        · exact .inl ⟨rfl, ho⟩
        · exact .inr ⟨ho, rfl⟩
      · have := br2_conn_le (c7b_sk fs c) x (br2_par (c7b_reps fs c).length (br2_A fs c) r x)
          (c7b_sk fs c).edges
        have e1 : lsum ((c7b_sk fs c).edges.map fun e =>
            if (e.a = x ∧ e.b = br2_par (c7b_reps fs c).length (br2_A fs c) r x) ∨
              (e.a = br2_par (c7b_reps fs c).length (br2_A fs c) r x ∧ e.b = x)
            then skEffW (c7b_sk fs c) e else 0) = br2_A fs c x (br2_par (c7b_reps fs c).length (br2_A fs c) r x) := by
          rw [← br2_effAdj G]; rfl
        have := H.le1 x (br2_par (c7b_reps fs c).length (br2_A fs c) r x)
        unfold trk_upE at *
        omega
    · have hA : 0 < effAdj (c7b_sk fs c) x (br2_par (c7b_reps fs c).length (br2_A fs c) r x) := by
        rw [br2_effAdj G]; exact p2
      obtain ⟨e, he, hc⟩ := effAdj_edge hA
      have hm : e ∈ trk_upE (c7b_sk fs c) (br2_rk (c7b_reps fs c).length (br2_A fs c) r) x := by
        have hi : trk_inc x e = true := by
          rcases hc with ⟨h1, -⟩ | ⟨-, h1⟩ <;> simp [trk_inc, h1]
        have ho : trk_oth x e = br2_par (c7b_reps fs c).length (br2_A fs c) r x := by
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [trk_oth, h1, h2]
          · have : e.a ≠ x := by rw [h1]; intro h; rw [h] at p3; omega
            unfold trk_oth; rw [if_neg this]; exact h1
        refine trk_mem_upE.mpr ⟨he, hi, ?_⟩
        rw [ho]; exact (rkd hx p1).mpr (by omega)
      exact List.length_pos_of_mem hm
  · intro e he hlt
    obtain ⟨ha, hb⟩ := br2_edges_lt G e he
    obtain ⟨k1, k2⟩ := br2_edge_kinds G he
    refine ⟨k1, fun h4 => ?_⟩
    have hU := k2 h4
    -- `e.b` is the parent of `e.a`
    have hi : trk_inc e.a e = true := by simp [trk_inc]
    have hab := H.loop (e.a)
    have hoth : trk_oth e.a e = e.b := by simp [trk_oth]
    have hlt' := (rkd ha hb).mp hlt
    rw [← hoth] at hlt'
    obtain ⟨har, hp⟩ := upar ha he hi hlt'
    rw [hoth] at hp
    have hm := br2_mono G hr H hmax _ _ rfl ha har
    rw [← hp] at hm
    have hb2 : Yc fs c (c7b_φ fs c e.b) = 2 := by
      rw [← br2_lab G hb]; unfold trk_lab; rw [h4]; rfl
    have hY : 3 ≤ Yc fs c (c7b_φ fs c e.a) := by
      unfold Yc
      have hA1 : fs.getD (c7b_φ fs c e.a) .G2 ≠ .A 1 := by
        rcases hU with e' | e' <;> rw [e'] <;> simp
      rw [if_neg hA1, if_pos hU]; split <;> omega
    omega

/-- Two nodes are an `A₁` or `A₂`. -/
theorem br2_small (G : Generic fs c) {r : Nat} (hr : r < (c7b_reps fs c).length)
    (hC : ¬ CompADE (effW fs c) (c7b_φ fs c r)) (hn : (c7b_reps fs c).length ≤ 2) : False := by
  have H := br2_G G hr hC
  apply hC
  have hgd : ∀ a < (c7b_reps fs c).length, (List.range (c7b_reps fs c).length).getD a 0 = a :=
    fun a ha => by simp [List.getD_eq_getElem?_getD, ha]
  have h01 : (c7b_reps fs c).length = 2 → br2_A fs c 0 1 = 1 := by
    intro h2
    by_cases hr0 : r = 0
    · obtain ⟨p1, p2, -⟩ := H.par (x := 1) (by omega) (by omega)
      have hne : br2_par (c7b_reps fs c).length (br2_A fs c) r 1 ≠ 1 := fun e => by
        rw [e, br2_A_loop] at p2; omega
      have e : br2_par (c7b_reps fs c).length (br2_A fs c) r 1 = 0 := by omega
      have := H.eq1 p2
      rw [e, br2_A_symm] at this; exact this
    · obtain ⟨p1, p2, -⟩ := H.par (x := 0) (by omega) (by omega)
      have hne : br2_par (c7b_reps fs c).length (br2_A fs c) r 0 ≠ 0 := fun e => by
        rw [e, br2_A_loop] at p2; omega
      have e : br2_par (c7b_reps fs c).length (br2_A fs c) r 0 = 1 := by omega
      have := H.eq1 p2
      rw [e] at this; exact this
  refine CompList.compADE (br2_comp G hr) (P := Quiver.path (c7b_reps fs c).length)
    (.inl (.inl ⟨_, by omega, rfl⟩))
    (vs' := List.range (c7b_reps fs c).length) ⟨by simp [Quiver.path], List.nodup_range,
      fun v hv => List.mem_range.mp hv, fun j hj => List.mem_range.mpr hj, ?_⟩
  intro a b ha hb
  simp only [Quiver.path] at ha hb
  rw [hgd a ha, hgd b hb, Quiver.Graph.path_adj]
  have : br2_A fs c a b = resA (c7b_reps fs c) (effW fs c) a b := rfl
  rw [← this]
  by_cases hab : a = b
  · subst hab; rw [br2_A_loop, if_neg (by omega)]
  · have h2 : (c7b_reps fs c).length = 2 := by omega
    rw [if_pos (by omega)]
    rcases (show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01 h2
    · rw [br2_A_symm]; exact h01 h2

theorem br2_pair_of_filter {α : Type} {R : α → α → Prop} {P : α → Bool} : ∀ {l : List α},
    l.Pairwise R → 2 ≤ (l.filter P).length → ∃ a ∈ l, ∃ b ∈ l, R a b ∧ P a = true ∧ P b = true
  | [], _, h => by simp at h
  | a :: l, hp, h => by
    rw [List.pairwise_cons] at hp
    rw [List.filter_cons] at h
    split at h
    · rename_i ha
      simp only [List.length_cons] at h
      obtain ⟨b, hb, hPb⟩ : ∃ b ∈ l, P b = true := by
        obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (show 0 < (l.filter P).length by omega)
        exact ⟨b, (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, hp.1 b hb, ha, hPb⟩
    · obtain ⟨x, hx, y, hy, h'⟩ := br2_pair_of_filter hp.2 h
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, h'⟩

/-- **The bridge in the tree case.** -/
theorem br2_tree_case (G : Generic fs c) (hP : ¬ HasPlateau fs c) {r : Nat}
    (hr : r < (c7b_reps fs c).length) (hC : ¬ CompADE (effW fs c) (c7b_φ fs c r))
    (hmax : ∀ x < (c7b_reps fs c).length, Yc fs c (c7b_φ fs c x) ≤ Yc fs c (c7b_φ fs c r)) :
    ∃ (k : Kind) (M f : Nat) (t : RT), M ≤ 100 ∧ Br f (rootSt k M) t ∧
      Realizes (toSkel t) fs c := by
  have hfs := G.adm; have hv := G.valid; have hc := G.conf
  have H := br2_G G hr hC
  have HT := br2_trkTree G hr hC hmax
  have hlen := br2_len (fs := fs) (c := c)
  obtain ⟨hR, hB⟩ := c7b_realizes G
  have h3 : 3 ≤ fs.length := by
    have : (c7b_reps fs c).length ≤ fs.length := by
      unfold c7b_reps; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    have := G.two
    refine Nat.le_of_not_lt fun h => br2_small G hr hC (by omega)
  have hw1 : ∀ e ∈ (c7b_sk fs c).edges, skEffW (c7b_sk fs c) e = 1 := by
    intro e he
    have h1 : 1 ≤ skEffW (c7b_sk fs c) e := by unfold skEffW; split <;> (try split) <;> omega
    have h2 := c7b_le_lsum (fun e' =>
      if (e'.a = e.a ∧ e'.b = e.b) ∨ (e'.a = e.b ∧ e'.b = e.a) then skEffW (c7b_sk fs c) e' else 0) he
    simp only [true_and, true_or, if_true] at h2
    have h3 : effAdj (c7b_sk fs c) e.a e.b ≤ 1 := by rw [br2_effAdj G]; exact H.le1 _ _
    unfold effAdj at h3
    omega
  have hE := br2_edgeOK G hw1 h3
  have hl : ∀ e ∈ (c7b_sk fs c).edges, e.a ≠ e.b := fun e he => HT.loop he
  have hK : ∀ x < (c7b_sk fs c).nodes.length, KAdm (kindAt (c7b_sk fs c) x) = true :=
    fun x hx => br2_kadm G (hlen ▸ hx)
  have hF : ∀ x < (c7b_sk fs c).nodes.length,
      fillOK (kindAt (c7b_sk fs c) x) (trk_res (c7b_sk fs c) x) = true := by
    intro x hx
    refine br2_fill hB hl hE hx (hK x hx) fun h4 => ?_
    have hx' := hlen ▸ hx
    rw [br2_kind hx'] at h4
    unfold c7b_kind at h4
    split at h4
    · rename_i hPx
      obtain ⟨h, hh, q, u, t⟩ := hPx
      refine ⟨_, ?_, show trk_inc x (c7b_edge fs c h) = true from ?_⟩
      · rw [br2_edges]; exact List.mem_map_of_mem (by
          unfold c7b_multi
          refine List.mem_filter.mpr ⟨hh, ?_⟩
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          rintro ⟨a, -, -, H3⟩
          obtain ⟨hpq, hq, hu', hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
          by_cases e1 : c7b_φ fs c x = a
          · exact hntq (H3 q (by rw [len_gaugeOf]; exact hq) (by omega))
          · exact hntp (H3 _ (by rw [len_gaugeOf]; omega) e1))
      · rw [c7b_edge_t3 hfs hv hc hh t]
        simp [trk_inc, br2_idx_φ hx']
    · exact absurd h4 (c7b_kindF_ne _)
  -- children and parents
  have rkd := fun {x y : Nat} (hx : x < (c7b_reps fs c).length) (hy : y < (c7b_reps fs c).length) =>
    br2_rk_lt (A := br2_A fs c) (r := r) hx hy
  have hchild : ∀ x < (c7b_reps fs c).length, ∀ e ∈ trk_down (c7b_sk fs c)
      (br2_rk (c7b_reps fs c).length (br2_A fs c) r) x,
      trk_oth x e < (c7b_reps fs c).length ∧ 0 < br2_A fs c x (trk_oth x e) ∧
      br2_d (br2_A fs c) r (trk_oth x e) = br2_d (br2_A fs c) r x + 1 ∧ trk_oth x e ≠ r ∧
      br2_par (c7b_reps fs c).length (br2_A fs c) r (trk_oth x e) = x := by
    intro x hx e he
    obtain ⟨hes, hi, hlt⟩ := trk_mem_down.mp he
    have hA := br2_inc_adj G hes hi
    have hy := (H.supp _ _ hA).2
    have hlt' := (rkd hy hx).mp hlt
    have := (H.adj_le hA).1
    have hyr : trk_oth x e ≠ r := fun h => by rw [h, br2_d_root] at hlt'; omega
    refine ⟨hy, hA, by omega, hyr, ?_⟩
    exact (H.par_uniq hy hyr (H.tree hy).1 (by rw [br2_A_symm]; exact hA) (by omega)).symm
  have hpar : ∀ x < (c7b_reps fs c).length, x ≠ r →
      trk_par (c7b_sk fs c) (br2_rk (c7b_reps fs c).length (br2_A fs c) r) x =
        br2_par (c7b_reps fs c).length (br2_A fs c) r x := by
    intro x hx hxr
    obtain ⟨e, -, hes, hi, hp, hlt⟩ := HT.par_spec (hlen ▸ hx) hxr
    have hA := br2_inc_adj G hes hi
    have hy := (H.supp _ _ hA).2
    rw [hp] at hlt ⊢
    have hlt' := (rkd hx hy).mp hlt
    have := (H.adj_le hA).2
    exact H.par_uniq hx hxr (H.tree hx).1 hA (by omega)
  have hY := fun {x : Nat} (hx : x < (c7b_reps fs c).length) => br2_lab G hx
  have hpos : r < (c7b_sk fs c).nodes.length := hlen ▸ hr
  refine ⟨kindAt (c7b_sk fs c) r, trk_lab (c7b_sk fs c) r,
    br2_rk (c7b_reps fs c).length (br2_A fs c) r r + 1,
    trk_ext (c7b_sk fs c) (br2_rk (c7b_reps fs c).length (br2_A fs c) r r + 1) r
      (c7b_sk fs c).nodes.length, ?_, ?_, ?_⟩
  · rw [hY hr]
    exact eff_nondynkin_le100 hfs hv hc (c7b_φ_mem fs c hr).1 hC _ (.refl _)
  · refine br2_br HT hB hK hE hF ?_ ?_ ?_ _ r _ _ (Nat.lt_succ_self _) hpos (.inl ⟨rfl, rfl, rfl⟩)
    · intro x hx e he
      have hx' := hlen ▸ hx
      obtain ⟨hy, -, -, hyr, hp⟩ := hchild x hx' e he
      have := br2_mono G hr H hmax _ _ rfl hy hyr
      rw [hp] at this
      rw [hY hy, hY hx']; exact this
    · intro x hx hxr heq e he
      have hx' := hlen ▸ hx
      obtain ⟨hy, hA, hd, hyr, hp⟩ := hchild x hx' e he
      have hm := br2_mono G hr H hmax _ _ rfl hy hyr
      rw [hp] at hm
      rw [hY hy, hY hx'] at ⊢
      rw [hpar x hx' hxr, hY hx', hY (H.par hx' hxr).1] at heq
      refine Nat.lt_of_le_of_ne hm fun e' => ?_
      obtain ⟨p1, p2, p3⟩ := H.par hx' hxr
      exact br2_noPlat G hP hx' hy p1 (fun e'' => by rw [← e''] at p3; omega) hA p2 e' heq.symm
    · intro x hx
      have hx' := hlen ▸ hx
      refine Nat.le_of_not_lt fun h2 => ?_
      obtain ⟨a, ha, b, hb, hne, hPa, hPb⟩ := br2_pair_of_filter (trk_down_nodup HT hx) h2
      simp only [beq_iff_eq] at hPa hPb
      obtain ⟨ya, hAa, -, -, -⟩ := hchild x hx' a ha
      obtain ⟨yb, hAb, -, -, -⟩ := hchild x hx' b hb
      rw [hY ya, hY hx'] at hPa
      rw [hY yb, hY hx'] at hPb
      exact br2_noPlat G hP hx' ya yb hne hAa hAb hPa hPb
  · exact realizes_map (trk_skMap HT (Nat.lt_succ_self _)) hR

end Rooted

end Search
end Catalogue
end N2
