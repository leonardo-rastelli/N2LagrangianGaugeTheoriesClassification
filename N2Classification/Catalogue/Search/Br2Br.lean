import N2Classification.Catalogue.Search.Extract

/-!
# The census relation `Br` on a rooted tree skeleton without plateau

Skeleton-level part of the P6 bridge:
* `br2_role`, `br2_pair`, `br2_edge`: inversion of `repRoles`, `pairOK`, `edgeOK`;
* `br2_fill`: the residuals of a budget-balanced skeleton with tree edges are fillable;
* `br2_br`: on a tree skeleton (`TrkTree`) whose labels are non-increasing away from the root,
  strictly after an equal step, with at most one equal child, the extracted tree satisfies `Br`
  at the root state.
-/

namespace N2
namespace Catalogue
namespace Search

open Semisimple

theorem br2_role {k : Kind} {r : Rep} {ρ : Role} (h : ρ ∈ repRoles k r) :
    (∃ n, k = .fac (.A n) ∧ r = .F ∧ ρ = .suF (n + 1)) ∨
    (k = .fac (.A 1) ∧ r = .F ∧ ρ = .uspF 1) ∨
    (∃ m, k = .fac (.C m) ∧ r = .F ∧ ρ = .uspF m) ∨
    (k = .fac (.A 1) ∧ r = .adj ∧ ρ = .soV 3) ∨
    (k = .fac (.A 3) ∧ r = .L2 ∧ ρ = .soV 6) ∨
    (k = .fac (.C 2) ∧ r = .L2 ∧ ρ = .soV 5) ∨
    (∃ m, k = .fac (.B m) ∧ r = .V ∧ ρ = .soV (2 * m + 1)) ∨
    (∃ m, k = .fac (.D m) ∧ r = .V ∧ ρ = .soV (2 * m)) ∨
    (k = .fac (.B 3) ∧ r = .S ∧ ρ = .so7S) ∨
    (k = .fac .G2 ∧ r = .seven ∧ ρ = .g2F) := by
  unfold repRoles at h
  split at h <;> (try split at h) <;> simp_all

/-- The `SO`-type roles (the non-`USp` end of a half row). -/
def br2_soT (ρ : Role) : Prop :=
  (∃ N, ρ = .soV N) ∨ ρ = .so7S ∨ ρ = .g2F ∨ ρ = .su3Adj ∨ ρ = .so9S

/-- A half row has a `uspF` end and an `SO`-type end; a full row has no `g2F` end and no
`soV`/`so7S`–`uspF` pairing. -/
theorem br2_pair {ρa ρb : Role} {h : Bool} (hp : pairOK ρa ρb h = true) :
    (h = true ∧ ((∃ m, ρb = .uspF m) ∧ br2_soT ρa ∨ (∃ m, ρa = .uspF m) ∧ br2_soT ρb)) ∨
    (h = false ∧ ρa ≠ .g2F ∧ ρb ≠ .g2F ∧ (btFull ρa ρb || btFull ρb ρa) = true) := by
  unfold pairOK at hp
  cases h
  · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    exact .inr ⟨rfl, hp.1.2, hp.2, hp.1.1⟩
  · simp only [if_true, Bool.or_eq_true] at hp
    left; refine ⟨rfl, ?_⟩
    rcases hp with hp | hp
    · left
      cases ρa <;> cases ρb <;> simp_all [btHalf, br2_soT]
    · right
      cases ρa <;> cases ρb <;> simp_all [btHalf, br2_soT]

/-- Inversion of `edgeOK`. -/
theorem br2_edge {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    KAdm ka = true ∧ KAdm kb = true ∧ 0 < dim ka ra ∧ 0 < dim kb rb ∧
    ((ka = .fac (.C 2) ∧ ra = .F ∧ kb = .so4 ∧ rb = .V ∧ h = true) ∨
     (ka = .so4 ∧ ra = .V ∧ kb = .fac (.C 2) ∧ rb = .F ∧ h = true) ∨
     (ka ≠ .so4 ∧ kb ≠ .so4 ∧ ∃ ρa ∈ repRoles ka ra, ∃ ρb ∈ repRoles kb rb,
       pairOK ρa ρb h = true)) := by
  unfold edgeOK at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
  refine ⟨h1, h2, h3, h4, ?_⟩
  split at h5
  · rename_i hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h5
    rcases h5 with ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
    · exact .inl ⟨a, b, c, d, e⟩
    · exact .inr (.inl ⟨a, b, c, d, e⟩)
  · rename_i hs
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hs
    simp only [List.any_eq_true] at h5
    exact .inr (.inr ⟨hs.1, hs.2, h5⟩)

theorem br2_edge_symm {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    edgeOK kb ka rb ra h = true := by
  obtain ⟨h1, h2, h3, h4, H⟩ := br2_edge he
  unfold edgeOK
  simp only [h1, h2, h3, h4, Bool.and_eq_true, decide_eq_true_eq, Bool.true_and, true_and]
  rcases H with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨na, nb, ρa, hρa, ρb, hρb, hp⟩
  · decide
  · decide
  · rw [if_neg (by simp [na, nb])]
    simp only [List.any_eq_true]
    refine ⟨ρb, hρb, ρa, hρa, ?_⟩
    unfold pairOK at hp ⊢
    cases h <;> simp_all [Bool.or_comm, Bool.and_comm]

/-- The modulus of the residual at a node kind (`fillOK`). -/
def br2_mod : Kind → Nat
  | .fac (.A n) => if n = 1 then 1 else 2
  | .fac (.B _) => 4
  | .fac (.D _) => 4
  | .fac .G2 => 4
  | .so4 => 8
  | _ => 1

theorem br2_usp_dim {k : Kind} {r : Rep} {m : Nat} (h : Role.uspF m ∈ repRoles k r) :
    2 ∣ dim k r := by
  rcases br2_role h with ⟨n, -, -, e⟩ | ⟨rfl, rfl, -⟩ | ⟨m', rfl, rfl, -⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
    ⟨-, -, e⟩ | ⟨m', -, -, e⟩ | ⟨m', -, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
  all_goals first | cases e | exact ⟨1, rfl⟩ | exact ⟨m', by simp [dim]⟩

theorem br2_cost_dvd {ka kb : Kind} {ra rb : Rep} {h : Bool} (he : edgeOK ka kb ra rb h = true) :
    br2_mod ka ∣ cost ka ra kb rb h := by
  obtain ⟨-, -, -, -, H⟩ := br2_edge he
  rcases H with ⟨rfl, -, -, -, -⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨-, -, ρa, hρa, ρb, hρb, hp⟩
  · exact Nat.one_dvd _
  · exact ⟨1, rfl⟩
  have hh : ∀ (k : Kind) (r : Rep) (e : Nat), ell k r = e →
      cost k r kb rb h = (if h then 1 else 2) * e * dim kb rb := by
    intro k r e he; unfold cost; rw [he]
  -- the `SO`-type ends: `ell = 2`, the partner of a half row is a `uspF`
  have so : ∀ k r, ell k r = 2 → (br2_soT ρa) → 4 ∣ cost k r kb rb h := by
    intro k r he hs
    rw [hh k r 2 he]
    rcases br2_pair hp with ⟨rfl, ⟨⟨m, rfl⟩, -⟩ | ⟨⟨m, rfl⟩, hs'⟩⟩ | ⟨rfl, -⟩
    · obtain ⟨q, hq⟩ := br2_usp_dim hρb; rw [hq]; exact ⟨q, by simp <;> omega⟩
    · rcases hs with ⟨N, h'⟩ | h' | h' | h' | h' <;> cases h'
    · exact ⟨dim kb rb, by simp <;> omega⟩
  rcases br2_role hρa with ⟨n, rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨m, rfl, -, -⟩ | ⟨rfl, -, -⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  · show (if n = 1 then 1 else 2) ∣ _
    split
    · exact Nat.one_dvd _
    · rcases br2_pair hp with ⟨-, ⟨-, hs⟩ | ⟨⟨m, hm⟩, -⟩⟩ | ⟨rfl, -⟩
      · rcases hs with ⟨N, h'⟩ | h' | h' | h' | h' <;> cases h'
      · cases hm
      · unfold cost; exact ⟨ell (.fac (.A n)) .F * dim kb rb, by simp [Nat.mul_assoc]⟩
  · exact Nat.one_dvd _
  · exact Nat.one_dvd _
  · exact Nat.one_dvd _
  · show 2 ∣ _; unfold cost; exact ⟨(if h then 1 else 2) * dim kb rb, by simp [ell]; cases h <;> simp <;> omega⟩
  · exact Nat.one_dvd _
  · exact so _ _ rfl (.inl ⟨_, rfl⟩)
  · exact so _ _ rfl (.inl ⟨_, rfl⟩)
  · exact so _ _ rfl (.inr (.inl rfl))
  · exact so _ _ rfl (.inr (.inr (.inl rfl)))

theorem br2_lsum_dvd {m : Nat} : ∀ l : List Nat, (∀ x ∈ l, m ∣ x) → m ∣ lsum l
  | [], _ => ⟨0, rfl⟩
  | x :: l, h => by
    rw [Quiver.lsum_cons]
    exact Nat.dvd_add (h x List.mem_cons_self) (br2_lsum_dvd l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem br2_lsum_ge {f : Edge → Nat} : ∀ {l : List Edge} {e : Edge}, e ∈ l → f e ≤ lsum (l.map f)
  | [], _, h => by simp at h
  | x :: l, e, h => by
    rw [List.map_cons, Quiver.lsum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := br2_lsum_ge (f := f) h; omega

theorem br2_budget_dvd {k : Kind} (hk : KAdm k = true) : br2_mod k ∣ budget k := by
  match k, hk with
  | .fac (.A n), _ =>
    show (if n = 1 then 1 else 2) ∣ 4 * (n + 1)
    split
    · exact Nat.one_dvd _
    · exact ⟨2 * (n + 1), by omega⟩
  | .fac (.B n), hk =>
    simp [KAdm] at hk; show 4 ∣ 4 * (2 * n + 1) - 8; exact ⟨2 * n - 1, by omega⟩
  | .fac (.C n), _ => exact Nat.one_dvd _
  | .fac (.D n), hk =>
    simp [KAdm] at hk; show 4 ∣ 4 * (2 * n) - 8; exact ⟨2 * n - 2, by omega⟩
  | .fac .G2, _ => exact ⟨4, rfl⟩
  | .so4, _ => exact ⟨1, rfl⟩

/-- An edge at `x`, seen from `x`, is a tree edge. -/
theorem br2_edge_at {s : Skeleton}
    (hE : ∀ e ∈ s.edges, edgeOK (kindAt s e.a) (kindAt s e.b) e.ra e.rb e.half = true)
    {x : Nat} {e : Edge} (he : e ∈ s.edges) (hi : trk_inc x e = true) :
    edgeOK (kindAt s x) (kindAt s (trk_oth x e)) (trk_hr x e) (trk_tr x e) e.half = true := by
  rcases trk_ends hi with ⟨rfl, ho⟩ | ⟨rfl, ho, hne⟩
  · rw [ho]; simp only [trk_hr, trk_tr, if_true]; exact hE e he
  · rw [ho]; simp only [trk_hr, trk_tr, if_neg hne]; exact br2_edge_symm (hE e he)

/-- **Residuals are fillable.** -/
theorem br2_fill {s : Skeleton} (hB : budgetOK s = true) (hl : ∀ e ∈ s.edges, e.a ≠ e.b)
    (hE : ∀ e ∈ s.edges, edgeOK (kindAt s e.a) (kindAt s e.b) e.ra e.rb e.half = true)
    {x : Nat} (hx : x < s.nodes.length) (hK : KAdm (kindAt s x) = true)
    (h4 : kindAt s x = .so4 → ∃ e ∈ s.edges, trk_inc x e = true) :
    fillOK (kindAt s x) (trk_res s x) = true := by
  have hb := List.all_eq_true.mp hB x (List.mem_range.mpr hx)
  simp only [beq_iff_eq] at hb
  rw [trk_load s hl] at hb
  have hdl : br2_mod (kindAt s x) ∣ lsum ((trk_incE s x).map (trk_cost s x)) := by
    refine br2_lsum_dvd _ fun c hc => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have hm := List.mem_filter.mp he
    exact br2_cost_dvd (br2_edge_at hE hm.1 hm.2)
  have hb' : lsum ((trk_incE s x).map (trk_cost s x)) + trk_res s x = budget (kindAt s x) := hb
  have hdb := br2_budget_dvd hK
  have hdr : br2_mod (kindAt s x) ∣ trk_res s x := (Nat.dvd_add_right hdl).mp (hb' ▸ hdb)
  have key : kindAt s x = .so4 → trk_res s x = 0 := by
    intro hk4
    obtain ⟨e, he, hi⟩ := h4 hk4
    have hm : e ∈ trk_incE s x := List.mem_filter.mpr ⟨he, hi⟩
    have hge := br2_lsum_ge (f := trk_cost s x) hm
    have hd := br2_edge (br2_edge_at hE he hi)
    have hc := br2_cost_dvd (br2_edge_at hE he hi)
    have hpos : 0 < trk_cost s x e := by
      unfold trk_cost cost
      have : 0 < ell (kindAt s x) (trk_hr x e) := by unfold ell; split <;> omega
      exact Nat.mul_pos (Nat.mul_pos (by split <;> omega) this) hd.2.2.2.1
    obtain ⟨q, hq⟩ := hc
    have hq' : trk_cost s x e = br2_mod (kindAt s x) * q := hq
    rw [hk4] at hb' hq'
    have : trk_cost s x e = 8 * q := hq'
    have : budget .so4 = 8 := rfl
    have : 1 ≤ q := by omega
    omega
  generalize kindAt s x = k at hK hdr key
  match k, hK with
  | .fac (.A n), _ =>
    simp only [fillOK, Bool.or_eq_true, beq_iff_eq]
    by_cases h : n = 1
    · exact .inl h
    · right; have : 2 ∣ trk_res s x := by simpa [br2_mod, h] using hdr
      exact Nat.mod_eq_zero_of_dvd this
  | .fac (.B n), _ => simp only [fillOK, beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hdr
  | .fac (.C n), _ => rfl
  | .fac (.D n), _ => simp only [fillOK, beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hdr
  | .fac .G2, _ => simp only [fillOK, beq_iff_eq]; exact Nat.mod_eq_zero_of_dvd hdr
  | .so4, _ => simp only [fillOK, beq_iff_eq]; exact key rfl

/-! ## The census relation on the extracted tree -/

section Tree
variable {s : Skeleton} {rk : Nat → Nat} {r : Nat}

/-- The edges at `y` are its up edges and its down edges. -/
theorem br2_inc_perm (H : TrkTree s rk r) (y : Nat) :
    (trk_incE s y).Perm (trk_upE s rk y ++ trk_down s rk y) := by
  have := List.filter_append_perm (fun e => decide (rk y < rk (trk_oth y e))) (trk_incE s y)
  refine this.symm.trans (List.Perm.of_eq ?_)
  unfold trk_incE trk_upE trk_down
  rw [List.filter_filter, List.filter_filter]
  congr 1
  · apply List.filter_congr; intro e _; simp [Bool.and_comm]
  · apply List.filter_congr; intro e he
    by_cases hi : trk_inc y e = true
    · have := (H.inc he hi).2.2
      simp only [hi, Bool.and_true, Bool.true_and]
      rw [Bool.eq_iff_iff]; simp; omega
    · simp [Bool.eq_false_iff.mpr hi]

/-- A child has exactly one edge towards its parent. -/
theorem br2_trkOne (H : TrkTree s rk r) {x : Nat} {e : Edge} (he : e ∈ trk_down s rk x) :
    TrkOne s (trk_oth x e) x e := by
  obtain ⟨hes, hi, hlt⟩ := trk_mem_down.mp he
  obtain ⟨hyr, hp, -, hy, hx⟩ := H.child he
  have hab := H.loop hes
  obtain ⟨e', hu, -, -, -, -⟩ := H.par_spec hy hyr
  have hm : e ∈ trk_upE s rk (trk_oth x e) :=
    trk_mem_upE.mpr ⟨hes, trk_inc_oth x e, by rw [trk_oth_oth hab hi]; exact hlt⟩
  rw [hu, List.mem_singleton] at hm
  subst hm
  refine ⟨hes, trk_inc_oth x e, trk_oth_oth hab hi, ?_⟩
  refine (br2_inc_perm H _).trans ?_
  rw [hu, H.ch_down hy (.inr ⟨hyr, hp.symm⟩)]
  rfl

theorem br2_eqCount (f : Nat) (x : Nat) (L : List Edge)
    (hf : ∀ e ∈ L, (trk_ext s f (trk_oth x e) x).y = trk_lab s (trk_oth x e)) (y : Nat) :
    eqCount y (L.map fun e => (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x)) =
      (L.filter fun e => trk_lab s (trk_oth x e) == y).length := by
  unfold eqCount
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro e he
  simp only [Function.comp, hf e he]

/-- **`Br` on the extracted tree.** -/
theorem br2_br (H : TrkTree s rk r) (hB : budgetOK s = true)
    (hK : ∀ x < s.nodes.length, KAdm (kindAt s x) = true)
    (hE : ∀ e ∈ s.edges, edgeOK (kindAt s e.a) (kindAt s e.b) e.ra e.rb e.half = true)
    (hF : ∀ x < s.nodes.length, fillOK (kindAt s x) (trk_res s x) = true)
    (hmono : ∀ x < s.nodes.length, ∀ e ∈ trk_down s rk x,
      trk_lab s (trk_oth x e) ≤ trk_lab s x)
    (hstrict : ∀ x < s.nodes.length, x ≠ r → trk_lab s x = trk_lab s (trk_par s rk x) →
      ∀ e ∈ trk_down s rk x, trk_lab s (trk_oth x e) < trk_lab s x)
    (hcap : ∀ x < s.nodes.length,
      ((trk_down s rk x).filter fun e => trk_lab s (trk_oth x e) == trk_lab s x).length ≤ 1) :
    ∀ f x p st, rk x < f → x < s.nodes.length →
      ((x = r ∧ p = s.nodes.length ∧ st = ⟨kindAt s r, 0, [], trk_lab s r, true, false⟩) ∨
        (x ≠ r ∧ p = trk_par s rk x ∧ st.root = false ∧ st.yp = trk_lab s p ∧ TrkSt s x p st)) →
      Br f st (trk_ext s f x p) := by
  have hl := fun e he => H.loop (s := s) (e := e) he
  intro f
  induction f with
  | zero => intro x p st h; omega
  | succ f ih =>
    intro x p st hf hx hst
    have hch : trk_ch s x p = trk_down s rk x := by
      rcases hst with ⟨rfl, rfl, -⟩ | ⟨hr, rfl, -⟩
      · exact H.ch_down hx (.inl ⟨rfl, rfl⟩)
      · exact H.ch_down hx (.inr ⟨hr, rfl⟩)
    have hchk : ∀ e ∈ trk_down s rk x, (trk_ext s f (trk_oth x e) x).k = kindAt s (trk_oth x e) ∧
        (trk_ext s f (trk_oth x e) x).y = trk_lab s (trk_oth x e) := by
      intro e he
      have := (H.child he).2.2.1
      exact ⟨trk_ext_k s (by omega), trk_ext_y s (by omega)⟩
    have hb := List.all_eq_true.mp hB x (List.mem_range.mpr hx)
    simp only [beq_iff_eq] at hb
    rw [trk_load s hl, lsum_perm' ((br2_inc_perm H x).map _)] at hb
    have ecost : ((trk_down s rk x).map fun e =>
        (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x)).map (pcost (kindAt s x)) =
        (trk_down s rk x).map (trk_cost s x) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp, pcost, trk_cost, (hchk e he).1]
    have euse : ((trk_down s rk x).map fun e =>
        (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x)).map (use (kindAt s x)) =
        (trk_down s rk x).map fun e => (trk_hr x e, kindAt s (trk_oth x e), trk_tr x e) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp, use, (hchk e he).1]
    have hcnt := br2_eqCount f x (trk_down s rk x) (fun e he => (hchk e he).2) (trk_lab s x)
    rw [trk_ext_succ, hch]
    -- the shared part: children
    have kids : ∀ c ∈ (trk_down s rk x).map fun e =>
        (trk_hr x e, trk_tr x e, e.half, trk_ext s f (trk_oth x e) x),
        edgeOK (kindAt s x) c.2.2.2.k c.1 c.2.1 c.2.2.1 = true ∧
          Br f (cst st (trk_lab s x) (kindAt s x) c.2.2.2.k c.1 c.2.1 c.2.2.1) c.2.2.2 := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hes, hi, -⟩ := trk_mem_down.mp he
      obtain ⟨hyr, hp, hlt, hy, -⟩ := H.child he
      have hab := hl e hes
      simp only [(hchk e he).1]
      refine ⟨br2_edge_at hE hes hi, ih _ _ _ (by omega) hy (.inr ⟨hyr, hp.symm, rfl, rfl, ?_⟩)⟩
      have hh := trk_hr_oth hab hi
      refine ⟨rfl, e, br2_trkOne H he, ?_, ?_, ?_⟩
      · simp only [cst, hh.1, hh.2]
      · simp only [cst, hh.1, hh.2]
      · have hm := hmono x hx e he
        dsimp only [labOK, cst]
        simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq,
          Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨hm, ?_⟩
        cases hsr : (st.root || trk_lab s x != st.yp)
        · right
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hsr
          rcases hst with ⟨-, -, rfl⟩ | ⟨hr, rfl, -, hyp, -⟩
          · simp at hsr
          · exact hstrict x hx hr (hsr.2.trans hyp) e he
        · left; rfl
    rcases hst with ⟨rfl, rfl, rfl⟩ | ⟨hr, rfl, hroot, hyp, hk, e₀, one, hup, hpc, hlab⟩
    · -- the root
      have hinc : trk_incE s x = trk_down s rk x := by
        rw [← hch]; unfold trk_incE trk_ch
        apply List.filter_congr; intro e he
        by_cases hi : trk_inc x e = true
        · have := (H.inc he hi).2.1
          simp [hi]; omega
        · simp [Bool.eq_false_iff.mpr hi]
      have hup' : trk_upE s rk x = [] := by
        have := (br2_inc_perm H x).length_eq
        rw [hinc, List.length_append] at this
        exact List.length_eq_zero_iff.mp (by omega)
      refine ⟨rfl, hK x hx, ?_, by simp [labOK], ?_, hF x hx, ?_, kids⟩
      · simp only [List.nil_append]
        rw [euse]; unfold trk_lab trk_use; rw [hinc]
      · simp only [Nat.zero_add]
        rw [ecost]; rw [hup', List.nil_append] at hb
        unfold trk_res dfltNode; omega
      · rw [hcnt]; simp only [cap, Bool.true_or, if_true]; exact hcap x hx
    · obtain ⟨he₀, hi₀, ho₀, hperm⟩ := one
      obtain ⟨e', hu, -, -, -, hlt'⟩ := H.par_spec hx hr
      have hm₀ : e₀ ∈ trk_upE s rk x := trk_mem_upE.mpr ⟨he₀, hi₀, by rw [ho₀]; exact hlt'⟩
      rw [hu, List.mem_singleton] at hm₀
      subst hm₀
      refine ⟨hk.symm, hK x hx, ?_, hlab, ?_, hF x hx, ?_, kids⟩
      · rw [euse, hup]; unfold trk_lab
        apply labelOf_perm
        unfold trk_use
        refine (hperm.map _).trans ?_
        rw [hch, List.map_cons, ho₀]
        exact List.Perm.refl _
      · rw [ecost, hpc]; rw [hu] at hb
        simp only [List.cons_append, List.nil_append, List.map_cons, Quiver.lsum_cons] at hb
        unfold trk_res dfltNode
        have : trk_cost s x e₀ = cost (kindAt s x) (trk_hr x e₀) (kindAt s (trk_par s rk x))
            (trk_tr x e₀) e₀.half := by unfold trk_cost; rw [ho₀]
        omega
      · rw [hcnt]
        unfold cap
        rw [hroot, Bool.false_or]
        by_cases heq : trk_lab s x = st.yp
        · have hz : ((trk_down s rk x).filter fun e => trk_lab s (trk_oth x e) == trk_lab s x) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            have := hstrict x hx hr (heq.trans hyp) e he
            simp only [beq_iff_eq]; omega
          rw [hz]; exact Nat.zero_le _
        · rw [if_pos (by simp [heq])]; exact hcap x hx
