import N2Classification.Higgsless.Cover.ETList

/-!
# Counting `n_h` and `n_v` on a realised skeleton (`mec_`)

For a flavor-free realisation of a skeleton `s` with only half edges:
* `mec_nV_eq`: `nV fs = mecNV s` (`n_v` is the sum of the dimensions of the node groups; `SO(4)`
  nodes count `3 + 3`, `USp(4)` and `SO(5)` both `10`);
* `mec_nH2_ge`: `mecNH2 s ≤ nH2 fs c`, where `mecNH2 s` counts every edge hyper exactly
  (`dim · dim`) and, at every node whose residual passes the leaf test `tk_leafOK`, one local
  `½□` (`tk_leaf`).
* `mec_not_nmh`: if `2 · mecNV s < mecNH2 s` (a `decide` check on the literal), no realisation
  satisfies `NoMoreHypers`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Dimension of the hyper of a half edge. -/
def mecEdgeD (s : Skeleton) (e : Edge) : Nat := dim (kindAt s e.a) e.ra * dim (kindAt s e.b) e.rb

/-- The forced leaf at node `i`. -/
def mecLeafD (s : Skeleton) (i : Nat) : Nat :=
  if tk_leafOK (kindAt s i) (s.nodes.getD i dfltNode).residual then
    match leafRole (kindAt s i) with
    | some ρ => ρ.dimR
    | none => 0
  else 0

/-- Minimum of a list (`0` for the empty list). -/
def mecMinAux (x : Nat) : List Nat → Nat
  | [] => x
  | y :: l => min x (mecMinAux y l)

def mecMinL : List Nat → Nat
  | [] => 0
  | x :: l => mecMinAux x l

/-- Ratio bound for the local fill of residual `r` at a factor `f` with a table: every fitting
pseudoreal irrep has `dim ≥ (dim_e / ind_e) · ind`, and the fill has total index `r T / budget`. -/
def mecFillF (k : Kind) (f : Factor) (r : Nat) : Nat :=
  match tabOf f with
  | none => 0
  | some t => if 2 * r ≤ budget k then
      mecMinL ((t.ents.filter fun e => e.pr && decide (budget k * e.ind ≤ r * t.T)).map
        fun e => e.dim * (r * t.T) / (e.ind * budget k))
    else 0

/-- The fill bound at node `i`. -/
def mecFillD (s : Skeleton) (i : Nat) : Nat :=
  if kindAt s i = .so4 then 0 else
    mecMinL ((kindFacs (kindAt s i)).map fun f =>
      mecFillF (kindAt s i) f (s.nodes.getD i dfltNode).residual)

/-- The local bound at node `i`. -/
def mecNodeD (s : Skeleton) (i : Nat) : Nat := max (mecLeafD s i) (mecFillD s i)

/-- Lower bound for `2 n_h`. -/
def mecNH2 (s : Skeleton) : Nat :=
  lsum (s.edges.map (mecEdgeD s)) + lsum ((List.range s.nodes.length).map (mecNodeD s))

/-- Dimension of the group of a node kind. -/
def mecKDim : Kind → Nat
  | .fac g => g.data.dimG
  | .so4 => 6

/-- `n_v`. -/
def mecNV (s : Skeleton) : Nat := lsum ((List.range s.nodes.length).map fun i => mecKDim (kindAt s i))

/-! ## List sums -/

theorem mec_lsum_flatMap {α β : Type} (g : β → Nat) (f : α → List β) :
    ∀ L : List α, lsum ((L.flatMap f).map g) = lsum (L.map fun x => lsum ((f x).map g))
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, List.map_append, Quiver.lsum_append, List.map_cons, Quiver.lsum_cons,
      mec_lsum_flatMap g f L]

theorem mec_lsum_getD {α : Type} (F : α → Nat) (d : α) :
    ∀ l : List α, lsum (l.map F) = lsum ((List.range l.length).map fun a => F (l.getD a d))
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, Quiver.lsum_cons,
      Quiver.lsum_cons, List.map_map, mec_lsum_getD F d l]
    rfl

theorem mec_lsum_range_succ (f : Nat → Nat) (n : Nat) :
    lsum ((List.range (n + 1)).map f) = lsum ((List.range n).map f) + f n := by
  rw [List.range_succ, List.map_append, Quiver.lsum_append]; rfl

theorem mec_lsum_erase {α : Type} [DecidableEq α] (g : α → Nat) {L : List α} {x : α}
    (hx : x ∈ L) : lsum (L.map g) = g x + lsum ((L.erase x).map g) := by
  rw [Quiver.lsum_perm ((List.perm_cons_erase hx).map g)]; rfl

/-- Injective choice of list members. -/
theorem mec_lsum_le_inj {α : Type} [DecidableEq α] (g : α → Nat) (f : Nat → Nat) (H : Nat → α) :
    ∀ (n : Nat) (L : List α), L.Nodup → (∀ i < n, 0 < f i → H i ∈ L ∧ f i ≤ g (H i)) →
      (∀ i < n, ∀ j < n, 0 < f i → 0 < f j → H i = H j → i = j) →
      lsum ((List.range n).map f) ≤ lsum (L.map g)
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, L, hnd, hmem, hinj => by
    rw [mec_lsum_range_succ]
    by_cases h0 : f n = 0
    · rw [h0, Nat.add_zero]
      exact mec_lsum_le_inj g f H n L hnd (fun i hi h => hmem i (by omega) h)
        (fun i hi j hj => hinj i (by omega) j (by omega))
    · obtain ⟨hn, hle⟩ := hmem n (by omega) (by omega)
      rw [mec_lsum_erase g hn]
      have ih := mec_lsum_le_inj g f H n (L.erase (H n)) (hnd.erase _)
        (fun i hi h => by
          refine ⟨(List.mem_erase_of_ne fun e => ?_).mpr (hmem i (by omega) h).1,
            (hmem i (by omega) h).2⟩
          have := hinj i (by omega) n (by omega) h (by omega) e; omega)
        (fun i hi j hj => hinj i (by omega) j (by omega))
      omega

/-! ## `n_v` -/

theorem mec_kdim {k : Kind} {f : Factor} (h : KindOK k f) (hk : k ≠ .so4) :
    f.data.dimG = mecKDim k := by
  cases k with
  | so4 => exact absurd rfl hk
  | fac g =>
    obtain ⟨_, h1 | ⟨rfl, rfl⟩⟩ := h
    · subst h1; rfl
    · decide

theorem mec_nV_eq {s : Skeleton} {fs : List Factor} {c : List SHyper} (D : RealData s fs c) :
    nV fs = mecNV s := by
  unfold nV mecNV
  rw [mec_lsum_getD (fun f : Factor => f.data.dimG) .G2 fs]
  rw [← Quiver.lsum_perm (D.perm.map (fun a => (fs.getD a .G2).data.dimG))]
  unfold facList
  rw [mec_lsum_flatMap]
  refine Quiver.lsum_map_congr _ fun i hi => ?_
  have hi' := List.mem_range.mp hi
  unfold nodeFacs
  split
  · next hk =>
    have k1 := D.kind i hi' (D.φ i) (by unfold nodeFacs; rw [if_pos hk]; simp)
    have k2 := D.kind i hi' (D.ψ i) (by unfold nodeFacs; rw [if_pos hk]; simp)
    rw [hk] at k1 k2
    simp only [KindOK] at k1 k2
    rw [hk]
    simp only [List.map_cons, List.map_nil, Quiver.lsum_cons, k1, k2]
    decide
  · next hk =>
    have k1 := D.kind i hi' (D.φ i) (by unfold nodeFacs; rw [if_neg hk]; simp)
    simp only [List.map_cons, List.map_nil, Quiver.lsum_cons]
    rw [mec_kdim k1 hk]; rfl

/-! ## `n_h` -/

theorem mec_fprod_split {n a : Nat} (ha : a < n) (f : Nat → Nat) :
    fprod n f = f a * fprod n (fun b => if b = a then 1 else f b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ, fprod_succ]
    by_cases han : a = n
    · subst han
      rw [if_pos rfl, fprod_congr (g := f) (fun b hb => if_neg (by omega))]
      rw [Nat.mul_one, Nat.mul_comm]
    · rw [ih (by omega), if_neg (Ne.symm han)]
      rw [Nat.mul_assoc]

theorem mec_hdim_split (gs : List SimpleData) (h : SHyper) {a : Nat} (ha : a < gs.length) :
    hdim gs h = (fac gs a).dim (wAt h a) * dimExcept gs h a := by
  unfold hdim dimExcept
  exact mec_fprod_split ha _

/-- **The hyper of a half edge has dimension `mecEdgeD`.** -/
theorem mec_edge_dim {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (D : RealData s fs c) {e : Edge} (he : e ∈ s.edges) {h : SHyper} (hh : h.half = true)
    (hE : EdgeHyp fs D.φ D.ψ s e h) : mulH h * hdim (gaugeOf fs) h = mecEdgeD s e := by
  obtain ⟨hV, hE⟩ := hE
  have hF : Fmt (gaugeOf fs) h := ⟨hV.1, hV.2.1⟩
  have hmul : mulH h = 1 := by unfold mulH; rw [hh]; rfl
  rw [hmul, Nat.one_mul]
  have hl := len_gaugeOf fs
  split at hE
  · next hk =>
    obtain ⟨hka, hra, hrb, _, _, g, hu, hx, hy⟩ := hE
    have hbl := (D.ends e he).2
    have kx := D.kind e.b hbl (D.φ e.b) (by unfold nodeFacs; rw [if_pos hk]; simp)
    have ky := D.kind e.b hbl (D.ψ e.b) (by unfold nodeFacs; rw [if_pos hk]; simp)
    rw [hk] at kx ky
    simp only [KindOK] at kx ky
    have hu' : D.φ e.a < fs.length := hl ▸ g.2.2.2.1
    have hx' : D.φ e.b < fs.length := hl ▸ g.2.2.2.2.1
    have hy' : D.ψ e.b < fs.length := hl ▸ g.2.2.2.2.2.1
    obtain ⟨-, Du, -, -⟩ := roleFacts_at hfs hF hu' hu
    rw [mec_hdim_split _ h g.2.2.2.1, dimExcept_three' (hwf_of hfs) g, fac_gaugeOf fs hu', Du,
      fac_gaugeOf fs hx', fac_gaugeOf fs hy', kx, ky, hx, hy, A1_facts.2.1]
    unfold mecEdgeD; rw [hka, hra, hrb, hk]; rfl
  · next hk =>
    obtain ⟨g, ⟨ρa, h1, h2⟩, ⟨ρb, h3, h4⟩⟩ := hE
    have ha' : D.φ e.a < fs.length := hl ▸ g.2.1
    have hb' : D.φ e.b < fs.length := hl ▸ g.2.2.1
    obtain ⟨-, Da, -, -⟩ := roleFacts_at hfs hF ha' h2
    obtain ⟨-, Db, -, -⟩ := roleFacts_at hfs hF hb' h4
    rw [mec_hdim_split _ h g.2.1, dimExcept_gon2 (hwf_of hfs) g, fac_gaugeOf fs ha', Da,
      fac_gaugeOf fs hb', Db]
    unfold mecEdgeD
    rw [(roleOf_facts h1).2, (roleOf_facts h3).2]

/-- A local hyper at `a` has dimension `dim` at `a`. -/
theorem mec_local_dim {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {h : SHyper} {a : Nat}
    (hl : LocalAt (gaugeOf fs) h a) :
    hdim (gaugeOf fs) h = (fac (gaugeOf fs) a).dim (wAt h a) := by
  rw [mec_hdim_split _ h hl.1]
  have : dimExcept (gaugeOf fs) h a = 1 := by
    unfold dimExcept
    apply fprod_one
    intro b hb
    split
    · rfl
    · next hba =>
      have := hl.2.2 b hb hba; unfold TrivAt at this
      rw [this]; exact dim_zeroW (hwf_of hfs b hb)
  rw [this, Nat.mul_one]

theorem mec_allHalf_R {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (D : RealData s fs c) (hhalf : ∀ e ∈ s.edges, e.half = true) :
    lsum ((D.R.flatMap Prod.snd).map fun h => mulH h * hdim (gaugeOf fs) h) =
      lsum (s.edges.map (mecEdgeD s)) := by
  rw [mec_lsum_flatMap, ← D.hR, List.map_map]
  refine Quiver.lsum_map_congr _ fun p hp => ?_
  have hpe : p.1 ∈ s.edges := by rw [← D.hR]; exact List.mem_map_of_mem hp
  rcases D.real p hp with ⟨h, hs, hh, hE⟩ | ⟨_, _, _, hf, _⟩
  · rw [hs]
    show mulH h * hdim (gaugeOf fs) h + 0 = _
    rw [Nat.add_zero, mec_edge_dim hfs D hpe (hh.trans (hhalf _ hpe)) hE]; rfl
  · rw [hhalf _ hpe] at hf; exact absurd hf (by decide)

theorem mec_minAux_le : ∀ {l : List Nat} {y x : Nat}, x ∈ y :: l → mecMinAux y l ≤ x
  | [], _, _, h => by simp at h; subst h; exact Nat.le_refl _
  | z :: l, y, x, h => by
    unfold mecMinAux
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (mec_minAux_le h)

theorem mec_minL_le {l : List Nat} {x : Nat} (h : x ∈ l) : mecMinL l ≤ x := by
  cases l with
  | nil => exact absurd h (by simp)
  | cons y l => exact mec_minAux_le h

theorem mec_minL_zero {l : List Nat} (h : ∀ x ∈ l, x = 0) : mecMinL l = 0 := by
  cases l with
  | nil => rfl
  | cons y l => exact Nat.le_zero.mp (Nat.le_trans (mec_minAux_le List.mem_cons_self)
      (Nat.le_of_eq (h y List.mem_cons_self)))

theorem mec_lsum_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, lsum (l.map fun x => f x + g x) = lsum (l.map f) + lsum (l.map g)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, Quiver.lsum_cons, mec_lsum_add f g l]; omega

theorem mec_lsum_mul_le {α : Type} (F G : α → Nat) (A B : Nat) :
    ∀ l : List α, (∀ x ∈ l, A * F x ≤ B * G x) → A * lsum (l.map F) ≤ B * lsum (l.map G)
  | [], _ => by simp [lsum]
  | x :: l, h => by
    simp only [List.map_cons, Quiver.lsum_cons, Nat.mul_add]
    have := mec_lsum_mul_le F G A B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

theorem mec_sum_ind_le (g : Nat) (P : Nat → Bool) :
    ∀ n : Nat, (∀ i < n, ∀ j < n, P i = true → P j = true → i = j) →
      lsum ((List.range n).map fun i => if P i then g else 0) ≤ g
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    rw [mec_lsum_range_succ]
    by_cases hn : P n = true
    · rw [if_pos hn]
      have : lsum ((List.range n).map fun i => if P i then g else 0) = 0 := by
        apply lsum_zero_of
        intro i hi
        have hi' := List.mem_range.mp hi
        rw [if_neg]; intro hp; have := h i (by omega) n (by omega) hp hn; omega
      omega
    · rw [if_neg hn, Nat.add_zero]
      exact mec_sum_ind_le g P n (fun i hi j hj => h i (by omega) j (by omega))

theorem mec_disj_sum {α : Type} (G : α → Nat) (p : Nat → α → Bool) (n : Nat) :
    ∀ L : List α, (∀ x ∈ L, ∀ i < n, ∀ j < n, p i x = true → p j x = true → i = j) →
      lsum ((List.range n).map fun i => lsum ((L.filter (p i)).map G)) ≤ lsum (L.map G)
  | [], _ => by
    have e0 : ∀ i, lsum ((([] : List α).filter (p i)).map G) = 0 := fun _ => rfl
    rw [Quiver.lsum_map_congr _ (fun i _ => e0 i), lsum_zero_of (fun _ _ => rfl)]
    exact Nat.zero_le _
  | x :: L, hd => by
    have e : ∀ i, lsum (((x :: L).filter (p i)).map G) =
        (if p i x then G x else 0) + lsum ((L.filter (p i)).map G) := by
      intro i
      rw [List.filter_cons]
      split
      · rfl
      · rw [Nat.zero_add]
    rw [Quiver.lsum_map_congr _ (fun i _ => e i), mec_lsum_add, List.map_cons, Quiver.lsum_cons]
    have h1 : lsum ((List.range n).map fun i => if p i x = true then G x else 0) ≤ G x :=
      mec_sum_ind_le (G x) (fun i => p i x) n (fun i hi j hj => hd x List.mem_cons_self i hi j hj)
    have h2 := mec_disj_sum G p n L (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    omega

section Node
variable {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
  (hff : FlavorFree fs c) (D : RealData s fs c)

open Classical in
/-- `h` is local at node `i`. -/
noncomputable def mecP (i : Nat) (h : SHyper) : Bool := decide (LocalAt (gaugeOf fs) h (D.φ i))

theorem mecP_iff {i : Nat} {h : SHyper} : mecP D i h = true ↔ LocalAt (gaugeOf fs) h (D.φ i) := by
  unfold mecP; simp

/-- The local hypers at node `i`. -/
noncomputable def mecLoc (i : Nat) : List SHyper := D.Lc.filter (mecP D i)

include hfs hff in
theorem mec_G_local {h : SHyper} (hm : h ∈ D.Lc) {a : Nat} (hl : LocalAt (gaugeOf fs) h a) :
    mulH h * hdim (gaugeOf fs) h = (fac (gaugeOf fs) a).dim (wAt h a) := by
  have hmul : mulH h = 1 := by unfold mulH; rw [hff.1 h (D.mem_c_of_Lc hm)]; rfl
  rw [hmul, Nat.one_mul, mec_local_dim hfs hl]

include hfs hff in
theorem mec_leaf_le (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) :
    mecLeafD s i ≤ lsum ((mecLoc D i).map fun h => mulH h * hdim (gaugeOf fs) h) := by
  unfold mecLeafD
  split
  · next hok =>
    cases hρ : leafRole (kindAt s i) with
    | none => exact Nat.zero_le _
    | some ρ =>
      obtain ⟨h, hm, hl, hr⟩ := tk_leaf hfs hff D hD hi hρ hok
      have hφ := D.φ_lt hi
      have hF : Fmt (gaugeOf fs) h := ⟨(D.loc h hm).1.1, (D.loc h hm).1.2.1⟩
      obtain ⟨-, Dd, -, -⟩ := roleFacts_at hfs hF hφ hr
      have hin : h ∈ mecLoc D i := List.mem_filter.mpr ⟨hm, (mecP_iff D).mpr hl⟩
      refine Nat.le_trans ?_ (tk_le_lsum (f := fun h => mulH h * hdim (gaugeOf fs) h) hin)
      show ρ.dimR ≤ mulH h * hdim (gaugeOf fs) h
      rw [mec_G_local hfs hff D hm hl, fac_gaugeOf fs hφ, Dd]
      exact Nat.le_refl _
  · exact Nat.zero_le _

include hfs hff in
theorem mec_fill_le (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) :
    mecFillF (kindAt s i) (fs.getD (D.φ i) .G2) (s.nodes.getD i dfltNode).residual ≤
      lsum ((mecLoc D i).map fun h => mulH h * hdim (gaugeOf fs) h) := by
  let a := D.φ i
  have ha : a < fs.length := D.φ_lt hi
  have hmemφ : a ∈ nodeFacs s D.φ D.ψ i := self_mem_nodeFacs i
  have hres := hD i hi a hmemφ
  have hbud := budget_pos_of (D.kind i hi a hmemφ)
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres
  generalize hk : kindAt s i = k at hres hbud
  have hfac : fac (gaugeOf fs) a = (fs.getD a .G2).data := fac_gaugeOf fs ha
  let F := contribAt (gaugeOf fs) a
  let G : SHyper → Nat := fun h => mulH h * hdim (gaugeOf fs) h
  let L := mecLoc D i
  have hsplit : lsum (D.Lc.map F) = lsum (L.map F) := by
    have hp := List.filter_append_perm (mecP D i) D.Lc
    rw [← Quiver.lsum_perm (hp.map F), List.map_append, Quiver.lsum_append]
    have : lsum ((D.Lc.filter fun h => !mecP D i h).map F) = 0 := by
      apply lsum_zero_of
      intro h hm
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hm
      have hn' : ¬ LocalAt (gaugeOf fs) h a := fun hl => by
        rw [(mecP_iff D).mpr hl] at hn; exact absurd hn (by decide)
      obtain ⟨_, a', ha'⟩ := D.loc h hm
      have hne : a ≠ a' := fun e => hn' (e ▸ ha')
      exact contribAt_trivial _ _ _ (ha'.2.2 _ (by rw [len_gaugeOf]; exact ha) hne)
    rw [this, Nat.add_zero]; rfl
  rw [hsplit] at hres
  unfold mecFillF
  split
  · exact Nat.zero_le _
  rename_i t ht
  split
  · next h2r =>
    have hok := tabOf_ok ht
    have hT : (fs.getD a .G2).data.target = t.T := hok.T_eq.symm
    rw [hT] at hres
    -- each local hyper is a fitting pseudoreal table entry
    have hent : ∀ h ∈ L, ∃ e ∈ t.ents, e.pr = true ∧ budget k * e.ind ≤ r * t.T ∧
        F h = e.ind ∧ G h = e.dim := by
      intro h hm
      obtain ⟨hmL, hloc⟩ := List.mem_filter.mp hm
      have hl : LocalAt (gaugeOf fs) h a := (mecP_iff D).mp hloc
      have v := (D.loc h hmL).1
      have hh := hff.1 h (D.mem_c_of_Lc hmL)
      have hc := contrib_local_half hfs hl hh
      rw [hfac] at hc
      have hle : F h ≤ lsum (L.map F) := tk_le_lsum hm
      have hlen : (wAt h a).length = (fs.getD a .G2).data.rank := by
        have := v.2.1 a (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
      have hne : wAt h a ≠ (fs.getD a .G2).data.zeroW := by
        have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
      have hfit : budget k * F h ≤ r * t.T := by
        rw [← hres]; exact Nat.mul_le_mul_left _ hle
      have h2 : 2 * (fs.getD a .G2).data.ind (wAt h a) ≤ (fs.getD a .G2).data.target := by
        rw [hT]
        have e1 : budget k * (2 * F h) ≤ budget k * t.T := by
          have := Nat.mul_le_mul_right t.T h2r
          rw [Nat.mul_assoc] at this
          have : budget k * (2 * F h) = 2 * (budget k * F h) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (budget k) 2, Nat.mul_assoc]
          omega
        have := Nat.le_of_mul_le_mul_left e1 hbud
        show 2 * (fs.getD a .G2).data.ind (wAt h a) ≤ t.T
        rw [← hc]; exact this
      obtain ⟨e, he, hew, hi', hd', _, hp, _⟩ := tab_entry ht hlen hne h2
      have hpr : (fs.getD a .G2).data.pseudoreal (wAt h a) = true := by
        obtain ⟨_, hodd⟩ := v.2.2.2 hh
        unfold numPseudo at hodd
        rw [ssum_single (j := a) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
          have := hl.2.2 b hb hba
          unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
        revert hodd; cases (fs.getD a .G2).data.pseudoreal (wAt h a) <;> simp
      refine ⟨e, he, by rw [← hp]; exact hpr, by rw [← hi', ← hc]; exact hfit,
        by show contribAt (gaugeOf fs) a h = e.ind; rw [hc, hi'],
        ?_⟩
      show mulH h * hdim (gaugeOf fs) h = e.dim
      rw [mec_G_local hfs hff D hmL hl, hfac, hd']
    generalize hm : mecMinL _ = m
    by_cases hX : r * t.T = 0
    · rw [← hm]
      rw [mec_minL_zero (fun x hx => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        rw [hX, Nat.mul_zero, Nat.zero_div])]
      exact Nat.zero_le _
    · have key : ∀ h ∈ L, m * budget k * F h ≤ (r * t.T) * G h := by
        intro h hmem
        obtain ⟨e, he, hpr, hfit, hF, hG⟩ := hent h hmem
        have hmin : m ≤ e.dim * (r * t.T) / (e.ind * budget k) := by
          rw [← hm]; apply mec_minL_le
          exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hpr, hfit]⟩, rfl⟩
        have h1 : m * (e.ind * budget k) ≤ e.dim * (r * t.T) :=
          Nat.le_trans (Nat.mul_le_mul_right _ hmin) (Nat.div_mul_le_self _ _)
        rw [hF, hG]
        have : m * budget k * e.ind = m * (e.ind * budget k) := by
          rw [Nat.mul_assoc, Nat.mul_comm (budget k)]
        rw [this, Nat.mul_comm (r * t.T)]; exact h1
      have hsum := mec_lsum_mul_le F G (m * budget k) (r * t.T) L key
      rw [Nat.mul_assoc, hres] at hsum
      rw [Nat.mul_comm m] at hsum
      exact Nat.le_of_mul_le_mul_left hsum (Nat.pos_of_ne_zero hX)
  · exact Nat.zero_le _

include hfs hff in
theorem mec_nodeD_le (hD : D.ResEq) {i : Nat} (hi : i < s.nodes.length) :
    mecNodeD s i ≤ lsum ((mecLoc D i).map fun h => mulH h * hdim (gaugeOf fs) h) := by
  unfold mecNodeD
  refine Nat.max_le.mpr ⟨mec_leaf_le hfs hff D hD hi, ?_⟩
  unfold mecFillD
  split
  · exact Nat.zero_le _
  · have hK := D.kind i hi (D.φ i) (self_mem_nodeFacs i)
    refine Nat.le_trans (mec_minL_le (List.mem_map.mpr ⟨_, mem_kindFacs hK, rfl⟩)) ?_
    exact mec_fill_le hfs hff D hD hi

end Node

theorem mec_nH2_ge {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes s fs c) (hhalf : ∀ e ∈ s.edges, e.half = true) :
    mecNH2 s ≤ nH2 fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let G : SHyper → Nat := fun h => mulH h * hdim (gaugeOf fs) h
  have hsplit : nH2 fs c = lsum ((D.R.flatMap Prod.snd).map G) + lsum (D.Lc.map G) := by
    unfold nH2
    rw [Quiver.lsum_perm (D.hc.map G), List.map_append, Quiver.lsum_append]
  rw [hsplit, mec_allHalf_R hfs hff D hhalf]
  unfold mecNH2
  refine Nat.add_le_add_left ?_ _
  refine Nat.le_trans ?_ (mec_disj_sum G (mecP D) s.nodes.length D.Lc ?_)
  · have := mec_lsum_mul_le (mecNodeD s) (fun i => lsum ((mecLoc D i).map G)) 1 1
      (List.range s.nodes.length) (fun i hi => by
        rw [Nat.one_mul, Nat.one_mul]; exact mec_nodeD_le hfs hff D hD (List.mem_range.mp hi))
    rw [Nat.one_mul, Nat.one_mul] at this
    exact this
  · intro h _ i hi j hj pi pj
    have li : LocalAt (gaugeOf fs) h (D.φ i) := (mecP_iff D).mp pi
    have lj : LocalAt (gaugeOf fs) h (D.φ j) := (mecP_iff D).mp pj
    refine D.φ_inj hi hj (Classical.byContradiction fun hne => ?_)
    exact li.2.1 (lj.2.2 _ li.1 hne)

/-- **No realisation with `n_h ≤ n_v`** when the skeleton count exceeds. -/
theorem mec_not_nmh {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes s fs c) (hhalf : ∀ e ∈ s.edges, e.half = true)
    (hgt : 2 * mecNV s < mecNH2 s) : ¬ NoMoreHypers fs c := by
  obtain ⟨D⟩ := realData_of hR
  unfold NoMoreHypers
  rw [mec_nV_eq D]
  have := mec_nH2_ge hfs hff hR hhalf
  omega

end N2.HU

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- Skeleton test: half edges only and the count exceeds `2 n_v`. -/
def mecGT (t : Skeleton) : Bool := allHalfB t && decide (2 * mecNV t < mecNH2 t)

theorem mec_not_nmh_of {t : Skeleton} (ht : mecGT t = true) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes t fs c) :
    ¬ NoMoreHypers fs c := by
  unfold mecGT allHalfB at ht
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  exact mec_not_nmh hfs hff hR ht.1 ht.2

/-- The members of a list with `n_h ≤ n_v` possible (the others fail `NoMoreHypers`). -/
def mecLE (L : List Skeleton) : List Skeleton := L.filter fun t => !mecGT t

theorem mec_mem_LE {L : List Skeleton} {t : Skeleton} (ht : t ∈ L) : mecGT t = true ∨ t ∈ mecLE L := by
  cases h : mecGT t
  · right; unfold mecLE; exact List.mem_filter.mpr ⟨ht, by simp [h]⟩
  · left; rfl

end N2.HU
