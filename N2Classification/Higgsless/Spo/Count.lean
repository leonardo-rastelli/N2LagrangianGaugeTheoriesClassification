import N2Classification.Higgsless.Trees

/-!
# `n_h` and `n_v` of a realisation, from the skeleton (`spo_`)

For a realisation `Realizes s fs c` of an admissible content:
* `spo_nV_eq`: `n_v = ∑ᵢ dim Gₖ` over the skeleton nodes (`spo_nvSk`, an `so4` node is `SU(2)²`);
* `spo_nH2_ge`: `2 n_h ≥ ∑_e spo_edgeLB + ∑ᵢ spo_fillLB` (flavor-free contents): every edge hyper has
  dimension at least the product of the smallest dimensions of irreps playing the edge's roles
  (`spo_dLB`), and the local half-hypers at a fixed-rank node are distinct pseudoreal table entries
  whose indices fill the residual (`spo_fillLB`: the smallest dimension sum of such a fill).

`spo_gtB s`: the bound exceeds `2 n_v`; then no flavor-free realisation has `n_h ≤ n_v`
(`spo_not_hl`).
-/

namespace N2
namespace Higgsless

open Semisimple Catalogue

/-! ## Minimum of a list -/

/-- Minimum of a list (`0` for the empty list). -/
def spo_minL : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: t => min x (spo_minL (y :: t))

theorem spo_minL_le : ∀ {l : List Nat} {x : Nat}, x ∈ l → spo_minL l ≤ x
  | [], _, h => absurd h (by simp)
  | [y], x, h => by simp at h; subst h; exact Nat.le_refl _
  | y :: z :: t, x, h => by
    simp only [spo_minL]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (spo_minL_le h)

/-! ## Candidate weights of the roles -/

/-- The weights that can play a [BT] role (`roles f w ≠ []`). -/
def spo_cands : Factor → List (List Nat)
  | .A n => [ω n 0, ω n (n - 1), [1], [2], [0, 1, 0], [1, 1]]
  | .B n => [ω n 0, [0, 1], [0, 0, 1], [0, 0, 0, 1]]
  | .C n => [ω n 0, [0, 1]]
  | .D n => [ω n 0, [0, 0, 1, 0], [0, 0, 0, 1]]
  | .G2 => [[1, 0]]
  | _ => []

theorem spo_roles_cands {f : Factor} {w : List Nat} {ρ : Role} (h : ρ ∈ roles f w) :
    w ∈ spo_cands f := by
  cases f <;> simp only [roles, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at h <;>
    simp only [spo_cands, List.mem_cons, List.not_mem_nil, or_false]
  case A n =>
    rcases h with ((((⟨hc, -⟩ | ⟨⟨-, hc⟩, -⟩) | ⟨⟨-, hc⟩, -⟩) | ⟨⟨-, hc⟩, -⟩) | ⟨⟨-, hc⟩, -⟩)
    · rcases hc with hc | hc <;> subst hc <;> simp
    all_goals (subst hc; simp)
  case B n =>
    rcases h with (((⟨hc, -⟩ | ⟨⟨-, hc⟩, -⟩) | ⟨⟨-, hc⟩, -⟩) | ⟨⟨-, hc⟩, -⟩) <;> subst hc <;> simp
  case C n =>
    rcases h with (⟨hc, -⟩ | ⟨⟨-, hc⟩, -⟩) <;> subst hc <;> simp
  case D n =>
    rcases h with (⟨hc, -⟩ | ⟨⟨-, hc | hc⟩, -⟩) <;> subst hc <;> simp
  case G2 => obtain ⟨hc, -⟩ := h; subst hc; simp
  all_goals simp at h

/-- Smallest dimension of an irrep realising the skeleton irrep `r` at a node of kind `k`. -/
def spo_dLB (k : Kind) (r : Rep) : Nat :=
  match roleOf k r with
  | none => 0
  | some ρ => spo_minL ((kindFacs k).flatMap fun f =>
      ((spo_cands f).filter fun w => decide (ρ ∈ roles f w)).map fun w => f.data.dim w)

theorem spo_dLB_le {k : Kind} {r : Rep} {f : Factor} {w : List Nat} {ρ : Role}
    (hk : KindOK k f) (hr : roleOf k r = some ρ) (hρ : ρ ∈ roles f w) :
    spo_dLB k r ≤ f.data.dim w := by
  unfold spo_dLB; rw [hr]
  apply spo_minL_le
  refine List.mem_flatMap.mpr ⟨f, mem_kindFacs hk, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨spo_roles_cands hρ, by simpa using hρ⟩

/-- Lower bound for the dimension of the hyper of a skeleton edge. -/
def spo_edgeLB (s : Skeleton) (e : Edge) : Nat :=
  if kindAt s e.b = .so4 then spo_dLB (kindAt s e.a) .F * 4
  else spo_dLB (kindAt s e.a) e.ra * spo_dLB (kindAt s e.b) e.rb

/-! ## Products -/

theorem spo_fprod_three {n i j k : Nat} {f : Nat → Nat} (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ b < n, b ≠ i → b ≠ j → b ≠ k → f b = 1) : fprod n f = f i * f j * f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ]
    by_cases hin : i = n
    · subst hin
      rw [fprod_two (show j < i by omega) (show k < i by omega) hjk
        (fun b hb h1 h2 => h b (by omega) (by omega) h1 h2)]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    · by_cases hjn : j = n
      · subst hjn
        rw [fprod_two (show i < j by omega) (show k < j by omega) hik
          (fun b hb h1 h2 => h b (by omega) h1 (by omega) h2)]
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      · by_cases hkn : k = n
        · subst hkn
          rw [fprod_two (show i < k by omega) (show j < k by omega) hij
            (fun b hb h1 h2 => h b (by omega) h1 h2 (by omega))]
        · rw [ih (by omega) (by omega) (by omega) (fun b hb h1 h2 h3 => h b (by omega) h1 h2 h3),
            h n (by omega) (Ne.symm hin) (Ne.symm hjn) (Ne.symm hkn)]
          simp

section
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm)
include hfs

theorem spo_dim_triv {h : SHyper} {b : Nat} (hb : b < fs.length) (ht : TrivAt (gaugeOf fs) h b) :
    (fac (gaugeOf fs) b).dim (wAt h b) = 1 := by
  unfold TrivAt at ht; rw [ht]
  exact dim_zeroW (hwf_of hfs b (by rw [len_gaugeOf]; exact hb))

/-- **Edge hypers.** -/
theorem spo_edge_dim {s : Skeleton} {φ ψ : Nat → Nat} {e : Edge} {h : SHyper}
    (hK : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2))
    (he : e.a < s.nodes.length ∧ e.b < s.nodes.length) (hE : EdgeHyp fs φ ψ s e h) :
    spo_edgeLB s e ≤ hdim (gaugeOf fs) h := by
  obtain ⟨_, hE⟩ := hE
  have hKa := hK e.a he.1 (φ e.a) (self_mem_nodeFacs e.a)
  unfold spo_edgeLB hdim
  split at hE
  · rename_i h4
    rw [if_pos h4]
    obtain ⟨hka, _, _, _, _, h3, hrole, w1, w2⟩ := hE
    obtain ⟨n1, n2, n3, l1, l2, l3, _, _, _, hrest⟩ := h3
    rw [len_gaugeOf] at l1 l2 l3
    rw [spo_fprod_three (by rw [len_gaugeOf]; exact l1) (by rw [len_gaugeOf]; exact l2)
      (by rw [len_gaugeOf]; exact l3) n1 n2 n3 (fun b hb h1 h2 h3 =>
        spo_dim_triv hfs (by rw [len_gaugeOf] at hb; exact hb) (hrest b hb h1 h2 h3))]
    have hkb := hK e.b he.2 (φ e.b) (by unfold nodeFacs; rw [if_pos h4]; simp)
    have hkc := hK e.b he.2 (ψ e.b) (by unfold nodeFacs; rw [if_pos h4]; simp)
    rw [h4] at hkb hkc
    simp only [KindOK] at hkb hkc
    rw [fac_gaugeOf fs l1, fac_gaugeOf fs l2, fac_gaugeOf fs l3, hkb, hkc, w1, w2]
    rw [hka] at hKa ⊢
    have hd := spo_dLB_le (r := .F) hKa rfl hrole
    have : (Factor.A 1).data.dim [1] = 2 := by decide
    rw [this]
    have := Nat.mul_le_mul_right 4 hd
    omega
  · rename_i h4
    rw [if_neg h4]
    obtain ⟨hg, ⟨ρa, hra, hma⟩, ⟨ρb, hrb, hmb⟩⟩ := hE
    obtain ⟨n1, l1, l2, _, _, hrest⟩ := hg
    rw [len_gaugeOf] at l1 l2
    rw [fprod_two (by rw [len_gaugeOf]; exact l1) (by rw [len_gaugeOf]; exact l2) n1
      (fun b hb h1 h2 => spo_dim_triv hfs (by rw [len_gaugeOf] at hb; exact hb) (hrest b hb h1 h2))]
    have hKb := hK e.b he.2 (φ e.b) (self_mem_nodeFacs e.b)
    rw [fac_gaugeOf fs l1, fac_gaugeOf fs l2]
    exact Nat.mul_le_mul (spo_dLB_le hKa hra hma) (spo_dLB_le hKb hrb hmb)

end

/-! ## Local fills -/

/-- `(ind, dim)` of the pseudoreal table entries. -/
def spo_prE (t : Tab) : List (Nat × Nat) := (t.ents.filter (·.pr)).map fun e => (e.ind, e.dim)

/-- `(∑ ind, ∑ dim)` over all sub-lists. -/
def spo_subP : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | x :: xs => spo_subP xs ++ (spo_subP xs).map fun p => (x.1 + p.1, x.2 + p.2)

theorem spo_sub_sumP {α : Type} [DecidableEq α] (f g : α → Nat) :
    ∀ (m l : List α), l.Nodup → (∀ y ∈ l, y ∈ m) →
      (lsum (l.map f), lsum (l.map g)) ∈ spo_subP (m.map fun x => (f x, g x))
  | [], l, _, hl => by
    cases l with
    | nil => simp [spo_subP, lsum]
    | cons y _ => exact absurd (hl y (List.mem_cons_self ..)) (by simp)
  | x :: xs, l, hnd, hl => by
    simp only [List.map_cons, spo_subP, List.mem_append, List.mem_map]
    by_cases hx : x ∈ l
    · right
      have hp := List.perm_cons_erase hx
      refine ⟨_, spo_sub_sumP f g xs (l.erase x) (hnd.sublist (List.erase_sublist ..))
        (fun y hy => ?_), ?_⟩
      · have ⟨hyx, hyl⟩ := (List.Nodup.mem_erase_iff hnd).mp hy
        rcases List.mem_cons.mp (hl y hyl) with h | h
        · exact absurd h hyx
        · exact h
      · rw [lsum_perm (hp.map f), lsum_perm (hp.map g)]; rfl
    · left
      refine spo_sub_sumP f g xs l hnd fun y hy => ?_
      rcases List.mem_cons.mp (hl y hy) with h | h
      · subst h; exact absurd hy hx
      · exact h

/-- Smallest dimension sum of a flavor-free fill of the residual `r` at a factor `f` of kind `k`
(`0` when no table applies). -/
def spo_fillLBf (k : Kind) (f : Factor) (r : Nat) : Nat :=
  match tabOf f with
  | none => 0
  | some t => if 2 * r ≤ budget k then
      spo_minL ((spo_subP (spo_prE t)).filterMap fun p =>
        if budget k * p.1 = r * t.T then some p.2 else none)
    else 0

/-- Lower bound for `2 n_h` of the local hypers of a node. -/
def spo_fillLB (k : Kind) (r : Nat) : Nat :=
  match k with
  | .so4 => 0
  | .fac _ => spo_minL ((kindFacs k).map fun f => spo_fillLBf k f r)

section
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm)
include hfs

theorem spo_hdim_local {h : SHyper} {a : Nat} (hl : LocalAt (gaugeOf fs) h a) :
    hdim (gaugeOf fs) h = (fs.getD a .G2).data.dim (wAt h a) := by
  unfold hdim
  have ha : a < fs.length := by have := hl.1; rwa [len_gaugeOf] at this
  rw [fprod_single hl.1 (fun b hb hba => spo_dim_triv hfs (by rwa [len_gaugeOf] at hb)
    (hl.2.2 b hb hba)), fac_gaugeOf fs ha]

/-- **Local hypers at a fixed-rank factor**: `(∑ ind, ∑ dim)` is a sub-sum of the pseudoreal
table entries. -/
theorem spo_local_sumP {a : Nat} (ha : a < fs.length)
    {t : Tab} (ht : tabOf (fs.getD a .G2) = some t) {L : List SHyper}
    (hL : ∀ h ∈ L, Valid (gaugeOf fs) h ∧ LocalAt (gaugeOf fs) h a) (hh : ∀ h ∈ L, h.half = true)
    (hnd : L.Nodup)
    (h2 : 2 * lsum (L.map (contribAt (gaugeOf fs) a)) ≤ (fs.getD a .G2).data.target) :
    (lsum (L.map (contribAt (gaugeOf fs) a)), lsum (L.map (hdim (gaugeOf fs)))) ∈
      spo_subP (spo_prE t) := by
  have hfac : fac (gaugeOf fs) a = (fs.getD a .G2).data := fac_gaugeOf fs ha
  have hdimL : ∀ h ∈ L, hdim (gaugeOf fs) h = (fs.getD a .G2).data.dim (wAt h a) :=
    fun h hm => spo_hdim_local hfs (hL h hm).2
  generalize fs.getD a .G2 = f at ht h2 hfac hdimL
  have hok := tabOf_ok ht
  have hent : ∀ h ∈ L, contribAt (gaugeOf fs) a h = f.data.ind (wAt h a) ∧
      wAt h a ∈ (t.ents.filter (·.pr)).map (·.w) := by
    intro h hm
    obtain ⟨v, hl⟩ := hL h hm
    have hc := contrib_local_half hfs hl (hh h hm)
    rw [hfac] at hc
    refine ⟨hc, ?_⟩
    have hle : contribAt (gaugeOf fs) a h ≤ lsum (L.map (contribAt (gaugeOf fs) a)) := by
      obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hm
      rw [hsplit, List.map_append, lsum_append, List.map_cons]; simp [lsum]; omega
    have hlen : (wAt h a).length = f.data.rank := by
      have := v.2.1 a (by rw [len_gaugeOf]; exact ha); rwa [hfac] at this
    have hne : wAt h a ≠ f.data.zeroW := by
      have := hl.2.1; unfold TrivAt at this; rwa [hfac] at this
    obtain ⟨e, he, hew, _, _, _, hp, _⟩ := tab_entry ht hlen hne (by rw [← hc]; omega)
    have hpr : f.data.pseudoreal (wAt h a) = true := by
      obtain ⟨_, hodd⟩ := v.2.2.2 (hh h hm)
      unfold numPseudo at hodd
      rw [ssum_single (j := a) (by rw [len_gaugeOf]; exact ha) (fun b hb hba => by
        have := hl.2.2 b hb hba
        unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl), hfac] at hodd
      revert hodd; cases f.data.pseudoreal (wAt h a) <;> simp
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by rw [← hp]; exact hpr⟩, hew⟩
  have hW : (L.map fun h => wAt h a).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {x y} hx hy hne hxy => hne
      (local_eq (hL x hx).1 (hL y hy).1 (hL x hx).2 (hL y hy).2 (by rw [hh x hx, hh y hy]) hxy)) hnd
  have hsum : lsum (L.map (contribAt (gaugeOf fs) a)) =
      lsum ((L.map fun h => wAt h a).map f.data.ind) := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun h hm => (hent h hm).1
  have hsumD : lsum (L.map (hdim (gaugeOf fs))) =
      lsum ((L.map fun h => wAt h a).map f.data.dim) := by
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun h hm => hdimL h hm
  rw [hsum, hsumD]
  have := spo_sub_sumP f.data.ind f.data.dim ((t.ents.filter (·.pr)).map (·.w)) _ hW
    (fun y hy => by obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hy; exact (hent h hm).2)
  have hpi : ((t.ents.filter (·.pr)).map (·.w)).map (fun x => (f.data.ind x, f.data.dim x)) =
      spo_prE t := by
    unfold spo_prE; rw [List.map_map]
    exact List.map_congr_left fun e he => by
      obtain ⟨h1, h2, _⟩ := hok.ents_ok e (List.mem_filter.mp he).1
      simp only [Function.comp, h1, h2]
  rwa [hpi] at this

open Classical in
/-- **A node's local hypers** have dimension sum at least `spo_fillLB`. -/
theorem spo_node_fill {s : Skeleton} {φ ψ : Nat → Nat} {Lc : List SHyper}
    (hperm : (facList s φ ψ).Perm (List.range fs.length))
    (hK : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2))
    (hLc : ∀ h ∈ Lc, Valid (gaugeOf fs) h ∧ ∃ a, LocalAt (gaugeOf fs) h a)
    (hhalf : ∀ h ∈ Lc, h.half = true) (hnd0 : Lc.Nodup)
    (hres : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i,
        budget (kindAt s i) * lsum (Lc.map (contribAt (gaugeOf fs) a)) =
          (s.nodes.getD i dfltNode).residual * (fs.getD a .G2).data.target)
    {i : Nat} (hi : i < s.nodes.length) :
    spo_fillLB (kindAt s i) (s.nodes.getD i dfltNode).residual ≤
      lsum ((Lc.filter fun h => decide (LocalAt (gaugeOf fs) h (φ i))).map (hdim (gaugeOf fs))) := by
  have hmemφ : φ i ∈ nodeFacs s φ ψ i := self_mem_nodeFacs i
  have hKi := hK i hi (φ i) hmemφ
  have hres_i := hres i hi (φ i) hmemφ
  have hbud := budget_pos_of hKi
  have ha : φ i < fs.length := facs_lt hperm hi hmemφ
  generalize hk : kindAt s i = k at hKi hres_i hbud
  cases k with
  | so4 => exact Nat.zero_le _
  | fac g =>
  refine Nat.le_trans (spo_minL_le (List.mem_map.mpr ⟨_, mem_kindFacs hKi, rfl⟩)) ?_
  unfold spo_fillLBf
  split
  · exact Nat.zero_le _
  rename_i t ht
  generalize hr : (s.nodes.getD i dfltNode).residual = r at hres_i
  by_cases h2r : 2 * r ≤ budget (.fac g)
  case neg => rw [if_neg h2r]; exact Nat.zero_le _
  rw [if_pos h2r]
  let F := contribAt (gaugeOf fs) (φ i)
  let L := Lc.filter fun h => decide (LocalAt (gaugeOf fs) h (φ i))
  have hsplit : lsum (Lc.map F) = lsum (L.map F) := by
    have hp := List.filter_append_perm (fun h => decide (LocalAt (gaugeOf fs) h (φ i))) Lc
    rw [← lsum_perm (hp.map F), List.map_append, lsum_append]
    have : lsum ((Lc.filter fun h => !decide (LocalAt (gaugeOf fs) h (φ i))).map F) = 0 := by
      apply lsum_zero_of
      intro h hm
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hm
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
      obtain ⟨_, a', ha'⟩ := hLc h hm
      have hne : φ i ≠ a' := fun e => hn (e ▸ ha')
      exact contribAt_trivial _ _ _ (ha'.2.2 _ (by rw [len_gaugeOf]; exact ha) hne)
    rw [this, Nat.add_zero]
  rw [hsplit] at hres_i
  have hok := tabOf_ok ht
  have hT : (fs.getD (φ i) .G2).data.target = t.T := hok.T_eq.symm
  have h2X : 2 * lsum (L.map F) ≤ (fs.getD (φ i) .G2).data.target := by
    have e : budget (.fac g) * (2 * lsum (L.map F)) =
        (2 * r) * (fs.getD (φ i) .G2).data.target := by
      rw [← Nat.mul_assoc, Nat.mul_comm (budget _) 2, Nat.mul_assoc, hres_i, Nat.mul_assoc]
    have := Nat.mul_le_mul_right ((fs.getD (φ i) .G2).data.target) h2r
    rw [← e] at this
    exact Nat.le_of_mul_le_mul_left this hbud
  have hnd : L.Nodup := hnd0.sublist List.filter_sublist
  have hX := spo_local_sumP hfs ha ht (L := L)
    (fun h hm => ⟨(hLc h (List.mem_filter.mp hm).1).1, by
      simpa using (List.mem_filter.mp hm).2⟩)
    (fun h hm => hhalf h (List.mem_filter.mp hm).1) hnd h2X
  apply spo_minL_le
  refine List.mem_filterMap.mpr ⟨_, hX, ?_⟩
  simp only
  rw [if_pos (by rw [hres_i, hT])]

end

open Classical in
/-- Local hypers at distinct factors are disjoint. -/
theorem spo_lsum_filters (gs : List SimpleData) (g : SHyper → Nat) :
    ∀ (as : List Nat) (Lc : List SHyper), as.Nodup →
      lsum (as.map fun a => lsum ((Lc.filter fun h => decide (LocalAt gs h a)).map g)) ≤
        lsum (Lc.map g)
  | [], _, _ => Nat.zero_le _
  | a :: as, Lc, hnd => by
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    let Q := Lc.filter fun h => !decide (LocalAt gs h a)
    have hp := List.filter_append_perm (fun h => decide (LocalAt gs h a)) Lc
    have hsplit : lsum (Lc.map g) = lsum ((Lc.filter fun h => decide (LocalAt gs h a)).map g) +
        lsum (Q.map g) := by
      rw [← lsum_perm (hp.map g), List.map_append, lsum_append]
    have hQ : ∀ b ∈ as, Lc.filter (fun h => decide (LocalAt gs h b)) =
        Q.filter (fun h => decide (LocalAt gs h b)) := by
      intro b hb
      have hba : b ≠ a := fun e => ha (e ▸ hb)
      rw [List.filter_filter]
      apply List.filter_congr
      intro h _
      by_cases hl : LocalAt gs h b
      · have : ¬ LocalAt gs h a := fun hla => hla.2.1 (hl.2.2 a hla.1 (Ne.symm hba))
        simp [hl, this]
      · simp [hl]
    have ih := spo_lsum_filters gs g as Q (List.nodup_cons.mp hnd).2
    rw [List.map_cons, lsum, hsplit]
    have : lsum (as.map fun b => lsum ((Lc.filter fun h => decide (LocalAt gs h b)).map g)) =
        lsum (as.map fun b => lsum ((Q.filter fun h => decide (LocalAt gs h b)).map g)) :=
      lsum_map_congr fun b hb => by rw [hQ b hb]
    omega

/-! ## Totals -/

theorem spo_lsum_flatMap {α β : Type} (g : β → Nat) (N : α → List β) :
    ∀ l : List α, lsum ((l.flatMap N).map g) = lsum (l.map fun x => lsum ((N x).map g))
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.map_append, lsum_append, spo_lsum_flatMap g N l]; rfl

theorem spo_map_range {α : Type} (F : α → Nat) (d : α) (l : List α) :
    l.map F = (List.range l.length).map fun a => F (l.getD a d) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
  rfl

/-- Dimension of the gauge group of a node. -/
def spo_kdimG : Kind → Nat
  | .so4 => 6
  | .fac g => g.data.dimG

/-- `n_v` of a skeleton. -/
def spo_nvSk (s : Skeleton) : Nat :=
  lsum ((List.range s.nodes.length).map fun i => spo_kdimG (kindAt s i))

/-- `2 n_h` lower bound of a skeleton. -/
def spo_nhLB (s : Skeleton) : Nat :=
  lsum (s.edges.map (spo_edgeLB s)) +
    lsum ((List.range s.nodes.length).map fun i =>
      spo_fillLB (kindAt s i) (s.nodes.getD i dfltNode).residual)

theorem spo_nV_eq {s : Skeleton} {fs : List Factor} {c : List SHyper} (hR : Realizes s fs c) :
    nV fs = spo_nvSk s := by
  obtain ⟨φ, ψ, hperm, hK, _⟩ := hR
  let G : Nat → Nat := fun a => (fs.getD a .G2).data.dimG
  unfold nV spo_nvSk
  rw [spo_map_range _ .G2 fs]
  show lsum ((List.range fs.length).map G) = _
  rw [← lsum_perm (hperm.map G), facList, spo_lsum_flatMap]
  apply lsum_map_congr
  intro i hi
  have hi := List.mem_range.mp hi
  unfold nodeFacs
  split
  · rename_i h4
    have h1 := hK i hi (φ i) (by unfold nodeFacs; rw [if_pos h4]; simp)
    have h2 := hK i hi (ψ i) (by unfold nodeFacs; rw [if_pos h4]; simp)
    rw [h4] at h1 h2 ⊢
    simp only [KindOK] at h1 h2
    show G (φ i) + (G (ψ i) + 0) = 6
    simp only [G]; rw [h1, h2]; decide
  · rename_i h4
    have h1 := hK i hi (φ i) (self_mem_nodeFacs i)
    cases hk : kindAt s i with
    | so4 => exact absurd hk h4
    | fac g =>
      rw [hk] at h1
      show G (φ i) + 0 = _
      obtain ⟨_, h | ⟨rfl, h⟩⟩ := h1
      · simp only [G]; rw [h]; rfl
      · simp only [G]; rw [h]; decide

theorem spo_nH2_ge {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes s fs c) (hff : FlavorFree fs c) : spo_nhLB s ≤ nH2 fs c := by
  classical
  obtain ⟨φ, ψ, hperm, hK, hends, R, Lc, hRe, hreal, hc, hLc, hres⟩ := hR
  let gH : SHyper → Nat := fun h => mulH h * hdim (gaugeOf fs) h
  have hgH : ∀ h, hdim (gaugeOf fs) h ≤ gH h := fun h => by
    show _ ≤ mulH h * _; unfold mulH; split <;> omega
  unfold nH2 spo_nhLB
  show _ ≤ lsum (c.map gH)
  rw [lsum_perm (hc.map gH), List.map_append, lsum_append]
  refine Nat.add_le_add ?_ ?_
  · rw [spo_lsum_flatMap, ← hRe, List.map_map]
    apply lsum_map_le
    intro p hp
    have hpe : p.1 ∈ s.edges := by rw [← hRe]; exact List.mem_map_of_mem hp
    rcases hreal p hp with ⟨h, h1, _, h3⟩ | ⟨h, _, h1, _, _, _, h3, _⟩
    · rw [h1]
      simp only [Function.comp, List.map_cons, List.map_nil, lsum]
      exact Nat.le_trans (spo_edge_dim hfs hK (hends _ hpe) h3) (by have := hgH h; omega)
    · rw [h1]
      simp only [Function.comp, List.map_cons, List.map_nil, lsum]
      exact Nat.le_trans (spo_edge_dim hfs hK (hends _ hpe) h3) (by have := hgH h; omega)
  · have hnd : Lc.Nodup :=
      ((hc.nodup_iff).mp hff.2).sublist (List.sublist_append_right _ _)
    have hhalf : ∀ h ∈ Lc, h.half = true := fun h hm =>
      hff.1 h (hc.mem_iff.mpr (List.mem_append_right _ hm))
    have hasnd : ((List.range s.nodes.length).map φ).Nodup := by
      unfold List.Nodup; rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {i j} hi hj hne hij => hne
        (nodeFacs_disj hperm (List.mem_range.mp hi) (List.mem_range.mp hj)
          (self_mem_nodeFacs i) (hij ▸ self_mem_nodeFacs j))) List.nodup_range
    have h1 := spo_lsum_filters (gaugeOf fs) (hdim (gaugeOf fs)) _ Lc hasnd
    rw [List.map_map] at h1
    refine Nat.le_trans ?_ (Nat.le_trans h1 (lsum_map_le Lc fun h _ => hgH h))
    apply lsum_map_le
    intro i hi
    exact spo_node_fill hfs hperm hK hLc hhalf hnd hres (List.mem_range.mp hi)

/-- **Count test**: the skeleton bound exceeds `2 n_v`. -/
def spo_gtB (s : Skeleton) : Bool := decide (2 * spo_nvSk s < spo_nhLB s)

/-- **A flavor-free realisation of a skeleton passing `spo_gtB` has `n_h > n_v`.** -/
theorem spo_not_hl {s : Skeleton} {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hR : Realizes s fs c) (hff : FlavorFree fs c) (hgt : spo_gtB s = true) :
    ¬ NoMoreHypers fs c := by
  intro hn
  unfold NoMoreHypers at hn
  have h1 := spo_nH2_ge hfs hR hff
  rw [spo_nV_eq hR] at hn
  simp only [spo_gtB, decide_eq_true_eq] at hgt
  omega

end Higgsless
end N2
