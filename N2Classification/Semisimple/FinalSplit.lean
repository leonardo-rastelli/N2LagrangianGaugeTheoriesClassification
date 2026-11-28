import N2Classification.Semisimple.FinalComp
import N2Classification.Quiver.Mixed

/-!
# Q7: splitting a conformal content into charge-connected components

For a duplicate-free list `ks` of node indices that is **closed** (a hyper charged at some node
of `ks` is trivial outside `ks`), the restriction

* `gs' = ks.map (fac gs)`, `restrictH ks h = ⟨ks.map (wAt h), h.half⟩`,
* `c' = (c.filter (charged somewhere in ks)).map (restrictH ks)`

is again a valid, conformal content (`restrict_valid`, `restrict_conformal`): the dimensions
of the factors outside `ks` are `1`, and hypers not charged in `ks` contribute `0` there.
**`component_content`**: for admissible `fs` and the charge component `ks` of any node `a₀`
(`Reach (linkA fs c) a₀`), the factors `ks.map (fs.getD · .G2)` with the restricted hypers
form a conformal content of admissible factors, with valid hypers.
-/

namespace N2
namespace Semisimple

open Quiver (fsum)

theorem lprod_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : lprod l₁ = lprod l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lprod, ih]
  | swap x y l => simp only [lprod]; rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Reindexing a product.** If `g = 1` off `vs`, the product over `[0, n)` is the product
over `vs`. -/
theorem lprod_reindex (n : Nat) (vs : List Nat) (hnd : vs.Nodup) (hlt : ∀ v ∈ vs, v < n)
    (g : Nat → Nat) (h1 : ∀ j < n, j ∉ vs → g j = 1) : lprod (vs.map g) = fprod n g := by
  induction n generalizing vs with
  | zero =>
      cases vs with
      | nil => rfl
      | cons v vs => exact absurd (hlt v (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | succ n ih =>
      rw [fprod_succ]
      by_cases hn : n ∈ vs
      · have hp : vs.Perm (n :: vs.erase n) := List.perm_cons_erase hn
        have hnd' : (vs.erase n).Nodup := hnd.erase n
        have hlt' : ∀ v ∈ vs.erase n, v < n := by
          intro v hv
          rw [hnd.mem_erase_iff] at hv
          have := hlt v hv.2
          have := hv.1
          omega
        have h1' : ∀ j < n, j ∉ vs.erase n → g j = 1 := by
          intro j hj hjv
          exact h1 j (by omega) (fun hm => hjv ((hnd.mem_erase_iff).mpr ⟨by omega, hm⟩))
        rw [lprod_perm (hp.map g), List.map_cons, lprod, ih _ hnd' hlt' h1', Nat.mul_comm]
      · have hlt' : ∀ v ∈ vs, v < n := by
          intro v hv
          have := hlt v hv
          have : v ≠ n := fun h => hn (h ▸ hv)
          omega
        rw [ih vs hnd hlt' (fun j hj hjv => h1 j (by omega) hjv), h1 n (by omega) hn,
          Nat.mul_one]

/-- Reindexing a sum. -/
theorem lsum_reindex (n : Nat) (vs : List Nat) (hnd : vs.Nodup) (hlt : ∀ v ∈ vs, v < n)
    (g : Nat → Nat) (h0 : ∀ j < n, j ∉ vs → g j = 0) : lsum (vs.map g) = ssum n g := by
  have h := Quiver.lsum_add_fsum_compl n vs hnd hlt g
  have hz : fsum n (fun j => if j ∈ vs then 0 else g j) = 0 :=
    Quiver.SOUSp.fsum_zero_of_lt _ (fun j hj => by
      by_cases hm : j ∈ vs
      · rw [if_pos hm]
      · rw [if_neg hm, h0 j hj hm])
  rw [hz, Nat.add_zero] at h
  exact h

/-- The restriction of a hyper to the nodes `ks`. -/
def restrictH (ks : List Nat) (h : SHyper) : SHyper := ⟨ks.map (wAt h), h.half⟩

section Restrict
variable {gs : List SimpleData} {ks : List Nat}

theorem getD_map_lt {α : Type} (f : Nat → α) (d : α) {a : Nat} (ha : a < ks.length) :
    (ks.map f).getD a d = f (ks.getD a 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha]
  rfl

theorem fac_restrict {a : Nat} (ha : a < ks.length) :
    fac (ks.map (fac gs)) a = fac gs (ks.getD a 0) := getD_map_lt _ _ ha

theorem wAt_restrict (h : SHyper) {a : Nat} (ha : a < ks.length) :
    wAt (restrictH ks h) a = wAt h (ks.getD a 0) := getD_map_lt _ _ ha

/-- `ks` is closed for `h`. -/
def ClosedFor (gs : List SimpleData) (ks : List Nat) (h : SHyper) : Prop :=
  ∀ b < gs.length, b ∉ ks → TrivAt gs h b

theorem getD_inj (hnd : ks.Nodup) {a b : Nat} (ha : a < ks.length) (hb : b < ks.length)
    (he : ks.getD a 0 = ks.getD b 0) : a = b :=
  Quiver.Shifted.getD_inj_of_nodup ks hnd ha hb he

variable (hnd : ks.Nodup) (hlt : ∀ k ∈ ks, k < gs.length)
include hnd hlt

theorem dimExcept_restrict (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper}
    (hcl : ClosedFor gs ks h) {a : Nat} (ha : a < ks.length) :
    dimExcept (ks.map (fac gs)) (restrictH ks h) a = dimExcept gs h (ks.getD a 0) := by
  unfold dimExcept
  have hak : ks.getD a 0 ∈ ks := Quiver.getD_mem ks a ha
  rw [← lprod_reindex gs.length ks hnd hlt _ (fun j hj hjv => by
    rw [if_neg (fun e : j = ks.getD a 0 => hjv (by rw [e]; exact hak))]
    have := hcl j hj hjv; unfold TrivAt at this; rw [this]; exact dim_zeroW (hwf j hj))]
  rw [List.length_map]
  unfold fprod
  rw [show lprod (ks.map fun b => if b = ks.getD a 0 then 1 else (fac gs b).dim (wAt h b)) =
      lprod ((List.range ks.length).map fun b' =>
        if ks.getD b' 0 = ks.getD a 0 then 1 else (fac gs (ks.getD b' 0)).dim
          (wAt h (ks.getD b' 0))) from ?_]
  · congr 1; apply List.map_congr_left; intro b' hb'
    have hb : b' < ks.length := List.mem_range.mp hb'
    rw [fac_restrict hb, wAt_restrict h hb]
    by_cases e : b' = a
    · rw [if_pos e, if_pos (e ▸ rfl)]
    · rw [if_neg e, if_neg (fun e' => e (getD_inj hnd hb ha e'))]
  · congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < ks.length := by simpa using h1
    have : ks.getD i 0 = ks[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [this]

theorem contribAt_restrict (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper}
    (hcl : ClosedFor gs ks h) {a : Nat} (ha : a < ks.length) :
    contribAt (ks.map (fac gs)) a (restrictH ks h) = contribAt gs (ks.getD a 0) h := by
  unfold contribAt
  rw [dimExcept_restrict hnd hlt hwf hcl ha, fac_restrict ha, wAt_restrict h ha]
  rfl

theorem numPseudo_restrict {h : SHyper} (hcl : ClosedFor gs ks h) :
    numPseudo (ks.map (fac gs)) (restrictH ks h) = numPseudo gs h := by
  unfold numPseudo
  rw [← lsum_reindex gs.length ks hnd hlt _ (fun j hj hjv => by
    have := hcl j hj hjv; unfold TrivAt at this; rw [this, pseudoreal_zeroW]; rfl),
    Quiver.lsum_map_eq_fsum, List.length_map]
  show fsum _ _ = fsum _ _
  apply Quiver.fsum_congr; intro a ha
  rw [fac_restrict ha, wAt_restrict h ha]

theorem restrict_valid {h : SHyper} (hv : Valid gs h) (hcl : ClosedFor gs ks h)
    (hch : ∃ k ∈ ks, ¬ TrivAt gs h k) : Valid (ks.map (fac gs)) (restrictH ks h) := by
  have hl : (ks.map (fac gs)).length = ks.length := List.length_map _
  refine ⟨by simp [restrictH], fun a ha => ?_, ?_, fun hh => ⟨fun a ha => ?_, ?_⟩⟩
  · rw [hl] at ha
    rw [wAt_restrict h ha, fac_restrict ha]
    exact hv.2.1 _ (hlt _ (Quiver.getD_mem ks a ha))
  · obtain ⟨k, hk, hnt⟩ := hch
    obtain ⟨a, ha, rfl⟩ := Quiver.Large.exists_index hk
    refine ⟨a, hl ▸ ha, fun ht => hnt ?_⟩
    unfold TrivAt at ht ⊢
    rw [wAt_restrict h ha, fac_restrict ha] at ht
    exact ht
  · rw [hl] at ha
    rw [wAt_restrict h ha, fac_restrict ha]
    exact (hv.2.2.2 hh).1 _ (hlt _ (Quiver.getD_mem ks a ha))
  · rw [numPseudo_restrict hnd hlt hcl]; exact (hv.2.2.2 hh).2

open Classical in
/-- The restricted content. -/
noncomputable def restrictC (gs : List SimpleData) (ks : List Nat) (c : List SHyper) :
    List SHyper :=
  (c.filter fun h => decide (∃ k ∈ ks, ¬ TrivAt gs h k)).map (restrictH ks)

open Classical in
theorem restrict_conformal (hwf : ∀ b < gs.length, WF (fac gs b)) {c : List SHyper}
    (hc : Conformal gs c)
    (hcl : ∀ h ∈ c, (∃ k ∈ ks, ¬ TrivAt gs h k) → ClosedFor gs ks h) :
    Conformal (ks.map (fac gs)) (restrictC gs ks c) := by
  intro a ha
  rw [List.length_map] at ha
  have hak : ks.getD a 0 ∈ ks := Quiver.getD_mem ks a ha
  unfold restrictC targetAt
  rw [fac_restrict ha, List.map_map]
  have := hc _ (hlt _ hak)
  unfold targetAt at this
  rw [← this, lsum_filter_of_zero (fun h => decide (∃ k ∈ ks, ¬ TrivAt gs h k)) _ (fun h hp => by
    apply contribAt_trivial
    exact Classical.byContradiction fun hnt => by
      simp only [decide_eq_false_iff_not] at hp; exact hp ⟨_, hak, hnt⟩) c]
  congr 1
  apply List.map_congr_left
  intro h hh
  obtain ⟨hhc, hp⟩ := List.mem_filter.mp hh
  simp only [decide_eq_true_eq] at hp
  exact contribAt_restrict hnd hlt hwf (hcl h hhc hp) ha

end Restrict

/-! ## Charge components of a content of admissible factors -/

open Classical in
/-- The charge component of `a₀`. -/
noncomputable def compOf (fs : List Factor) (c : List SHyper) (a₀ : Nat) : List Nat :=
  (List.range fs.length).filter fun v => decide (Quiver.Reach (linkA fs c) a₀ v)

theorem gaugeOf_restrict (fs : List Factor) (ks : List Nat) (hlt : ∀ k ∈ ks, k < fs.length) :
    gaugeOf (ks.map fun k => fs.getD k .G2) = ks.map (fac (gaugeOf fs)) := by
  unfold gaugeOf
  rw [List.map_map]
  apply List.map_congr_left
  intro k hk
  exact (fac_gaugeOf fs (hlt k hk)).symm

/-- **Components are conformal contents.** For a conformal content of admissible factors and any
node `a₀`, the factors of the charge component `ks` of `a₀`, with the hypers charged there
restricted to `ks`, form a conformal content of admissible factors with valid hypers. Every
hyper of `c` is either charged only inside `ks` or trivial on `ks`. -/
theorem component_content {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) (a₀ : Nat) :
    let ks := compOf fs c a₀
    let fs' := ks.map fun k => fs.getD k .G2
    let c' := restrictC (gaugeOf fs) ks c
    (∀ v, v ∈ ks ↔ v < fs.length ∧ Quiver.Reach (linkA fs c) a₀ v) ∧ ks.Nodup ∧
    (∀ f ∈ fs', f.Adm) ∧ (∀ h ∈ c', Valid (gaugeOf fs') h) ∧ Conformal (gaugeOf fs') c' ∧
    (a₀ < fs.length → ChargeConnected fs' c') ∧
    (∀ h ∈ c, (∃ k ∈ ks, ¬ TrivAt (gaugeOf fs) h k) →
      ∀ b < fs.length, b ∉ ks → TrivAt (gaugeOf fs) h b) := by
  intro ks fs' c'
  have hl := len_gaugeOf fs
  have hmem : ∀ v, v ∈ ks ↔ v < fs.length ∧ Quiver.Reach (linkA fs c) a₀ v := by
    intro v; simp [ks, compOf]
  have hnd : ks.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hlt : ∀ k ∈ ks, k < fs.length := fun k hk => ((hmem k).mp hk).1
  have hlt' : ∀ k ∈ ks, k < (gaugeOf fs).length := fun k hk => hl ▸ hlt k hk
  have hcl : ∀ h ∈ c, (∃ k ∈ ks, ¬ TrivAt (gaugeOf fs) h k) →
      ∀ b < fs.length, b ∉ ks → TrivAt (gaugeOf fs) h b := by
    intro h hh ⟨k, hk, hnt⟩ b hb hbk
    refine Classical.byContradiction fun hntb => hbk ((hmem b).mpr ⟨hb, ?_⟩)
    refine Quiver.Reach.step ((hmem k).mp hk).2 ?_
    unfold linkA; rw [if_pos ⟨h, hh, hnt, hntb⟩]; omega
  have hcl' : ∀ h ∈ c, (∃ k ∈ ks, ¬ TrivAt (gaugeOf fs) h k) → ClosedFor (gaugeOf fs) ks h :=
    fun h hh hch b hb hbk => hcl h hh hch b (hl ▸ hb) hbk
  have hg : gaugeOf fs' = ks.map (fac (gaugeOf fs)) := gaugeOf_restrict fs ks hlt
  refine ⟨hmem, hnd, fun f hf => ?_, fun h hh => ?_, ?_, fun ha₀ => ?_, hcl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    exact hfs _ (getD_mem (hlt k hk))
  · rw [hg]
    unfold c' restrictC at hh
    obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    obtain ⟨hc₀, hp⟩ := List.mem_filter.mp hh₀
    simp only [decide_eq_true_eq] at hp
    exact restrict_valid hnd hlt' (hv h₀ hc₀) (hcl' h₀ hc₀ hp) hp
  · rw [hg]
    exact restrict_conformal hnd hlt' (hwf_of hfs) hc hcl'
  · -- connectivity of the restriction
    have hl' : fs'.length = ks.length := List.length_map _
    have hnt' : ∀ h, ∀ i < ks.length, ¬ TrivAt (gaugeOf fs) h (ks.getD i 0) →
        ¬ TrivAt (gaugeOf fs') (restrictH ks h) i := by
      intro h i hi hnt ht
      apply hnt
      unfold TrivAt at ht ⊢
      rw [hg, wAt_restrict h hi, fac_restrict hi] at ht
      exact ht
    obtain ⟨i0, hi0, hg0⟩ := Quiver.Large.exists_index ((hmem a₀).mpr ⟨ha₀, Quiver.Reach.refl _⟩)
    have hreach : ∀ v, Quiver.Reach (linkA fs c) a₀ v →
        ∃ i, i < ks.length ∧ ks.getD i 0 = v ∧ Quiver.Reach (linkA fs' c') i0 i := by
      intro v hr
      induction hr with
      | refl => exact ⟨i0, hi0, hg0, Quiver.Reach.refl _⟩
      | @step j v hrj hA ih =>
          obtain ⟨i, hi, hgi, hri⟩ := ih
          unfold linkA at hA
          split at hA
          · rename_i hex
            obtain ⟨h, hh, h1, h2⟩ := hex
            have hj : j ∈ ks := hgi ▸ Quiver.getD_mem ks i hi
            have hvk : v ∈ ks := by
              refine Classical.byContradiction fun hvk => h2 (hcl h hh ⟨j, hj, h1⟩ v ?_ hvk)
              exact Classical.byContradiction fun hvl => by
                exact h2 (by
                  unfold TrivAt wAt
                  have hlen := (hv h hh).1
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                  simp [fac, gaugeOf, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (show (fs.map Factor.data).length ≤ v by simp; omega),
                    dfltG, SimpleData.zeroW, SimpleData.rank])
            obtain ⟨i', hi', hgi'⟩ := Quiver.Large.exists_index hvk
            refine ⟨i', hi', hgi', Quiver.Reach.step hri ?_⟩
            have hmc : restrictH ks h ∈ c' := List.mem_map.mpr ⟨h, List.mem_filter.mpr
              ⟨hh, by simp only [decide_eq_true_eq]; exact ⟨j, hj, h1⟩⟩, rfl⟩
            unfold linkA
            rw [if_pos ⟨_, hmc, hnt' h i hi (hgi ▸ h1), hnt' h i' hi' (hgi' ▸ h2)⟩]
            omega
          · omega
    have hsymm : ∀ x y, linkA fs' c' x y = linkA fs' c' y x := by
      intro x y; unfold linkA
      by_cases e : ∃ h ∈ c', ¬ TrivAt (gaugeOf fs') h x ∧ ¬ TrivAt (gaugeOf fs') h y
      · obtain ⟨h, hh, h1, h2⟩ := e
        rw [if_pos ⟨h, hh, h1, h2⟩, if_pos ⟨h, hh, h2, h1⟩]
      · rw [if_neg e, if_neg (fun ⟨h, hh, h1, h2⟩ => e ⟨h, hh, h2, h1⟩)]
    have hfrom : ∀ i < ks.length, Quiver.Reach (linkA fs' c') i0 i := by
      intro i hi
      obtain ⟨i', hi', hgi', hr⟩ := hreach _ ((hmem _).mp (Quiver.getD_mem ks i hi)).2
      rw [getD_inj hnd hi' hi hgi'] at hr
      exact hr
    intro a ha b hb
    rw [hl'] at ha hb
    exact Quiver.Large.reach_trans (Quiver.Large.reach_symm hsymm (hfrom a ha)) (hfrom b hb)

end Semisimple
end N2
