import N2Classification.Semisimple.MultiGons
import N2Classification.Exceptional

/-!
# Q7: general components — hyper cases, role-less weights, exceptional nodes

For an arbitrary conformal content of admissible factors (`gaugeOf fs`):

* `hyper_cases`: every hyper is charged under one factor, or is a 2-gon of [BT] Table 3
  (`btPairOK`), or a 3-gon of Table 4 (`btTripleOK`).
* `roleless_local`: if the weight of a hyper at a charged factor plays no [BT] role
  (`roles f w = []`), the hyper is charged under that factor only. In particular
  (`exceptional_isolated_all`) `F₄, E₆, E₇, E₈` share no hyper with any factor, at all ranks of
  the partners; likewise `Λ²`, `S²`, adjoints, `Λ³`, … of large-rank factors are node-local.
* `isolated_conformal`: if every hyper charged at `a` is charged only at `a`, the hypers at `a`
  form a Phase 1 conformal content of the simple factor `a` (`localAt`).
* `exceptional_component` and `F4_component`, …, `E8_component`: an exceptional node is a
  component by itself, with one of the Phase 1 contents of `Exceptional.lean`.
* `g2_partner`: a hyper shared by `G₂` and another factor is the `7` of `G₂` times the
  fundamental of `USp(2m)`, `1 ≤ m ≤ 4`, or (full) the `4` of `SU(4)`; never a 3-gon.
-/

namespace N2
namespace Semisimple

/-! ## Role-less weights never enter 2-gons or 3-gons -/

theorem btPairOK_nil_left {fa fb : Factor} {wa wb : List Nat} {hf : Bool}
    (h : roles fa wa = []) : btPairOK fa wa fb wb hf = false := by
  simp [btPairOK, h]

theorem btTripleOK_nil_left {fa fb fd : Factor} {wa wb wd : List Nat} {hf : Bool}
    (h : roles fa wa = []) : btTripleOK fa wa fb wb fd wd hf = false := by
  simp [btTripleOK, h]

theorem roles_exc (f : Factor) (hf : f ∈ [Factor.F4, .E6, .E7, .E8]) (w : List Nat) :
    roles f w = [] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

/-! ## Charged sets -/

theorem exists_third {gs : List SimpleData} {h : SHyper} {a b : Nat}
    (H : ¬ ∀ d < gs.length, d ≠ a → d ≠ b → TrivAt gs h d) :
    ∃ d, d < gs.length ∧ d ≠ a ∧ d ≠ b ∧ ¬ TrivAt gs h d :=
  Classical.byContradiction fun hne => H fun d hd h1 h2 =>
    Classical.byContradiction fun hn => hne ⟨d, hd, h1, h2, hn⟩

theorem len_le_of_sub : ∀ {l1 l2 : List Nat}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) →
    l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hs => by
    have hx := hs x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have ih := len_le_of_sub (l2 := l2.erase x) hnd'.2 (fun y hy =>
      (List.mem_erase_of_ne (fun e => hnd'.1 (by rw [← e]; exact hy))).mpr (hs y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at ih
    have : 0 < l2.length := List.length_pos_of_mem hx
    simp; omega

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- **Hyper cases** for a general conformal content: node-local, a [BT] Table 3 2-gon, or a
Table 4 3-gon (and nothing else, `no_four_gons`). -/
theorem hyper_cases {h : SHyper} (hh : h ∈ c) {a : Nat} (ha : a < fs.length)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) :
    (∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) h b) ∨
    (∃ b < fs.length, b ≠ a ∧ ¬ TrivAt (gaugeOf fs) h b ∧
      (∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) ∧
      btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true) ∨
    (∃ b < fs.length, ∃ d < fs.length, b ≠ a ∧ d ≠ a ∧ b ≠ d ∧ ¬ TrivAt (gaugeOf fs) h b ∧
      ¬ TrivAt (gaugeOf fs) h d ∧
      (∀ e < fs.length, e ≠ a → e ≠ b → e ≠ d → TrivAt (gaugeOf fs) h e) ∧
      btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) (fs.getD d .G2) (wAt h d)
        h.half = true) := by
  have hl := len_gaugeOf fs
  by_cases H1 : ∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) h b
  · exact .inl H1
  obtain ⟨b, hb, hba, -, hntb⟩ : ∃ b, b < (gaugeOf fs).length ∧ b ≠ a ∧ b ≠ a ∧
      ¬ TrivAt (gaugeOf fs) h b :=
    exists_third (a := a) (b := a) (fun H => H1 fun b hb hba => H b (hl ▸ hb) hba hba)
  rw [hl] at hb
  by_cases H2 : ∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d
  · exact .inr (.inl ⟨b, hb, hba, hntb, H2,
      multi_charged_pair' fs hfs c hv hc hh ha hb (Ne.symm hba) hnta hntb H2⟩)
  obtain ⟨d, hd, hda, hdb, hntd⟩ := exists_third (gs := gaugeOf fs)
    (fun H => H2 fun d hd h1 h2 => H d (hl ▸ hd) h1 h2)
  rw [hl] at hd
  refine .inr (.inr ⟨b, hb, d, hd, hba, hda, fun e => hdb e.symm, hntb, hntd, ?_,
    multi_charged_triple' hfs hv hc hh ha hb hd (Ne.symm hba) (Ne.symm hda) (fun e => hdb e.symm)
      hnta hntb hntd⟩)
  intro e he h1 h2 h3
  have := no_four_gons' hfs hv hc hh
  refine Classical.byContradiction fun hnte => ?_
  have hsub : [a, b, d, e].Sublist (charged (gaugeOf fs) h) ∨ True := .inr trivial
  clear hsub
  -- four distinct charged factors
  have hmem : ∀ x, x < fs.length → ¬ TrivAt (gaugeOf fs) h x → x ∈ charged (gaugeOf fs) h := by
    intro x hx hn; simp [charged, hl, hx, hn]
  have hnd : (charged (gaugeOf fs) h).Nodup :=
    List.Nodup.sublist List.filter_sublist List.nodup_range
  have h4 : [a, b, d, e].Nodup := nodup4 (Ne.symm hba) (Ne.symm hda) (Ne.symm h1)
    (Ne.symm hdb) (Ne.symm h2) (Ne.symm h3)
  have hs : ∀ x ∈ [a, b, d, e], x ∈ charged (gaugeOf fs) h := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem _ ha hnta
    · exact hmem _ hb hntb
    · exact hmem _ hd hntd
    · exact hmem _ he hnte
  have := len_le_of_sub h4 hs
  simp at this; omega

/-- A hyper whose weight at a charged factor plays no [BT] role is node-local there. -/
theorem roleless_local {h : SHyper} (hh : h ∈ c) {a : Nat} (ha : a < fs.length)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hr : roles (fs.getD a .G2) (wAt h a) = []) :
    ∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) h b := by
  rcases hyper_cases hfs hv hc hh ha hnta with H | ⟨b, _, _, _, _, hp⟩ |
      ⟨b, _, d, _, _, _, _, _, _, _, ht⟩
  · exact H
  · rw [btPairOK_nil_left hr] at hp; exact absurd hp (by decide)
  · rw [btTripleOK_nil_left hr] at ht; exact absurd ht (by decide)

/-- **`F₄, E₆, E₇, E₈` are isolated at all ranks**: no hyper is shared by an exceptional factor
other than `G₂` and any other admissible factor. -/
theorem exceptional_isolated_all {a : Nat} (ha : a < fs.length)
    (hE : fs.getD a .G2 ∈ [Factor.F4, .E6, .E7, .E8]) {h : SHyper} (hh : h ∈ c)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) : ∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) h b :=
  roleless_local hfs hv hc hh ha hnta (roles_exc _ hE _)

end Model

/-! ## Isolated nodes carry a Phase 1 content -/

/-- The hypers charged at `a`, as hypers of the simple factor `a`. -/
def localAt (gs : List SimpleData) (c : List SHyper) (a : Nat) : List Hyper :=
  (c.filter fun h => !decide (TrivAt gs h a)).map fun h => ⟨wAt h a, h.half⟩

theorem lsum_filter_of_zero (p : SHyper → Bool) (f : SHyper → Nat)
    (hf : ∀ h, p h = false → f h = 0) :
    ∀ l : List SHyper, lsum (l.map f) = lsum ((l.filter p).map f)
  | [] => rfl
  | x :: l => by
    have ih := lsum_filter_of_zero p f hf l
    simp only [List.map_cons, lsum, List.filter_cons]
    cases hx : p x
    · simp only [hf x hx, Nat.zero_add, ih]; rfl
    · simp only [if_true, List.map_cons, lsum, ih]

variable {gs : List SimpleData} {c : List SHyper}

theorem dimExcept_local (hwf : ∀ b < gs.length, WF (fac gs b)) {h : SHyper} {a : Nat}
    (hiso : ∀ b < gs.length, b ≠ a → TrivAt gs h b) : dimExcept gs h a = 1 := by
  unfold dimExcept
  apply fprod_one
  intro b hb
  split
  · rfl
  · have := hiso b hb (by assumption); unfold TrivAt at this
    rw [this]; exact dim_zeroW (hwf b hb)

theorem numPseudo_local {h : SHyper} {a : Nat} (ha : a < gs.length)
    (hiso : ∀ b < gs.length, b ≠ a → TrivAt gs h b) :
    numPseudo gs h = if (fac gs a).pseudoreal (wAt h a) then 1 else 0 := by
  unfold numPseudo
  apply ssum_single ha
  intro b hb hba
  have := hiso b hb hba; unfold TrivAt at this
  rw [this, pseudoreal_zeroW]; rfl

/-- **Isolated nodes.** If every hyper charged at `a` is charged only at `a`, the hypers at `a`
form a valid conformal content of the simple factor `a` (Phase 1). -/
theorem isolated_conformal (hwf : ∀ b < gs.length, WF (fac gs b))
    (hvc : ∀ h ∈ c, Valid gs h) (hc : Conformal gs c) {a : Nat} (ha : a < gs.length)
    (hiso : ∀ h ∈ c, ¬ TrivAt gs h a → ∀ b < gs.length, b ≠ a → TrivAt gs h b) :
    (fac gs a).Conformal (localAt gs c a) ∧ ∀ x ∈ localAt gs c a, (fac gs a).HyperValid x := by
  constructor
  · unfold SimpleData.Conformal localAt
    have H := hc a ha
    rw [lsum_filter_of_zero (fun h => !decide (TrivAt gs h a)) (contribAt gs a)
      (fun h hp => contribAt_trivial gs a h (by simpa using hp)) c] at H
    rw [targetAt] at H
    rw [List.map_map, ← H]
    congr 1
    apply List.map_congr_left
    intro h hm
    have hm' := List.mem_filter.mp hm
    have hnt : ¬ TrivAt gs h a := by simpa using hm'.2
    simp only [Function.comp, SimpleData.contrib, contribAt, mulH,
      dimExcept_local hwf (hiso h hm'.1 hnt), Nat.mul_one]
    split <;> simp
  · intro x hx
    unfold localAt at hx
    obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hx
    have hm' := List.mem_filter.mp hm
    have hnt : ¬ TrivAt gs h a := by simpa using hm'.2
    have hvh := hvc h hm'.1
    refine ⟨hvh.2.1 a ha, hnt, fun hhalf => ?_⟩
    have hodd := (hvh.2.2.2 hhalf).2
    rw [numPseudo_local ha (hiso h hm'.1 hnt)] at hodd
    revert hodd
    cases (fac gs a).pseudoreal (wAt h a) <;> simp

theorem roles_G2 (w : List Nat) : roles .G2 w = if w = [1, 0] then [.g2F] else [] := rfl

section Model2
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- **Exceptional components** (Phase 1 at a single node): an `F₄, E₆, E₇, E₈` node `a` is a
connected component by itself, and the hypers at `a` are a conformal content of the simple
factor. -/
theorem exceptional_component {a : Nat} (ha : a < fs.length)
    (hE : fs.getD a .G2 ∈ [Factor.F4, .E6, .E7, .E8]) :
    (∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h a → ∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) h b) ∧
    (fs.getD a .G2).data.Conformal (localAt (gaugeOf fs) c a) ∧
    ∀ x ∈ localAt (gaugeOf fs) c a, (fs.getD a .G2).data.HyperValid x := by
  have hl := len_gaugeOf fs
  have hiso := fun h hh hnt => exceptional_isolated_all hfs hv hc ha hE (h := h) hh hnt
  have := isolated_conformal (hwf_of hfs) hv hc (hl ▸ ha)
    (fun h hh hnt b hb hba => hiso h hh hnt b (hl ▸ hb) hba)
  rw [fac_gaugeOf fs ha] at this
  exact ⟨hiso, this⟩

theorem F4_component {a : Nat} (ha : a < fs.length) (hF : fs.getD a .G2 = .F4) :
    (∀ x ∈ localAt (gaugeOf fs) c a, x.w ∈ [[0, 0, 0, 1], [1, 0, 0, 0]]) ∧
    [[0, 0, 0, 1], [1, 0, 0, 0]].map (F4.mult (localAt (gaugeOf fs) c a)) ∈ [[0, 1], [3, 0]] := by
  obtain ⟨-, h1, h2⟩ := exceptional_component hfs hv hc ha (by rw [hF]; simp)
  rw [hF] at h1 h2
  exact (classification_F4 _ h2).mp h1

theorem E6_component {a : Nat} (ha : a < fs.length) (hF : fs.getD a .G2 = .E6) :
    (∀ x ∈ localAt (gaugeOf fs) c a,
      x.w ∈ [[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]) ∧
    [[0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]].map (E6.mult (localAt (gaugeOf fs) c a)) ∈
      [[0, 1], [4, 0]] := by
  obtain ⟨-, h1, h2⟩ := exceptional_component hfs hv hc ha (by rw [hF]; simp)
  rw [hF] at h1 h2
  exact (classification_E6 _ h2).mp h1

theorem E7_component {a : Nat} (ha : a < fs.length) (hF : fs.getD a .G2 = .E7) :
    (∀ x ∈ localAt (gaugeOf fs) c a, x.w ∈ [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0]]) ∧
    [[0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0]].map (E7.mult (localAt (gaugeOf fs) c a)) ∈
      [[0, 1], [6, 0]] := by
  obtain ⟨-, h1, h2⟩ := exceptional_component hfs hv hc ha (by rw [hF]; simp)
  rw [hF] at h1 h2
  exact (classification_E7 _ h2).mp h1

theorem E8_component {a : Nat} (ha : a < fs.length) (hF : fs.getD a .G2 = .E8) :
    (∀ x ∈ localAt (gaugeOf fs) c a, x.w ∈ [[0, 0, 0, 0, 0, 0, 0, 1]]) ∧
    [[0, 0, 0, 0, 0, 0, 0, 1]].map (E8.mult (localAt (gaugeOf fs) c a)) ∈ [[1]] := by
  obtain ⟨-, h1, h2⟩ := exceptional_component hfs hv hc ha (by rw [hF]; simp)
  rw [hF] at h1 h2
  exact (classification_E8 _ h2).mp h1

/-! ## `G₂` -/

/-- **`G₂` partners.** A hyper shared by a `G₂` node `a` and another node is charged at exactly
two nodes, is the `7` at `a`, and is `½(7, 2m)` of `G₂ × USp(2m)` (`1 ≤ m ≤ 4`; for `m = 1, 2`
also through `SU(2)`, `SO(5)`) or `(7, 4)` of `G₂ × SU(4)` (full). -/
theorem g2_partner {h : SHyper} (hh : h ∈ c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a) (hG : fs.getD a .G2 = .G2)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b) :
    wAt h a = [1, 0] ∧ (∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) ∧
    ∃ rb ∈ roles (fs.getD b .G2) (wAt h b),
      (∃ m, rb = .uspF m ∧ 1 ≤ m ∧ m ≤ 4) ∨ (rb = .suF 4 ∧ h.half = false) := by
  have hw : wAt h a = [1, 0] := by
    refine Classical.byContradiction fun hne => ?_
    have hr : roles (fs.getD a .G2) (wAt h a) = [] := by rw [hG, roles_G2, if_neg hne]
    exact hntb (roleless_local hfs hv hc hh ha hnta hr b hb hab)
  rcases hyper_cases hfs hv hc hh ha hnta with H | ⟨b', hb', hba', hntb', H2, hp⟩ |
      ⟨b', _, d, _, _, _, _, _, _, _, ht⟩
  · exact absurd (H b hb hab) hntb
  · have hbb : b' = b := Classical.byContradiction fun hne => hntb (H2 b hb hab (Ne.symm hne))
    subst hbb
    refine ⟨hw, H2, ?_⟩
    rw [hG, hw] at hp
    simp only [btPairOK, roles_G2, if_true, List.any_cons, List.any_nil, Bool.or_false,
      List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨rb, hrb, hp⟩ := hp
    refine ⟨rb, hrb, ?_⟩
    cases rb <;> simp [btHalf, btFull] at hp ⊢
    · exact ⟨hp.2, hp.1⟩
    · exact hp
  · rw [hG, hw] at ht
    simp only [btTripleOK, roles_G2, if_true, List.any_cons, List.any_nil, Bool.or_false,
      isU1, isU2] at ht
    simp at ht

end Model2

end Semisimple
end N2
