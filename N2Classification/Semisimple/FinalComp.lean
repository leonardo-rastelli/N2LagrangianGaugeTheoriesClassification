import N2Classification.Semisimple.FinalRare

/-!
# Q7: connected contents — exceptional nodes and the rare theories

The **charge graph** of a content joins `a` and `b` when some hyper is charged under both
(`linkA`). A content is *connected* (`ChargeConnected`) when its charge graph is; every
conformal content is a disjoint union of connected ones (its components).

* `exceptional_connected`: a connected conformal content with an `F₄, E₆, E₇, E₈` factor has
  a single factor (Phase 1: `F4_component`, …).
* `su3_su2_connected`, `g2_su4_connected`, `so9_usp6_connected`: a connected conformal content
  containing one of [BT]'s rare 2-gons is *exactly* the rare theory, up to the order of the
  hypers: `SU(3) × SU(2)` with `½(8, 2)`; `G₂ × SU(4)` with `(7, 4) ⊕ 4`;
  `SO(9) × USp(6)` with `½(16, 6) ⊕ 9`.
-/

namespace N2
namespace Semisimple

open Classical in
/-- The charge graph. -/
noncomputable def linkA (fs : List Factor) (c : List SHyper) (a b : Nat) : Nat :=
  if ∃ h ∈ c, ¬ TrivAt (gaugeOf fs) h a ∧ ¬ TrivAt (gaugeOf fs) h b then 1 else 0

/-- The charge graph is connected. -/
def ChargeConnected (fs : List Factor) (c : List SHyper) : Prop :=
  ∀ a < fs.length, ∀ b < fs.length, Quiver.Reach (linkA fs c) a b

/-- A set of nodes closed under the charge graph contains the component of each of its
points. -/
theorem reach_closed {fs : List Factor} {c : List SHyper} {S : Nat → Prop}
    (hS : ∀ h ∈ c, ∀ x y, ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y → S x → S y)
    {a b : Nat} (hr : Quiver.Reach (linkA fs c) a b) (ha : S a) : S b := by
  induction hr with
  | refl => exact ha
  | step _ hjk ih =>
    unfold linkA at hjk
    split at hjk
    · rename_i hex
      obtain ⟨h, hh, h1, h2⟩ := hex
      exact hS h hh _ _ h1 h2 ih
    · omega

theorem mem_erase_of_ne' {l : List SHyper} {x y : SHyper} (hx : x ∈ l) (hne : x ≠ y) :
    x ∈ l.erase y := (List.mem_erase_of_ne hne).mpr hx

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- **Exceptional factors** form a component by themselves. -/
theorem exceptional_connected (hconn : ChargeConnected fs c) {a : Nat} (ha : a < fs.length)
    (hE : fs.getD a .G2 ∈ [Factor.F4, .E6, .E7, .E8]) : fs.length = 1 := by
  have hl := len_gaugeOf fs
  have key : ∀ b < fs.length, b = a := by
    intro b hb
    refine reach_closed (S := fun x => x = a) (fun h hh x y hx hy hxa => ?_) (hconn a ha b hb) rfl
    subst hxa
    exact Classical.byContradiction fun hne =>
      hy (exceptional_isolated_all hfs hv hc ha hE hh hx y (by
        have := (hv h hh).2.1 y; exact Classical.byContradiction fun hy' =>
          hy (by
            have hlen : ¬ y < (gaugeOf fs).length := fun h' => hy' (hl ▸ h')
            unfold TrivAt wAt
            have : h.ws.length = (gaugeOf fs).length := (hv h hh).1
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            simp [fac, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (gaugeOf fs).length ≤ y),
              dfltG, SimpleData.zeroW, SimpleData.rank])) hne)
  have h0 := key 0 (by omega)
  by_cases h1 : 1 < fs.length
  · have := key 1 h1; omega
  · omega

/-- A hyper is charged at a node of index `< fs.length`. -/
theorem charged_lt_len {h : SHyper} (hh : h ∈ c) {x : Nat} (hx : ¬ TrivAt (gaugeOf fs) h x) :
    x < fs.length := by
  have hl := len_gaugeOf fs
  refine Classical.byContradiction fun hlt => hx ?_
  unfold TrivAt wAt
  have hlen : h.ws.length = (gaugeOf fs).length := (hv h hh).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  simp [fac, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (gaugeOf fs).length ≤ x),
    dfltG, SimpleData.zeroW, SimpleData.rank]

/-- Two-node components: if every hyper charged at `a` or `b` is charged only at `a`, `b`,
a connected content has the two nodes only, and every hyper is charged there. -/
theorem two_nodes (hconn : ChargeConnected fs c) {a b : Nat} (ha : a < fs.length)
    (hb : b < fs.length) (hab : b ≠ a)
    (hcl : ∀ h ∈ c, ∀ x y, ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y →
      (x = a ∨ x = b) → (y = a ∨ y = b)) :
    fs.length = 2 ∧ ∀ h ∈ c, ¬ TrivAt (gaugeOf fs) h a ∨ ¬ TrivAt (gaugeOf fs) h b := by
  have key : ∀ x < fs.length, x = a ∨ x = b := fun x hx =>
    reach_closed (S := fun x => x = a ∨ x = b) hcl (hconn a ha x hx) (.inl rfl)
  refine ⟨?_, fun h hh => ?_⟩
  · have k0 := key 0 (by omega)
    have k1 := key 1 (by omega)
    by_cases h2 : 2 < fs.length
    · have := key 2 h2; omega
    · omega
  · obtain ⟨x, hx, hnt⟩ := (hv h hh).2.2.1
    rcases key x (len_gaugeOf fs ▸ hx) with rfl | rfl
    · exact .inl hnt
    · exact .inr hnt

/-- **`SU(3) × SU(2)`**: a connected conformal content containing `(8, R)` of `SU(3) × X` is
`SU(3) × SU(2)` with one half-hyper `½(8, 2)`. -/
theorem su3_su2_connected (hconn : ChargeConnected fs c) {h₀ : SHyper} (hh : h₀ ∈ c) {a b : Nat}
    (ha : a < fs.length) (hb : b < fs.length) (hab : b ≠ a) (hA : fs.getD a .G2 = .A 2)
    (hw : wAt h₀ a = [1, 1]) (hntb : ¬ TrivAt (gaugeOf fs) h₀ b) :
    fs.length = 2 ∧ fs.getD b .G2 = .A 1 ∧ wAt h₀ b = [1] ∧ h₀.half = true ∧ c.Perm [h₀] := by
  obtain ⟨hhalf, hfb, hwb, g, sa, sb⟩ := su3_su2_rare hfs hv hc hh ha hb hab hA hw hntb
  have only : ∀ h ∈ c, (¬ TrivAt (gaugeOf fs) h a ∨ ¬ TrivAt (gaugeOf fs) h b) → h = h₀ :=
    fun h hm hnt => Classical.byContradiction fun hne => by
      have hm' := mem_erase_of_ne' hm hne
      rcases hnt with hn | hn
      · exact hn (sa h hm')
      · exact hn (sb h hm')
  have hcl : ∀ h ∈ c, ∀ x y, ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y →
      (x = a ∨ x = b) → (y = a ∨ y = b) := by
    intro h hm x y hx hy hxab
    have e : h = h₀ := only h hm (hxab.elim (fun e => .inl (e ▸ hx)) (fun e => .inr (e ▸ hx)))
    subst e
    exact Classical.byContradiction fun hn => hy (g.2.2.2.2.2 y
      (len_gaugeOf fs ▸ charged_lt_len hfs hv hc hm hy) (fun e => hn (.inl e)) (fun e => hn (.inr e)))
  obtain ⟨hlen, hall⟩ := two_nodes hfs hv hc hconn ha hb hab hcl
  refine ⟨hlen, hfb, hwb, hhalf, ?_⟩
  have hnil : c.erase h₀ = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun h hm => ?_
    have hm' := List.mem_of_mem_erase hm
    rcases hall h hm' with hn | hn
    · exact hn (sa h hm)
    · exact hn (sb h hm)
  have := List.perm_cons_erase hh
  rw [hnil] at this; exact this

/-- **`G₂ × SU(4)`**: a connected conformal content with a hyper of `G₂ × SU(4)` is `G₂ × SU(4)`
with `(7, 4) ⊕ 4` (fundamentals or antifundamentals). -/
theorem g2_su4_connected (hconn : ChargeConnected fs c) {h₀ : SHyper} (hh : h₀ ∈ c) {a b : Nat}
    (ha : a < fs.length) (hb : b < fs.length) (hab : b ≠ a) (hG : fs.getD a .G2 = .G2)
    (hA : fs.getD b .G2 = .A 3) (hnta : ¬ TrivAt (gaugeOf fs) h₀ a)
    (hntb : ¬ TrivAt (gaugeOf fs) h₀ b) :
    fs.length = 2 ∧ h₀.half = false ∧ wAt h₀ a = [1, 0] ∧
      (wAt h₀ b = [1, 0, 0] ∨ wAt h₀ b = [0, 0, 1]) ∧
      ∃ h₁, c.Perm [h₀, h₁] ∧ h₁.half = false ∧ TrivAt (gaugeOf fs) h₁ a ∧
        (wAt h₁ b = [1, 0, 0] ∨ wAt h₁ b = [0, 0, 1]) := by
  obtain ⟨hfull, hw, hwb, g, sa, h₁, hm₁, ⟨f1, f2, f3⟩, sb⟩ :=
    g2_su4_rare hfs hv hc hh ha hb hab hG hA hnta hntb
  have hm₁c := List.mem_of_mem_erase hm₁
  have h1ne : h₁ ≠ h₀ := fun e => by
    have := f3 a ha (Ne.symm hab); rw [e] at this; exact hnta this
  have hcl : ∀ h ∈ c, ∀ x y, ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y →
      (x = a ∨ x = b) → (y = a ∨ y = b) := by
    intro h hm x y hx hy hxab
    have hy' := charged_lt_len hfs hv hc hm hy
    by_cases e0 : h = h₀
    · subst e0
      exact Classical.byContradiction fun hn => hy (g.2.2.2.2.2 y (len_gaugeOf fs ▸ hy')
        (fun e => hn (.inl e)) (fun e => hn (.inr e)))
    by_cases e1 : h = h₁
    · subst e1
      exact .inr (Classical.byContradiction fun hn => hy (f3 y hy' hn))
    have hm' := mem_erase_of_ne' (mem_erase_of_ne' hm e0) e1
    rcases hxab with rfl | rfl
    · exact absurd (sa h (mem_erase_of_ne' hm e0)) hx
    · exact absurd (sb h hm') hx
  obtain ⟨hlen, hall⟩ := two_nodes hfs hv hc hconn ha hb hab hcl
  refine ⟨hlen, hfull, hw, hwb, h₁, ?_, f1, f3 a ha (Ne.symm hab), f2⟩
  have hnil : (c.erase h₀).erase h₁ = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun h hm => ?_
    have hm0 := List.mem_of_mem_erase hm
    rcases hall h (List.mem_of_mem_erase hm0) with hn | hn
    · exact hn (sa h hm0)
    · exact hn (sb h hm)
  have p1 := List.perm_cons_erase hh
  have p2 := List.perm_cons_erase hm₁
  rw [hnil] at p2
  exact p1.trans (List.Perm.cons _ p2)

/-- **`SO(9) × USp(6)`**: a connected conformal content containing `(16, R)` of `SO(9) × X` is
`SO(9) × USp(6)` with `½(16, 6) ⊕ 9`. -/
theorem so9_usp6_connected (hconn : ChargeConnected fs c) {h₀ : SHyper} (hh : h₀ ∈ c) {a b : Nat}
    (ha : a < fs.length) (hb : b < fs.length) (hab : b ≠ a) (hB : fs.getD a .G2 = .B 4)
    (hw : wAt h₀ a = [0, 0, 0, 1]) (hntb : ¬ TrivAt (gaugeOf fs) h₀ b) :
    fs.length = 2 ∧ fs.getD b .G2 = .C 3 ∧ h₀.half = true ∧ wAt h₀ b = [1, 0, 0] ∧
      ∃ h₁, c.Perm [h₀, h₁] ∧ h₁.half = false ∧ wAt h₁ a = [1, 0, 0, 0] ∧
        TrivAt (gaugeOf fs) h₁ b := by
  obtain ⟨hhalf, hfb, hwb, g, sb, h₁, hm₁, ⟨f1, f2, f3⟩, sa⟩ :=
    so9_usp6_rare hfs hv hc hh ha hb hab hB hw hntb
  have hcl : ∀ h ∈ c, ∀ x y, ¬ TrivAt (gaugeOf fs) h x → ¬ TrivAt (gaugeOf fs) h y →
      (x = a ∨ x = b) → (y = a ∨ y = b) := by
    intro h hm x y hx hy hxab
    have hy' := charged_lt_len hfs hv hc hm hy
    by_cases e0 : h = h₀
    · subst e0
      exact Classical.byContradiction fun hn => hy (g.2.2.2.2.2 y (len_gaugeOf fs ▸ hy')
        (fun e => hn (.inl e)) (fun e => hn (.inr e)))
    by_cases e1 : h = h₁
    · subst e1
      exact .inl (Classical.byContradiction fun hn => hy (f3 y hy' hn))
    have hm' := mem_erase_of_ne' (mem_erase_of_ne' hm e0) e1
    rcases hxab with rfl | rfl
    · exact absurd (sa h hm') hx
    · exact absurd (sb h (mem_erase_of_ne' hm e0)) hx
  obtain ⟨hlen, hall⟩ := two_nodes hfs hv hc hconn ha hb hab hcl
  refine ⟨hlen, hfb, hhalf, hwb, h₁, ?_, f1, f2, f3 b hb hab⟩
  have hnil : (c.erase h₀).erase h₁ = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun h hm => ?_
    have hm0 := List.mem_of_mem_erase hm
    rcases hall h (List.mem_of_mem_erase hm0) with hn | hn
    · exact hn (sa h hm)
    · exact hn (sb h hm0)
  have p1 := List.perm_cons_erase hh
  have p2 := List.perm_cons_erase hm₁
  rw [hnil] at p2
  exact p1.trans (List.Perm.cons _ p2)

end Model

end Semisimple
end N2
