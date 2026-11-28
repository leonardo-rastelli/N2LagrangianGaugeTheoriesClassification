import N2Classification.Catalogue.Families
import N2Classification.Semisimple.CatTri

/-!
# The `SU(2)` world (Gaiotto's class): soundness and completeness of the local rule

For a content whose factors are all `SU(2)` and whose weights are of spin `≤ 1`, the
contribution of a hyper at a node is `ind(□) · su2Load = 6 · su2Load` (`su2_contrib`), so
conformality is the explicit rule *load `8` at every node*.

* `su2_sound`: every member of `InSU2World` is a valid conformal content;
* `su2_complete`: a conformal content of `SU(2)` factors is in `InSU2World` (spin `≥ 3/2` is
  excluded at every node: `ind [3] = 60 > 48 = T`);
* `tri_su2World` (census C3 + the local rule): a charge-connected conformal content containing
  a trifundamental `SU(2)³` is in `InSU2World` (via `su2_world`, `Semisimple/CatTri.lean`).
-/

namespace N2
namespace Catalogue

open Semisimple

theorem A1_vals : (Factor.A 1).data.ind [0] = 0 ∧ (Factor.A 1).data.ind [1] = 6 ∧
    (Factor.A 1).data.ind [2] = 24 ∧ (Factor.A 1).data.ind [3] = 60 ∧
    (Factor.A 1).data.dim [0] = 1 ∧ (Factor.A 1).data.dim [1] = 2 ∧
    (Factor.A 1).data.dim [2] = 3 ∧ (Factor.A 1).data.target = 48 ∧
    (Factor.A 1).data.rank = 1 ∧ (Factor.A 1).data.zeroW = [0] := by decide

theorem ind_S {w : List Nat} (hw : w ∈ [[0], [1], [2]]) :
    (Factor.A 1).data.ind w = 6 * ellS w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> simp [A1_vals, ellS]

theorem dim_S {w : List Nat} (hw : w ∈ [[0], [1], [2]]) :
    (Factor.A 1).data.dim w = dimS w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> simp [A1_vals, dimS]

theorem getD_A1 {fs : List Factor} (hA : ∀ f ∈ fs, f = .A 1) {b : Nat} (hb : b < fs.length) :
    fs.getD b .G2 = .A 1 := hA _ (getD_mem hb)

/-- **The `SU(2)` load.** -/
theorem su2_contrib {fs : List Factor} (hA : ∀ f ∈ fs, f = .A 1) {h : SHyper}
    (hw : ∀ b < fs.length, wAt h b ∈ [[0], [1], [2]]) {a : Nat} (ha : a < fs.length) :
    contribAt (gaugeOf fs) a h = 6 * su2Load fs.length h a := by
  have hl := len_gaugeOf fs
  unfold contribAt su2Load dimExcept
  rw [fac_gaugeOf fs ha, getD_A1 hA ha, ind_S (hw a ha), hl]
  have : (fprod fs.length fun b => if b = a then 1 else (fac (gaugeOf fs) b).dim (wAt h b)) =
      fprod fs.length fun b => if b = a then 1 else dimS (wAt h b) := by
    apply fprod_congr
    intro b hb
    split
    · rfl
    · rw [fac_gaugeOf fs hb, getD_A1 hA hb, dim_S (hw b hb)]
  rw [this]
  generalize mulH h = M
  generalize fprod fs.length (fun b => if b = a then 1 else dimS (wAt h b)) = P
  generalize ellS (wAt h a) = E
  ac_rfl

/-- **Soundness of the `SU(2)` world.** -/
theorem su2_sound {fs : List Factor} {c : List SHyper} (h : InSU2World fs c) : Sound fs c := by
  obtain ⟨hA, hv, hL⟩ := h
  refine ⟨fun x hx => (hv x hx).1, fun a ha => ?_⟩
  have hl := len_gaugeOf fs
  rw [hl] at ha
  rw [lsum_congr' (g := fun h => 6 * su2Load fs.length h a)
    (fun x hx => su2_contrib hA (hv x hx).2 ha), lsum_mul_left', hL a ha]
  unfold targetAt; rw [fac_gaugeOf fs ha, getD_A1 hA ha, A1_vals.2.2.2.2.2.2.2.1]

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

/-- **Completeness of the local rule**: a conformal content of `SU(2)` factors is in the
`SU(2)` world. -/
theorem su2_complete (hA : ∀ x < fs.length, fs.getD x .G2 = .A 1) : InSU2World fs c := by
  have hl := len_gaugeOf fs
  have hA' : ∀ f ∈ fs, f = .A 1 := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have := hA i hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  have hw : ∀ h ∈ c, ∀ a < fs.length, wAt h a ∈ [[0], [1], [2]] := by
    intro h hh a ha
    have hlen := (hv h hh).2.1 a (hl ▸ ha)
    rw [fac_gaugeOf fs ha, hA a ha, A1_vals.2.2.2.2.2.2.2.2.1] at hlen
    match hwa : wAt h a, hlen with
    | [k], _ =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hnt : ¬ TrivAt (gaugeOf fs) h a := by
          unfold TrivAt; rw [fac_gaugeOf fs ha, hA a ha, A1_vals.2.2.2.2.2.2.2.2.2, hwa]
          simpa using hk
        by_cases hk3 : 3 ≤ k
        · exfalso
          have h1 : (Factor.A 1).data.ind [3] ≤ (Factor.A 1).data.ind [k] :=
            SimpleData.ind_mono _ (.cons hk3 .nil)
          have h2 : 1 ≤ dimExcept (gaugeOf fs) h a := dimExcept_pos hfs hv hc hh a
          have h3 : contribAt (gaugeOf fs) a h ≤ lsum (c.map (contribAt (gaugeOf fs) a)) :=
            lsum_le_of_mem' (List.mem_map_of_mem hh)
          rw [hc a (hl ▸ ha)] at h3
          unfold targetAt at h3
          unfold contribAt at h3
          rw [fac_gaugeOf fs ha, hA a ha, hwa, A1_vals.2.2.2.2.2.2.2.1] at h3
          rw [A1_vals.2.2.2.1] at h1
          have hm : 1 ≤ mulH h := by unfold mulH; split <;> omega
          have : (Factor.A 1).data.ind [k] ≤ mulH h * (Factor.A 1).data.ind [k] *
              dimExcept (gaugeOf fs) h a := by
            calc (Factor.A 1).data.ind [k] = 1 * (Factor.A 1).data.ind [k] * 1 := by simp
              _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) h2
          omega
        · have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl <;> simp
  refine ⟨hA', fun h hh => ⟨hv h hh, hw h hh⟩, fun a ha => ?_⟩
  have := hc a (hl ▸ ha)
  unfold targetAt at this
  rw [fac_gaugeOf fs ha, hA a ha, A1_vals.2.2.2.2.2.2.2.1,
    lsum_congr' (g := fun h => 6 * su2Load fs.length h a)
      (fun x hx => su2_contrib hA' (hw x hx) ha), lsum_mul_left'] at this
  omega

/-- **Census C3 with the local rule**: a charge-connected conformal content with a
trifundamental `SU(2)³` is in the `SU(2)` world. -/
theorem tri_su2World (hconn : ChargeConnected fs c) {h₀ : SHyper} (hh₀ : h₀ ∈ c) {a b d : Nat}
    (g : Charged3 (gaugeOf fs) h₀ a b d) (hA : fs.getD a .G2 = .A 1)
    (hB : fs.getD b .G2 = .A 1) (hD : fs.getD d .G2 = .A 1) : InSU2World fs c := by
  have hl := len_gaugeOf fs
  obtain ⟨hab, had, hbd, ha, hb, hd, hna, hnb, hnd, -⟩ := g
  have nU : ∀ {x}, fs.getD x .G2 = .A 1 → ¬ isU4 (fs.getD x .G2) := fun h => by
    rw [h]; simp [isU4]
  exact su2_complete hfs hv hc (su2_world hfs hv hc hconn hh₀ (hl ▸ ha) (hl ▸ hb) (hl ▸ hd)
    hab had hbd hna hnb hnd ⟨nU hA, nU hB, nU hD⟩)

end Model

end Catalogue
end N2
