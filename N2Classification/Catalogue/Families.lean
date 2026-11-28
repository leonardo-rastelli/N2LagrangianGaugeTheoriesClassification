import N2Classification.Catalogue.Sound

/-!
# Soundness of the finite families: single factor, rare, sporadic, ADE

* `single_sound`: a Phase 1/2 content of one factor is a valid conformal content
  (`conformal_single`, `valid_single`);
* `rare_sound`: the three rare theories (kernel check `rare_ok`, all orders and conjugations);
* `sporadic_sound`: every realisation of a sporadic skeleton (`sporadic_budget`,
  `realizes_sound`);
* `ade_sound`: every member of `InADE` (its node equations are part of the definition).
-/

namespace N2
namespace Catalogue

open Semisimple

instance (gs : List SimpleData) (c : List SHyper) : Decidable (Conformal gs c) := by
  unfold Conformal; infer_instance
instance (gs : List SimpleData) (h : SHyper) : Decidable (Pseudoreal gs h) := by
  unfold Pseudoreal; infer_instance
instance (gs : List SimpleData) (h : SHyper) : Decidable (Valid gs h) := by
  unfold Valid; infer_instance

instance (f : Factor) : Decidable f.Adm := by
  cases f <;> unfold Factor.Adm <;> infer_instance

/-- A valid conformal content (the conclusion of every soundness statement). -/
def Sound (fs : List Factor) (c : List SHyper) : Prop :=
  (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c

theorem conformal_perm {gs : List SimpleData} {c c' : List SHyper} (hp : c.Perm c')
    (h : Conformal gs c') : Conformal gs c := by
  intro a ha; rw [lsum_perm' _ hp]; exact h a ha

theorem sound_perm {fs : List Factor} {c c' : List SHyper} (hp : c.Perm c') (h : Sound fs c') :
    Sound fs c :=
  ⟨fun x hx => h.1 x (hp.mem_iff.mp hx), conformal_perm hp h.2⟩

/-! ## One factor -/

theorem single_sound {fs : List Factor} {c : List SHyper} (h : InSingle fs c) : Sound fs c := by
  obtain ⟨f, cs, rfl, rfl, hc, hv⟩ := h
  refine ⟨fun x hx => ?_, (conformal_single f.data cs).mpr hc⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (valid_single f.data y).mpr (hv y hy)

/-! ## The rare theories -/

set_option maxRecDepth 100000 in
theorem rare_ok : rareList.all (fun p => (p.1.all fun f => decide f.Adm) &&
    decide (Conformal (gaugeOf p.1) p.2) && p.2.all fun h => decide (Valid (gaugeOf p.1) h)) =
    true := by
  decide +kernel

theorem rare_sound {fs : List Factor} {c : List SHyper} (h : Rare fs c) :
    (∀ f ∈ fs, f.Adm) ∧ Sound fs c := by
  obtain ⟨p, hp, rfl, hc⟩ := h
  have := List.all_eq_true.mp rare_ok p hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hA, hC⟩, hV⟩ := this
  exact ⟨hA, sound_perm hc ⟨hV, hC⟩⟩

/-! ## Sporadic and ADE -/

theorem sporadic_sound {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (h : InSporadic fs c) : Sound fs c := by
  obtain ⟨s, hs, hR⟩ := h
  exact realizes_sound hfs (List.all_eq_true.mp sporadic_budget s hs) hR

theorem ade_sound {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
    (h : InADE fs c) : Sound fs c := by
  obtain ⟨s, hs, -, hR⟩ := h
  exact realizes_sound hfs hs hR

end Catalogue
end N2
