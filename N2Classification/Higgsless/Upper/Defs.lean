import N2Classification.Higgsless.Upper.Irrep
import N2Classification.Higgsless.Defs

/-!
# `HasHiggsWitness`: a certified non-trivial Higgs branch, stated on the content `(fs, c)`

**Physics.** A half-hypermultiplet in a pseudoreal irrep `R` of `G = ∏ₐ Gₐ`, with invariant
symplectic form `Ω`, has a scalar `q ∈ R` and holomorphic moment map
`μ(X) = ½ Ω(q, ρ(X) q)`, `X ∈ 𝔤`. The Higgs branch is the hyperkähler quotient
`{μ = 0} // G_ℂ = Spec ℂ[μ⁻¹(0)]^G`. If an invariant polynomial `P`, homogeneous of positive
degree, is non-zero at an F-flat point `q*`, then `P(0) = 0 ≠ P(q*)`, both points lie on
`μ⁻¹(0)`, so `P` is a non-constant regular function on the quotient: **the Higgs branch is not a
point**. (No geometrization assumption: `P` is a non-nilpotent element of the Higgs chiral
ring.)

**Formalisation.**
* Coordinates. A hyper `h` of the content is a tensor product `⊗_b R_b` (one irrep per factor,
  `irrepOf`); a component of its scalar is indexed by a multi-index `κ : ℕ → ℕ` with
  `κ b < d_b` (`ValidIdx`). A configuration of the whole content over a ring `S` is
  `q : ℕ → (ℕ → ℕ) → S` (hyper number in `c`, multi-index).
* Action of the spanning element `T_{a,A}` on `h` (`gact`): `ρ_a(T_A)` on the slot `a`.
* Form `Ω_h(κ, λ) = ∏_b B_b(κ b, λ b)` (`hform`); moment map
  `μ_{a,A}(q) = ∑_h Ω_h(q_h, ρ_h(T_{a,A}) q_h)` (`mu`; the factor `½` is irrelevant).
* Only **modelled** hypers (`Modelled`: a valid half-hyper, every weight modelled by
  `irrepOf`, and `Ω_h` antisymmetric) can be non-zero; all other hypers are set to `0` (their
  moment maps are quadratic, so they do not contribute to the F-terms there) and the invariant
  must not depend on them. So the definition is sound for every content, whatever the coverage of
  `irrepOf`; for flavor-free contents every hyper is a half-hyper.
* The invariant `P` is given as a function on configurations over **every** commutative
  `ℤ[i]`-algebra `S` (`ι : ℤ[i] → S`), required to be
  - *natural* in `S` (`nat`): by Yoneda (`S = ℤ[i][x]`), `P` is a polynomial with coefficients
    in `ℤ[i]` in finitely many coordinates;
  - *local* (`loc`): it depends only on valid coordinates of modelled hypers;
  - *infinitesimally invariant* (`inv`): `P(q + ε ρ(T_{a,A}) q) = P(q)` whenever `ε² = 0`; with
    `S = ℂ[x][ε]/(ε²)` this is the polynomial identity `∑ ∂P/∂q · ρ(X) q = 0` for every `X` in
    the spanning sets, i.e. `𝔤`-invariance, hence invariance under the (connected) gauge group
    `G_ℂ`;
  - *homogeneous* of positive degree `k` (`hom`).
* `q*` is a configuration over `ℤ[i] ⊂ ℂ`, F-flat for every factor (`flat`), supported on valid
  coordinates of modelled hypers (`supp`), with `P(q*) ≠ 0` (`ne`).
-/

namespace N2.HU
open N2.HW Semisimple

/-! ## Rings -/

/-- A unital ring homomorphism. -/
structure RHom (S T : Type) [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] where
  f : S → T
  map_one : f 1 = 1
  map_add : ∀ x y, f (x + y) = f x + f y
  map_mul : ∀ x y, f (x * y) = f x * f y

/-- The identity. -/
def RHom.id (S : Type) [Lean.Grind.CommRing S] : RHom S S := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Multi-indices -/

/-- `κ` with slot `k` replaced by `i`. -/
def upd (κ : Nat → Nat) (k i : Nat) : Nat → Nat := fun b => if b = k then i else κ b

/-- The zero multi-index. -/
def zidx : Nat → Nat := fun _ => 0

/-- Sum over the multi-indices `κ` with `κ b < d b` for `b < k` and `κ b = 0` for `b ≥ k`. -/
def tsum {S : Type} [Lean.Grind.CommRing S] : Nat → (Nat → Nat) → ((Nat → Nat) → S) → S
  | 0, _, f => f zidx
  | k + 1, d, f => fsum (d k) (fun i => tsum k d (fun κ => f (upd κ k i)))

/-- Product `f 0 ⋯ f (k-1)` in a ring. -/
def gprod {S : Type} [Lean.Grind.CommRing S] : Nat → (Nat → S) → S
  | 0, _ => 1
  | k + 1, f => gprod k f * f k

/-- Configurations over `S`. -/
abbrev Cfg (S : Type) := Nat → (Nat → Nat) → S

/-! ## Hypers -/

section
variable (fs : List Factor)

/-- The model of the weight of `h` at the factor `b` (`none`: not modelled). -/
def hmod (h : SHyper) (b : Nat) : Option IrrepModel := irrepOf (fs.getD b .G2) (wAt h b)

/-- The model, or the trivial one. -/
def mdl (h : SHyper) (b : Nat) : IrrepModel := (hmod fs h b).getD trivM

/-- Slot dimensions. -/
def hd (h : SHyper) (b : Nat) : Nat := (mdl fs h b).d

/-- Number of slots with an antisymmetric form. -/
def nAsym (h : SHyper) : Nat :=
  ssum fs.length fun b => if (mdl fs h b).asym then 1 else 0

/-- **Modelled hyper**: a valid half-hyper whose weights are all modelled, with an
antisymmetric total form. -/
def Modelled (h : SHyper) : Prop :=
  Valid (gaugeOf fs) h ∧ h.half = true ∧ (∀ b < fs.length, (hmod fs h b).isSome) ∧
    nAsym fs h % 2 = 1

/-- Valid multi-index for `h`. -/
def ValidIdx (h : SHyper) (κ : Nat → Nat) : Prop :=
  (∀ b < fs.length, κ b < hd fs h b) ∧ ∀ b, fs.length ≤ b → κ b = 0

/-- `Ω_h(κ, λ) = ∏_b B_b(κ b, λ b)`. -/
def hform (h : SHyper) (κ μ : Nat → Nat) : GI :=
  gprod fs.length fun b => (mdl fs h b).form (κ b) (μ b)

/-- Action of `T_{a,A}` on a coordinate function of `h`. -/
def gact {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (h : SHyper) (a A : Nat)
    (x : (Nat → Nat) → S) : (Nat → Nat) → S := fun κ =>
  fsum (hd fs h a) (fun j => ι.f ((mdl fs h a).gen A (κ a) j) * x (upd κ a j))

/-- `Ω_h(x, y)`. -/
def hpair {S : Type} [Lean.Grind.CommRing S] (ι : RHom GI S) (h : SHyper)
    (x y : (Nat → Nat) → S) : S :=
  tsum fs.length (hd fs h) fun κ => tsum fs.length (hd fs h) fun μ =>
    x κ * ι.f (hform fs h κ μ) * y μ

open Classical in
/-- **Moment map** `μ_{a,A}(q) = ∑_{h modelled} Ω_h(q_h, ρ_h(T_{a,A}) q_h)`. -/
noncomputable def mu (c : List SHyper) (q : Cfg GI) (a A : Nat) : GI :=
  fsum c.length fun n =>
    if Modelled fs (c.getD n ⟨[], false⟩) then
      hpair fs (RHom.id GI) (c.getD n ⟨[], false⟩) (q n)
        (gact fs (RHom.id GI) (c.getD n ⟨[], false⟩) a A (q n))
    else 0

/-- **F-flatness** at every factor, for the whole spanning set. -/
def FFlatC (c : List SHyper) (q : Cfg GI) : Prop :=
  ∀ a < fs.length, ∀ A < ng (fs.getD a .G2), mu fs c q a A = 0

end

/-- The type of a candidate invariant: a function of configurations over every commutative
`ℤ[i]`-algebra. -/
abbrev InvFun : Type 1 :=
  (S : Type) → [Lean.Grind.CommRing S] → RHom GI S → Cfg S → S

/-- **A certified Higgs-branch witness for the content `(fs, c)`.** -/
structure HiggsCert (fs : List Factor) (c : List SHyper) where
  /-- The invariant. -/
  P : InvFun
  /-- Its degree. -/
  deg : Nat
  /-- The F-flat point. -/
  q : Cfg GI
  deg_pos : 0 < deg
  nat : ∀ (S T : Type) [Lean.Grind.CommRing S] [Lean.Grind.CommRing T] (ιS : RHom GI S)
    (ιT : RHom GI T) (φ : RHom S T), (∀ z, φ.f (ιS.f z) = ιT.f z) →
    ∀ x : Cfg S, P T ιT (fun n κ => φ.f (x n κ)) = φ.f (P S ιS x)
  loc : ∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x y : Cfg S),
    (∀ n < c.length, Modelled fs (c.getD n ⟨[], false⟩) →
      ∀ κ, ValidIdx fs (c.getD n ⟨[], false⟩) κ → x n κ = y n κ) →
    P S ι x = P S ι y
  inv : ∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (ε : S), ε * ε = 0 →
    ∀ a < fs.length, ∀ A < ng (fs.getD a .G2),
      P S ι (fun n κ => x n κ + ε * gact fs ι (c.getD n ⟨[], false⟩) a A (x n) κ) = P S ι x
  hom : ∀ (S : Type) [Lean.Grind.CommRing S] (ι : RHom GI S) (x : Cfg S) (t : S),
    P S ι (fun n κ => t * x n κ) = t ^ deg * P S ι x
  supp : ∀ n κ, q n κ ≠ 0 →
    n < c.length ∧ Modelled fs (c.getD n ⟨[], false⟩) ∧ ValidIdx fs (c.getD n ⟨[], false⟩) κ
  flat : FFlatC fs c q
  ne : P GI (RHom.id GI) q ≠ 0

/-- **The content `(fs, c)` has a certified non-trivial Higgs branch.** -/
def HasHiggsWitness (fs : List Factor) (c : List SHyper) : Prop := Nonempty (HiggsCert fs c)

end N2.HU
