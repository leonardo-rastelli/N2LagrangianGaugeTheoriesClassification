import N2Classification.Semisimple.FinalComp
import N2Classification.Semisimple.FinalMixed
import N2Classification.Semisimple.FinalStrong
import N2Classification.Semisimple.FinalClean

/-!
# Q7 targets: the classification of conformal semisimple contents ([BT] §4)

Model: admissible factors `fs` (`Factor.Adm`), valid hypers `c` (`Valid`), conformal at every
node (`Conformal`) — `Semisimple/Defs.lean`, `BTList.lean`.

**Proved** (main library, `Semisimple/Final*.lean`; no `sorry`):
* `hyper_cases`: every hyper is node-local, a [BT] Table 3 2-gon or a Table 4 3-gon;
  `roleless_local`: a hyper whose weight at a charged factor has no [BT] role is node-local.
* `exceptional_isolated_all`, `exceptional_component`, `F4_component`, …, `E8_component`,
  `exceptional_connected`: `F₄, E₆, E₇, E₈` are isolated at all ranks of the partners; their
  components are single nodes with a Phase 1 content.
* `isolated_conformal`: an isolated node carries a Phase 1 conformal content.
* `g2_partner`: `G₂` meets only `USp(2m)` (`m ≤ 4`, half `(7, 2m)`) and `SU(4)` (full `(7, 4)`).
* `role_facts`: the [BT] roles at all ranks (`target = κ · ind`, `dim`, reality);
  `contrib_role`: a 2-gon contributes `mulH · Tₐ · dim(r_b) / κ(rₐ)` at its end `a`.
* `sousp_of_content`, `sousp_content_classification`: the SO–USp half-bifundamental subquiver of
  *any* conformal content satisfies `SOUSp.Q`, hence `classification_sousp`.
* `su3_su2_connected`, `g2_su4_connected`, `so9_usp6_connected` ([BT] §4.1): a connected content
  with a rare 2-gon is exactly `SU(3)×SU(2)` with `½(8,2)`, `G₂×SU(4)` with `(7,4) ⊕ 4`,
  `SO(9)×USp(6)` with `½(16,6) ⊕ 9`.

**Formerly the target, now proved** (`bt_dynkin_or_bounded`, BT's "only Dynkin-type graphs
allow unbounded labels"), with `C = 12`: in every conformal content, each connected component
of the 2-gon graph restricted to the factors of rank `> 12` is a finite or affine ADE diagram
(`Semisimple/FinalMixed.lean`: `dynkin_large`, via the unified shifted balance `large_balance`
and `Quiver/Mixed.lean: component_large`). It needs neither `su_classification` nor
`sousp_nondynkin_bounded`. `bt_classification` is therefore fully proved (axioms `propext`,
`Classical.choice`, `Quot.sound`).
Components: `Semisimple/FinalSplit.lean: component_content` — the charge component of any node,
with the hypers restricted to it, is a charge-connected conformal content of admissible factors.
Refinements in the special cases: `su_classification` (all-`SU`), `decorated_bounded` and
`sousp_nondynkin_bounded` (`Targets/Quiver.lean`).
-/

namespace N2
namespace Semisimple

/-! ## The 2-gon graph

`edgeW`, `bigA`, `DynkinOrBounded` are defined in `Semisimple/FinalMixed.lean` (verbatim the
definitions formerly stated here):

* `edgeW fs c a b = ∑_{h ∈ c, Gon2 h a b} (if h.half then 1 else if Pseudoreal h then 2 else 1)`;
* `bigA C fs c a b = if C < rank a ∧ C < rank b then edgeW fs c a b else 0`;
* `DynkinOrBounded C fs c`: for every `a₀` of rank `> C` there are a finite or affine ADE
  pattern `P` and `vs` listing (without repetition) exactly the `bigA C`-component of `a₀`, with
  `bigA C (vs i) (vs j) = P.adj i j`.
-/

/-- **[BT] §4.2–4.4: only Dynkin-type graphs allow unbounded ranks** (proved, `C = 12`). -/
theorem bt_dynkin_or_bounded : ∃ C, ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    DynkinOrBounded C fs c :=
  bt_dynkin_or_bounded'

/-- **Strong form of item 5** (proved, `C = 2¹³`; `Semisimple/FinalStrong.lean`). For every
factor `a₀` of rank `> C`, with `L` its component in the 2-gon graph on the factors of rank
`> 12` (`StrongShape`):
* `L` is finite or affine ADE, also as a subgraph of the full 2-gon graph `edgeW`;
* every 2-gon edge leaving `L` joins a node of `L` with defining representation of dimension
  `≤ 52` to a factor of rank `≤ 12` (small factors only attach where labels are small);
* if `L` is affine ADE or `E₆, E₇, E₈`, then `L` is the whole component of `a₀` in the full
  2-gon graph (on all factors);
* if `L` is affine, the reduced shifted balance is exact up to a `δ`-weighted total defect
  `≤ 12`.
(Not claimed, and false: labels `≈ kδ` on affine components; see BLUEPRINT §3 Q7. The full
component, also when `L` is of type `A_k`/`D_k`, is item 5'', `bt_full_component`.) -/
theorem bt_dynkin_or_bounded_strong : ∃ C, ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    StrongShape C fs c :=
  bt_dynkin_or_bounded_strong'

/-- **Item 5'': the full 2-gon component** (proved, `C = 100`; `Semisimple/FinalClean.lean`).
For every factor `a₀` of rank `> C`, its component in the full 2-gon graph `edgeW` on *all*
factors (small ranks, exotic roles `SU(2) = USp(2) = SO(3)`, `SU(4) = SO(6)`,
`USp(4) = SO(5)`, `SO(8)` triality, spinors, `G₂` included) is a finite or affine ADE diagram.
Proof: clean labels at every node (`clean_bal`) and the untyped label bound for non-Dynkin
clean quivers (`Quiver/CleanMain.lean: component_clean`). -/
theorem bt_full_component : ∃ C, ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    FullShape C fs c :=
  ⟨100, full_shape⟩

/-! ## The master statement -/

/-- **[BT]'s classification** (assembled). For a universal `C` and every conformal content of
admissible factors:
1. *(one factor)* if there is a single factor, the content is a Phase 1/2 content of it
   (`Exceptional.lean`, `Classical/`, `Targets/Families.lean`);
2. *(exceptional)* in a connected content with an `F₄, E₆, E₇, E₈` factor there is one factor;
3. *(matter)* every hyper is node-local, a [BT] Table 3 2-gon or a Table 4 3-gon;
4. *(rare)* a connected content with a rare 2-gon is exactly one of [BT]'s three rare theories;
5. *(shape)* every component of the 2-gon graph on the factors of rank `> C` is finite or
   affine ADE;
5'. *(strong shape)* `StrongShape C'`: for a factor of rank `> C'` its large component is
   finite or affine ADE inside the full 2-gon graph, small factors attach only at nodes of
   dimension `≤ 52`, affine and `E`-type large components are whole components of the full
   2-gon graph, and affine ones are balanced up to a bounded defect.
5''. *(full shape)* `FullShape C''`: for a factor of rank `> C''` its component in the full
   2-gon graph on all factors is finite or affine ADE.
All items are proved; item 5 is `bt_dynkin_or_bounded` (`C = 12`), item 5' is
`bt_dynkin_or_bounded_strong` (`C' = 2¹³`), item 5'' is `bt_full_component` (`C'' = 100`). -/
theorem bt_classification : ∃ C C' C'', ∀ (fs : List Factor) (c : List SHyper),
    (∀ f ∈ fs, f.Adm) → (∀ h ∈ c, Valid (gaugeOf fs) h) → Conformal (gaugeOf fs) c →
    -- 1. one factor
    (fs.length = 1 → (fs.getD 0 .G2).data.Conformal (localAt (gaugeOf fs) c 0) ∧
      ∀ x ∈ localAt (gaugeOf fs) c 0, (fs.getD 0 .G2).data.HyperValid x) ∧
    -- 2. exceptional factors
    (ChargeConnected fs c → ∀ a < fs.length,
      fs.getD a .G2 ∈ [Factor.F4, .E6, .E7, .E8] → fs.length = 1) ∧
    -- 3. matter
    (∀ h ∈ c, ∀ a < fs.length, ¬ TrivAt (gaugeOf fs) h a →
      (∀ b < fs.length, b ≠ a → TrivAt (gaugeOf fs) h b) ∨
      (∃ b < fs.length, b ≠ a ∧ ¬ TrivAt (gaugeOf fs) h b ∧
        (∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) ∧
        btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true) ∨
      (∃ b < fs.length, ∃ d < fs.length, b ≠ a ∧ d ≠ a ∧ b ≠ d ∧ ¬ TrivAt (gaugeOf fs) h b ∧
        ¬ TrivAt (gaugeOf fs) h d ∧
        (∀ e < fs.length, e ≠ a → e ≠ b → e ≠ d → TrivAt (gaugeOf fs) h e) ∧
        btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) (fs.getD d .G2)
          (wAt h d) h.half = true)) ∧
    -- 4. rare theories
    (ChargeConnected fs c → ∀ h₀ ∈ c, ∀ a < fs.length, ∀ b < fs.length, b ≠ a →
      ¬ TrivAt (gaugeOf fs) h₀ b →
      (fs.getD a .G2 = .A 2 → wAt h₀ a = [1, 1] →
        fs.length = 2 ∧ fs.getD b .G2 = .A 1 ∧ wAt h₀ b = [1] ∧ h₀.half = true ∧
          c.Perm [h₀]) ∧
      (fs.getD a .G2 = .G2 → fs.getD b .G2 = .A 3 → ¬ TrivAt (gaugeOf fs) h₀ a →
        fs.length = 2 ∧ h₀.half = false ∧ wAt h₀ a = [1, 0] ∧
          (wAt h₀ b = [1, 0, 0] ∨ wAt h₀ b = [0, 0, 1]) ∧
          ∃ h₁, c.Perm [h₀, h₁] ∧ h₁.half = false ∧ TrivAt (gaugeOf fs) h₁ a ∧
            (wAt h₁ b = [1, 0, 0] ∨ wAt h₁ b = [0, 0, 1])) ∧
      (fs.getD a .G2 = .B 4 → wAt h₀ a = [0, 0, 0, 1] →
        fs.length = 2 ∧ fs.getD b .G2 = .C 3 ∧ h₀.half = true ∧ wAt h₀ b = [1, 0, 0] ∧
          ∃ h₁, c.Perm [h₀, h₁] ∧ h₁.half = false ∧ wAt h₁ a = [1, 0, 0, 0] ∧
            TrivAt (gaugeOf fs) h₁ b)) ∧
    -- 5. shape
    DynkinOrBounded C fs c ∧
    -- 5'. strong shape
    StrongShape C' fs c ∧
    -- 5''. full shape
    FullShape C'' fs c := by
  obtain ⟨C, hC⟩ := bt_dynkin_or_bounded
  obtain ⟨C', hC'⟩ := bt_dynkin_or_bounded_strong
  obtain ⟨C'', hC''⟩ := bt_full_component
  refine ⟨C, C', C'', fun fs c hfs hv hc => ⟨fun h1 => ?_, fun hconn a ha hE =>
    exceptional_connected hfs hv hc hconn ha hE, fun h hh a ha hnt =>
    hyper_cases hfs hv hc hh ha hnt, fun hconn h₀ hh a ha b hb hab hntb =>
    ⟨fun hA hw => su3_su2_connected hfs hv hc hconn hh ha hb hab hA hw hntb,
     fun hG hA hnta => g2_su4_connected hfs hv hc hconn hh ha hb hab hG hA hnta hntb,
     fun hB hw => so9_usp6_connected hfs hv hc hconn hh ha hb hab hB hw hntb⟩,
    hC fs c hfs hv hc, hC' fs c hfs hv hc, hC'' fs c hfs hv hc⟩⟩
  have hl := len_gaugeOf fs
  have h0 : 0 < fs.length := by omega
  have := isolated_conformal (hwf_of hfs) hv hc (hl ▸ h0) (fun h _ _ b hb hb0 => by omega)
  rw [fac_gaugeOf fs h0] at this
  exact this

end Semisimple
end N2
