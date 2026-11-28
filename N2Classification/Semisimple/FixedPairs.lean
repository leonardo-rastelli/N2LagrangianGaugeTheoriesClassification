import N2Classification.Semisimple.FixedTables
import N2Classification.Semisimple.SUFacts

/-!
# Multi-charged matter between fixed-rank factors: [BT] Table 3, proved

`pairs_ok` is a kernel computation: for every ordered pair of fixed-rank factors
(`fixedTabs`, 42 factors) and every entry of `pairList` (the irreps and the half/full flag
allowed by the basic inequality at both ends and by pseudoreality), `btPairOK` holds.

`multi_fixed_pair`: hence in a conformal semisimple content, every hyper charged under exactly
two factors, both of fixed rank, is one of the 2-gons of [BT] Table 3. The other factors
(on which the hyper is trivial) are arbitrary, subject only to `WF`.

Special cases (read off `pairList`, see `exceptional_pairs`): no hyper is charged under
`F₄, E₆, E₇, E₈` and another fixed-rank factor; a `G₂` factor only appears in `G₂ × USp(2m)`,
`m ≤ 4` (half `7 ⊗ 2m`) and `G₂ × SU(4)` (`7 ⊗ 4`).
-/

namespace N2
namespace Semisimple

/-- The Boolean check behind `pairs_ok`, for one ordered pair. -/
def pairOK (fa : Factor) (ta : Tab) (fb : Factor) (tb : Tab) : Bool :=
  (pairList ta tb).all fun p => btPairOK fa p.1.w fb p.2.1.w p.2.2

def pairsB : Bool := fixedTabs.all (fun p => fixedTabs.all fun q => pairOK p.1 p.2 q.1 q.2)

set_option maxRecDepth 100000 in
theorem pairs_ok : pairsB = true := by
  decide +kernel

def tabOf (f : Factor) : Option Tab := (fixedTabs.find? (·.1 == f)).map (·.2)

theorem tabOf_mem {f : Factor} {t : Tab} (h : tabOf f = some t) : (f, t) ∈ fixedTabs := by
  unfold tabOf at h
  cases hf : fixedTabs.find? (·.1 == f) with
  | none => rw [hf] at h; simp at h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    rw [← he, ← h]; exact hm

theorem tabOf_ok {f : Factor} {t : Tab} (h : tabOf f = some t) : TabOK f.data t :=
  fixedTabs_ok _ (tabOf_mem h)

theorem pairs_ok' : ∀ p ∈ fixedTabs, ∀ q ∈ fixedTabs, pairOK p.1 p.2 q.1 q.2 = true := by
  have h := pairs_ok
  unfold pairsB at h
  intro p hp q hq
  have h1 := List.all_eq_true.mp h p hp
  have h2 := List.all_eq_true.mp h1 q hq
  exact h2

theorem pairOK_of {fa fb : Factor} {ta tb : Tab} (ha : tabOf fa = some ta)
    (hb : tabOf fb = some tb) : pairOK fa ta fb tb = true := by
  have := pairs_ok' _ (tabOf_mem ha) _ (tabOf_mem hb)
  dsimp only at this
  exact this

/-- The gauge algebra of a list of named factors. -/
def gaugeOf (fs : List Factor) : List SimpleData := fs.map Factor.data

theorem fac_gaugeOf (fs : List Factor) {a : Nat} (ha : a < fs.length) :
    fac (gaugeOf fs) a = (fs.getD a .G2).data := by
  simp [fac, gaugeOf, List.getD_eq_getElem?_getD, ha]

/-- The hypothesis `WF` of the theorems below holds when every factor is of fixed rank or `SU`. -/
theorem wf_gaugeOf (fs : List Factor)
    (h : ∀ f ∈ fs, (∃ t, tabOf f = some t) ∨ ∃ n, f = .A n) :
    ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b) := by
  intro b hb
  have hl : (gaugeOf fs).length = fs.length := by simp [gaugeOf]
  rw [hl] at hb
  rw [fac_gaugeOf fs hb]
  have hm : fs.getD b .G2 ∈ fs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]; exact List.getElem_mem hb
  rcases h _ hm with ⟨t, ht⟩ | ⟨n, hn⟩
  · exact (tabOf_ok ht).wf
  · rw [hn]; exact wf_A n

/-- **[BT] Table 3 between fixed-rank factors.** In a conformal content, a hyper charged under
exactly two factors `a ≠ b`, both of fixed rank (`tabOf` defined), is a 2-gon of [BT] Table 3. -/
theorem multi_fixed_pair (fs : List Factor) (c : List SHyper)
    (hwf : ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b))
    (hc : Conformal (gaugeOf fs) c) {h : SHyper} (hh : h ∈ c) (hv : Valid (gaugeOf fs) h)
    {a b : Nat} (ha : a < fs.length) (hb : b < fs.length) (hab : a ≠ b)
    {ta tb : Tab} (hta : tabOf (fs.getD a .G2) = some ta) (htb : tabOf (fs.getD b .G2) = some tb)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hrest : ∀ d < fs.length, d ≠ a → d ≠ b → TrivAt (gaugeOf fs) h d) :
    btPairOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) h.half = true := by
  have hl : (gaugeOf fs).length = fs.length := by simp [gaugeOf]
  have hoka := tabOf_ok hta
  have hokb := tabOf_ok htb
  rw [← fac_gaugeOf fs ha] at hoka
  rw [← fac_gaugeOf fs hb] at hokb
  obtain ⟨ea, eb, hwa, hwb, hmem⟩ := pair_entries_exact hwf hc hh hv (hl ▸ ha) (hl ▸ hb) hab
    hoka hokb hnta hntb (fun d hd => hrest d (hl ▸ hd))
  have := pairOK_of hta htb
  simp only [pairOK, List.all_eq_true] at this
  have := this _ hmem
  rw [hwa, hwb] at this
  exact this

/-! ## Exceptional factors other than `G₂` are never multi-charged (against fixed rank) -/

/-- No pair of entries of `ta`, `tb` passes the basic inequality. -/
def noPairB (ta tb : Tab) : Bool :=
  ta.ents.all fun ea => tb.ents.all fun eb =>
    !pairIneq ta tb ea eb false && !pairIneq ta tb ea eb true

def bigExc : List (Factor × Tab) := [(.F4, tabF4), (.E6, tabE6), (.E7, tabE7), (.E8, tabE8)]

def excB : Bool := bigExc.all fun p => fixedTabs.all fun q => noPairB p.2 q.2

set_option maxRecDepth 100000 in
theorem excB_ok : excB = true := by decide +kernel

/-- **`F₄, E₆, E₇, E₈` are isolated.** In a conformal content, no hyper is charged both under
an `F₄`, `E₆`, `E₇` or `E₈` factor and under another fixed-rank factor (whatever its other
charges). -/
theorem exceptional_isolated (fs : List Factor) (c : List SHyper)
    (hwf : ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b))
    (hc : Conformal (gaugeOf fs) c) {h : SHyper} (hh : h ∈ c) (hv : Valid (gaugeOf fs) h)
    {a b : Nat} (ha : a < fs.length) (hb : b < fs.length) (hab : a ≠ b)
    (hexc : fs.getD a .G2 ∈ [.F4, .E6, .E7, .E8]) {tb : Tab}
    (htb : tabOf (fs.getD b .G2) = some tb)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) : TrivAt (gaugeOf fs) h b := by
  refine Classical.byContradiction fun hntb => ?_
  have hl : (gaugeOf fs).length = fs.length := by simp [gaugeOf]
  have hta : ∃ ta, (fs.getD a .G2, ta) ∈ bigExc := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
    rcases hexc with e | e | e | e <;> rw [e]
    · exact ⟨tabF4, List.mem_cons_self⟩
    · exact ⟨tabE6, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · exact ⟨tabE7, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact ⟨tabE8, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  obtain ⟨ta, hta⟩ := hta
  have htaok : TabOK (fs.getD a .G2).data ta := by
    apply fixedTabs_ok (fs.getD a .G2, ta)
    simp only [bigExc, List.mem_cons, List.not_mem_nil, or_false] at hta
    rcases hta with e | e | e | e <;> rw [e] <;> simp [fixedTabs]
  have hoka := htaok
  have hokb := tabOf_ok htb
  rw [← fac_gaugeOf fs ha] at hoka
  rw [← fac_gaugeOf fs hb] at hokb
  obtain ⟨ea, hea, eb, heb, _, _, hin⟩ :=
    pair_entries hwf hc hh hv (hl ▸ ha) (hl ▸ hb) hab hoka hokb hnta hntb
  have k := excB_ok
  unfold excB at k
  have k1 := List.all_eq_true.mp k _ hta
  have k2 := List.all_eq_true.mp k1 _ (tabOf_mem htb)
  dsimp only at k2
  simp only [noPairB, List.all_eq_true] at k2
  have := k2 ea hea eb heb
  cases hf : h.half <;> rw [hf] at hin <;> simp_all

end Semisimple
end N2
