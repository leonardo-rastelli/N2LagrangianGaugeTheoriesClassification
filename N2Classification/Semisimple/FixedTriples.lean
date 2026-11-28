import N2Classification.Semisimple.FixedPairs

/-!
# Three charged fixed-rank factors: [BT] Table 4, proved

Kernel computations: `dblB_ok` (the ordered pairs of fixed-rank factors passing the doubled
inequality `dblNZ` — a third charged factor has `dim ≥ 2` — are the 64 pairs `dblF`) and
`tripB_ok` (for every triple whose three pairs are in `dblF`, every entry of `tripleList` is a
3-gon of [BT] Table 4). Hence (`multi_fixed_triple`) a hyper charged under
three fixed-rank factors is a trifundamental of `SU(2)³` or a half-hyper of `SU(2)² × USp(4)`.
-/

namespace N2
namespace Semisimple

def tripleOK (fa : Factor) (ta : Tab) (fb : Factor) (tb : Tab) (fd : Factor) (td : Tab) : Bool :=
  (tripleList ta tb td).all fun x => btTripleOK fa x.1.w fb x.2.1.w fd x.2.2.1.w x.2.2.2

/-- The ordered pairs of fixed-rank factors passing `dblNZ` (generated; checked by
`dblF_complete`). -/
def dblF : List (Factor × Factor) :=
  [((.A 1), (.A 1)), ((.A 1), (.B 2)), ((.A 1), (.C 2)), ((.A 2), (.A 2)), ((.A 3), (.A 3)), ((.A 3), (.B 2)), ((.A 3), (.C 2)), ((.A 4), (.A 4)), ((.A 5), (.A 5)), ((.A 6), (.A 6)), ((.A 7), (.A 7)), ((.A 8), (.A 8)), ((.A 9), (.A 9)), ((.A 10), (.A 10)), ((.A 11), (.A 11)), ((.A 12), (.A 12)), ((.B 2), (.A 1)), ((.B 2), (.A 3)), ((.B 2), (.B 2)), ((.B 2), (.C 2)), ((.B 2), (.C 3)), ((.C 2), (.A 1)), ((.C 2), (.A 3)), ((.C 2), (.B 2)), ((.C 2), (.C 2)), ((.C 2), (.C 3)), ((.C 3), (.B 2)), ((.C 3), (.C 2)), ((.C 3), (.C 3)), ((.C 3), (.C 4)), ((.C 3), (.D 4)), ((.C 4), (.C 3)), ((.C 4), (.C 4)), ((.C 4), (.C 5)), ((.C 4), (.D 5)), ((.C 5), (.C 4)), ((.C 5), (.C 5)), ((.C 5), (.C 6)), ((.C 5), (.D 6)), ((.C 6), (.C 5)), ((.C 6), (.C 6)), ((.C 6), (.C 7)), ((.C 6), (.D 7)), ((.C 7), (.C 6)), ((.C 7), (.C 7)), ((.C 7), (.C 8)), ((.C 7), (.D 8)), ((.C 8), (.C 7)), ((.C 8), (.C 8)), ((.C 8), (.C 9)), ((.C 8), (.D 9)), ((.C 9), (.C 8)), ((.C 9), (.C 9)), ((.C 9), (.C 10)), ((.C 9), (.D 10)), ((.C 10), (.C 9)), ((.C 10), (.C 10)), ((.D 4), (.C 3)), ((.D 5), (.C 4)), ((.D 6), (.C 5)), ((.D 7), (.C 6)), ((.D 8), (.C 7)), ((.D 9), (.C 8)), ((.D 10), (.C 9))]

def dblB : Bool :=
  fixedTabs.all fun p => fixedTabs.all fun q => !dblNZ p.2 q.2 || dblF.contains (p.1, q.1)

set_option maxRecDepth 100000 in
theorem dblB_ok : dblB = true := by decide +kernel

theorem dblF_complete : ∀ p ∈ fixedTabs, ∀ q ∈ fixedTabs, dblNZ p.2 q.2 = true →
    (p.1, q.1) ∈ dblF := by
  have h := dblB_ok
  unfold dblB at h
  intro p hp q hq hd
  have h1 := List.all_eq_true.mp h p hp
  have h2 := List.all_eq_true.mp h1 q hq
  simp only [hd, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h2
  exact h2

def tripF (fa fb fd : Factor) : Bool :=
  match tabOf fa, tabOf fb, tabOf fd with
  | some ta, some tb, some td => tripleOK fa ta fb tb fd td
  | _, _, _ => true

def tripB : Bool :=
  dblF.all fun x => dblF.all fun z => x.1 != z.1 || !dblF.contains (x.2, z.2) || tripF x.1 x.2 z.2

set_option maxRecDepth 100000 in
theorem tripB_ok : tripB = true := by decide +kernel

theorem tripF_of {fa fb fd : Factor} (h1 : (fa, fb) ∈ dblF) (h2 : (fa, fd) ∈ dblF)
    (h3 : (fb, fd) ∈ dblF) : tripF fa fb fd = true := by
  have h := tripB_ok
  unfold tripB at h
  have k1 := List.all_eq_true.mp h _ h1
  have k2 := List.all_eq_true.mp k1 _ h2
  have h3' : dblF.contains (fb, fd) = true := List.contains_iff_mem.mpr h3
  simp only [bne_self_eq_false, Bool.false_or, h3', Bool.not_true] at k2
  exact k2

/-- **[BT] Table 4 between fixed-rank factors.** In a conformal content, a hyper charged under
three distinct fixed-rank factors `a, b, d` is a 3-gon of [BT] Table 4. -/
theorem multi_fixed_triple (fs : List Factor) (c : List SHyper)
    (hwf : ∀ b < (gaugeOf fs).length, WF (fac (gaugeOf fs) b))
    (hc : Conformal (gaugeOf fs) c) {h : SHyper} (hh : h ∈ c) (hv : Valid (gaugeOf fs) h)
    {a b d : Nat} (ha : a < fs.length) (hb : b < fs.length) (hd : d < fs.length)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) {ta tb td : Tab}
    (hta : tabOf (fs.getD a .G2) = some ta) (htb : tabOf (fs.getD b .G2) = some tb)
    (htd : tabOf (fs.getD d .G2) = some td)
    (hnta : ¬ TrivAt (gaugeOf fs) h a) (hntb : ¬ TrivAt (gaugeOf fs) h b)
    (hntd : ¬ TrivAt (gaugeOf fs) h d) :
    btTripleOK (fs.getD a .G2) (wAt h a) (fs.getD b .G2) (wAt h b) (fs.getD d .G2) (wAt h d)
      h.half = true := by
  have hl : (gaugeOf fs).length = fs.length := by simp [gaugeOf]
  have hoka := tabOf_ok hta
  have hokb := tabOf_ok htb
  have hokd := tabOf_ok htd
  rw [← fac_gaugeOf fs ha] at hoka
  rw [← fac_gaugeOf fs hb] at hokb
  rw [← fac_gaugeOf fs hd] at hokd
  obtain ⟨ea, eb, ed, hwa, hwb, hwd, hmem⟩ := triple_entries hwf hc hh hv (hl ▸ ha) (hl ▸ hb)
    (hl ▸ hd) hab had hbd hoka hokb hokd hnta hntb hntd
  have hmem' := hmem
  simp only [tripleList, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem'
  obtain ⟨ea', hea, eb', heb, ed', hed, hf, ⟨_, hin⟩, rfl, rfl, rfl, rfl⟩ := hmem'
  simp only [tripleIneq, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨⟨p1, p2⟩, p3⟩, hsd'⟩ := hin
  have hsd : h.half = true → (ea'.sd = true ∧ eb'.sd = true) ∧ ed'.sd = true := by
    intro hh'; rw [hh'] at hsd'; simpa using hsd'
  have dab : dblNZ ta tb = true := dbl_of_triple hea heb (hokd.dim2 _ hed) p1 p2
    (fun e => by have := hsd e; exact ⟨this.1.1, this.1.2⟩)
  have dad : dblNZ ta td = true := dbl_of_triple hea hed (hokb.dim2 _ heb)
    (by rw [Nat.mul_comm ed'.dim eb'.dim]; exact p1) p3
    (fun e => by have := hsd e; exact ⟨this.1.1, this.2⟩)
  have dbd : dblNZ tb td = true := dbl_of_triple heb hed (hoka.dim2 _ hea)
    (by rw [Nat.mul_comm ed'.dim ea'.dim]; exact p2) (by rw [Nat.mul_comm eb'.dim ea'.dim]; exact p3)
    (fun e => by have := hsd e; exact ⟨this.1.2, this.2⟩)
  have m1 := dblF_complete _ (tabOf_mem hta) _ (tabOf_mem htb) dab
  have m2 := dblF_complete _ (tabOf_mem hta) _ (tabOf_mem htd) dad
  have m3 := dblF_complete _ (tabOf_mem htb) _ (tabOf_mem htd) dbd
  have := tripF_of m1 m2 m3
  simp only [tripF, hta, htb, htd, tripleOK, List.all_eq_true] at this
  have := this _ hmem
  rw [hwa, hwb, hwd] at this
  exact this

end Semisimple
end N2
