import N2Classification.Semisimple.Bounds

/-!
# Fixed-rank tables and the finite form of the multi-charged bound

A `Tab` for a simple factor `g` lists, with their `ind`, `dim`, self-duality and pseudoreality,
all non-trivial irreps `R` with `2·ind R ≤ target` (`TabOK`). Completeness is inherited from the
Phase 1 certificate of `g` (`tabOK_of`): the certificate's `irreps` are all `R` with
`wt R ≤ target`, and `wt ≤ 2·ind`.

By `two_ind_le`, every factor `Rₐ` of a hyper charged under `≥ 2` factors is in the table, so the
basic inequality becomes a finite statement about table entries (`pair_entries`,
`pair_entries_exact`, `triple_entries`). The finite lists `pairList`, `tripleList` enumerate all
entries allowed by it.
-/

namespace N2
namespace Semisimple

structure Entry where
  w : List Nat
  ind : Nat
  dim : Nat
  sd : Bool
  pr : Bool
deriving Repr, DecidableEq

structure Tab where
  T : Nat
  ents : List Entry
deriving Repr

structure TabOK (g : SimpleData) (t : Tab) : Prop where
  T_eq : t.T = g.target
  ents_ok : ∀ e ∈ t.ents, g.ind e.w = e.ind ∧ g.dim e.w = e.dim ∧
    g.selfDual e.w = e.sd ∧ g.pseudoreal e.w = e.pr
  complete : ∀ w, w.length = g.rank → w ≠ g.zeroW → 2 * g.ind w ≤ g.target →
    ∃ e ∈ t.ents, e.w = w
  wf : WF g
  fd : fundDimsB g = true
  dim2 : ∀ e ∈ t.ents, 2 ≤ e.dim

def entryOK (g : SimpleData) (e : Entry) : Bool :=
  g.ind e.w == e.ind && g.dim e.w == e.dim && g.selfDual e.w == e.sd &&
    g.pseudoreal e.w == e.pr

/-- The Boolean check of a table against a Phase 1 certificate. -/
def tabB (g : SimpleData) (C : Certificate) (t : Tab) : Bool :=
  t.T == g.target && t.ents.all (entryOK g) && C.irreps.all (fun w => t.ents.any (·.w == w)) &&
    wfB g && fundDimsB g && t.ents.all (fun e => decide (2 ≤ e.dim))

/-- The certificate's `irreps` contain every non-trivial `w` with `wt w ≤ target`. -/
theorem cert_irreps {g : SimpleData} {C : Certificate} (hC : C.check g = true)
    (w : List Nat) (hlen : w.length = g.rank) (hne : w ≠ g.zeroW)
    (hle : g.wt w ≤ g.target) : w ∈ C.irreps := by
  have hS := C.checkSpec_of_check g hC
  simp only [Certificate.checkSpec, Certificate.checkCore, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hcut⟩, hbox⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hS
  have hiw : g.ind w ≤ g.wt w := by unfold SimpleData.wt; split <;> omega
  rcases box_or_cut w C.K (by rw [hlen, hK]) with hb | ⟨e, he, hew⟩
  · have := hbox w (mem_box hb)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true,
      List.contains_iff_mem] at this
    rcases this with ((h | h) | h) | ⟨⟨⟨h0, _⟩, _⟩, _⟩
    · exact absurd h hne
    · omega
    · omega
    · exact h0
  · have h1 := hcut e he
    have h2 := g.ind_mono hew
    try simp only [decide_eq_true_eq] at h1
    omega

theorem tabOK_of {g : SimpleData} {C : Certificate} {t : Tab} (hC : C.check g = true)
    (ht : tabB g C t = true) : TabOK g t := by
  simp only [tabB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hT, hents⟩, hcomp⟩, hwf⟩, hfd⟩, hd2⟩ := ht
  refine ⟨hT, fun e he => ?_, fun w hlen hne hle => ?_, wf_of_wfB hwf, hfd,
    fun e he => by simpa using hd2 e he⟩
  · have := hents e he
    simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · have hw : g.wt w ≤ g.target := by unfold SimpleData.wt; split <;> omega
    obtain ⟨e, he, hew⟩ := hcomp w (cert_irreps hC w hlen hne hw)
    exact ⟨e, he, by simpa using hew⟩

/-! ## Finite form of the bound -/

def mulB (half : Bool) : Nat := if half then 1 else 2

/-- The basic inequality at both ends, and self-duality if `half`. -/
def pairIneq (ta tb : Tab) (ea eb : Entry) (half : Bool) : Bool :=
  mulB half * ea.ind * eb.dim ≤ ta.T && mulB half * eb.ind * ea.dim ≤ tb.T &&
    (!half || (ea.sd && eb.sd))

/-- All `(Rₐ, R_b, half)` allowed for a hyper charged exactly under two factors. -/
def pairList (ta tb : Tab) : List (Entry × Entry × Bool) :=
  ta.ents.flatMap fun ea => tb.ents.flatMap fun eb =>
    ([false, true].filter fun hf => pairIneq ta tb ea eb hf &&
      (!hf || (ea.pr != eb.pr))).map fun hf => (ea, eb, hf)

/-- The inequality at the three ends of a hyper charged under `a, b, d`. -/
def tripleIneq (ta tb td : Tab) (ea eb ed : Entry) (half : Bool) : Bool :=
  mulB half * ea.ind * (eb.dim * ed.dim) ≤ ta.T &&
  mulB half * eb.ind * (ea.dim * ed.dim) ≤ tb.T &&
  mulB half * ed.ind * (ea.dim * eb.dim) ≤ td.T &&
  (!half || (ea.sd && eb.sd && ed.sd))

def tripleList (ta tb td : Tab) : List (Entry × Entry × Entry × Bool) :=
  ta.ents.flatMap fun ea => tb.ents.flatMap fun eb => td.ents.flatMap fun ed =>
    ([false, true].filter fun hf => tripleIneq ta tb td ea eb ed hf).map
      fun hf => (ea, eb, ed, hf)

/-- Pairs allowed by the inequality *with a third factor of dimension `≥ 2`*. -/
def dblIneq (ta tb : Tab) (ea eb : Entry) (half : Bool) : Bool :=
  2 * mulB half * ea.ind * eb.dim ≤ ta.T && 2 * mulB half * eb.ind * ea.dim ≤ tb.T &&
    (!half || (ea.sd && eb.sd))

/-- Some pair of entries passes `dblIneq`. -/
def dblNZ (ta tb : Tab) : Bool :=
  ta.ents.any fun ea => tb.ents.any fun eb => dblIneq ta tb ea eb false || dblIneq ta tb ea eb true

theorem dbl_of_triple {ta tb : Tab} {ea eb ed : Entry} {hf : Bool}
    (hea : ea ∈ ta.ents) (heb : eb ∈ tb.ents) (hed2 : 2 ≤ ed.dim)
    (h1 : mulB hf * ea.ind * (eb.dim * ed.dim) ≤ ta.T)
    (h2 : mulB hf * eb.ind * (ea.dim * ed.dim) ≤ tb.T) (hsd : hf = true → ea.sd ∧ eb.sd) :
    dblNZ ta tb = true := by
  simp only [dblNZ, List.any_eq_true, Bool.or_eq_true]
  refine ⟨ea, hea, eb, heb, ?_⟩
  have k1 : 2 * mulB hf * ea.ind * eb.dim ≤ ta.T := by
    have : 2 * mulB hf * ea.ind * eb.dim ≤ mulB hf * ea.ind * (eb.dim * ed.dim) := by
      rw [Nat.mul_comm eb.dim ed.dim, ← Nat.mul_assoc, Nat.mul_comm 2 (mulB hf),
        Nat.mul_assoc (mulB hf) 2, Nat.mul_comm 2 ea.ind, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hed2)
    omega
  have k2 : 2 * mulB hf * eb.ind * ea.dim ≤ tb.T := by
    have : 2 * mulB hf * eb.ind * ea.dim ≤ mulB hf * eb.ind * (ea.dim * ed.dim) := by
      rw [Nat.mul_comm ea.dim ed.dim, ← Nat.mul_assoc, Nat.mul_comm 2 (mulB hf),
        Nat.mul_assoc (mulB hf) 2, Nat.mul_comm 2 eb.ind, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hed2)
    omega
  cases hf
  · exact .inl (by simp [dblIneq, k1, k2])
  · obtain ⟨s1, s2⟩ := hsd rfl
    exact .inr (by simp [dblIneq, k1, k2, s1, s2])

theorem mulH_eq (h : SHyper) : mulH h = mulB h.half := rfl

variable {gs : List SimpleData} {c : List SHyper}

/-- The entry of a non-trivial factor of a multi-charged hyper. -/
theorem entry_of (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) {ta : Tab} (hta : TabOK (fac gs a) ta)
    (hfdb : fundDimsB (fac gs b) = true) (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b) :
    ∃ ea ∈ ta.ents, ea.w = wAt h a := by
  have h2 := two_ind_le hwf hc hh hv ha hb hab hfdb hntb
  rw [targetAt] at h2
  exact hta.complete _ (hv.2.1 a ha) hnta h2

/-- **Finite form of the basic inequality**, two charged factors. -/
theorem pair_entries (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) {ta tb : Tab} (hta : TabOK (fac gs a) ta)
    (htb : TabOK (fac gs b) tb) (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b) :
    ∃ ea ∈ ta.ents, ∃ eb ∈ tb.ents, ea.w = wAt h a ∧ eb.w = wAt h b ∧
      pairIneq ta tb ea eb h.half = true := by
  obtain ⟨ea, hea, hwa⟩ := entry_of hwf hc hh hv ha hb hab hta htb.fd hnta hntb
  obtain ⟨eb, heb, hwb⟩ :=
    entry_of hwf hc hh hv hb ha (Ne.symm hab) htb hta.fd hntb hnta
  refine ⟨ea, hea, eb, heb, hwa, hwb, ?_⟩
  obtain ⟨ia, da, sa, _⟩ := hta.ents_ok ea hea
  obtain ⟨ib, db, sb, _⟩ := htb.ents_ok eb heb
  have p1 := pair_bound hwf hc hh hv ha hb hab
  have p2 := pair_bound hwf hc hh hv hb ha (Ne.symm hab)
  rw [← hwa, ← hwb, ia, db, mulH_eq, targetAt, ← hta.T_eq] at p1
  rw [← hwa, ← hwb, ib, da, mulH_eq, targetAt, ← htb.T_eq] at p2
  simp only [pairIneq, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨p1, p2⟩, ?_⟩
  cases hhalf : h.half
  · exact .inl rfl
  · right
    obtain ⟨hsd, _⟩ := hv.2.2.2 hhalf
    rw [← sa, ← sb, hwa, hwb]
    exact ⟨hsd a ha, hsd b hb⟩

/-! ### Exactly two charged factors: the parity of pseudoreal factors -/

theorem pseudoreal_zeroW (g : SimpleData) : g.pseudoreal g.zeroW = false := by
  have : g.height2rho g.zeroW = 0 := by
    unfold SimpleData.height2rho SimpleData.zeroW
    have : ∀ l : List (List Nat), lsum (l.map fun c => dot (List.replicate g.rank 0) c) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, lsum, dot_replicate_zero_left] at ih ⊢; omega
    exact this _
  simp [SimpleData.pseudoreal, this]

theorem ssum_two {n i j : Nat} {f : Nat → Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (h : ∀ b < n, b ≠ i → b ≠ j → f b = 0) : ssum n f = f i + f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ssum_succ]
    by_cases hin : i = n
    · subst hin
      rw [ssum_single (show j < i by omega) (fun b hb hbj => h b (by omega) (by omega) hbj)]
      omega
    · by_cases hjn : j = n
      · subst hjn
        rw [ssum_single (show i < j by omega) (fun b hb hbi => h b (by omega) hbi (by omega))]
      · rw [ih (by omega) (by omega) (fun b hb h1 h2 => h b (by omega) h1 h2),
          h n (by omega) (Ne.symm hin) (Ne.symm hjn)]
        rfl

/-- **Two charged factors exactly**: the triple `(Rₐ, R_b, half)` is in `pairList`. -/
theorem pair_entries_exact (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hab : a ≠ b) {ta tb : Tab} (hta : TabOK (fac gs a) ta)
    (htb : TabOK (fac gs b) tb) (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b)
    (hrest : ∀ d < gs.length, d ≠ a → d ≠ b → TrivAt gs h d) :
    ∃ ea eb, ea.w = wAt h a ∧ eb.w = wAt h b ∧ (ea, eb, h.half) ∈ pairList ta tb := by
  obtain ⟨ea, hea, eb, heb, hwa, hwb, hineq⟩ :=
    pair_entries hwf hc hh hv ha hb hab hta htb hnta hntb
  refine ⟨ea, eb, hwa, hwb, ?_⟩
  simp only [pairList, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  refine ⟨ea, hea, eb, heb, h.half, ⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · cases h.half <;> simp
  · simp only [hineq, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
    cases hhalf : h.half
    · exact .inl rfl
    · right
      obtain ⟨_, hodd⟩ := hv.2.2.2 hhalf
      obtain ⟨_, _, _, pa⟩ := hta.ents_ok ea hea
      obtain ⟨_, _, _, pb⟩ := htb.ents_ok eb heb
      unfold numPseudo at hodd
      rw [ssum_two ha hb hab (fun d hd h1 h2 => by
        have := hrest d hd h1 h2; unfold TrivAt at this
        rw [this, pseudoreal_zeroW]; rfl)] at hodd
      rw [← pa, ← pb, hwa, hwb]
      revert hodd
      cases (fac gs a).pseudoreal (wAt h a) <;> cases (fac gs b).pseudoreal (wAt h b) <;> simp

/-- **Three charged factors**: `(Rₐ, R_b, R_d, half)` is in `tripleList`. -/
theorem triple_entries (hwf : ∀ b < gs.length, WF (fac gs b)) (hc : Conformal gs c)
    {h : SHyper} (hh : h ∈ c) (hv : Valid gs h) {a b d : Nat} (ha : a < gs.length)
    (hb : b < gs.length) (hd : d < gs.length) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {ta tb td : Tab} (hta : TabOK (fac gs a) ta) (htb : TabOK (fac gs b) tb)
    (htd : TabOK (fac gs d) td) (hnta : ¬ TrivAt gs h a) (hntb : ¬ TrivAt gs h b)
    (hntd : ¬ TrivAt gs h d) :
    ∃ ea eb ed, ea.w = wAt h a ∧ eb.w = wAt h b ∧ ed.w = wAt h d ∧
      (ea, eb, ed, h.half) ∈ tripleList ta tb td := by
  obtain ⟨ea, hea, hwa⟩ := entry_of hwf hc hh hv ha hb hab hta htb.fd hnta hntb
  obtain ⟨eb, heb, hwb⟩ := entry_of hwf hc hh hv hb ha (Ne.symm hab) htb hta.fd hntb hnta
  obtain ⟨ed, hed, hwd⟩ := entry_of hwf hc hh hv hd ha (Ne.symm had) htd hta.fd hntd hnta
  refine ⟨ea, eb, ed, hwa, hwb, hwd, ?_⟩
  obtain ⟨ia, da, sa, _⟩ := hta.ents_ok ea hea
  obtain ⟨ib, db, sb, _⟩ := htb.ents_ok eb heb
  obtain ⟨id, dd, sd, _⟩ := htd.ents_ok ed hed
  have p1 := triple_bound hwf hc hh hv ha hb hd hab had hbd
  have p2 := triple_bound hwf hc hh hv hb ha hd (Ne.symm hab) hbd had
  have p3 := triple_bound hwf hc hh hv hd ha hb (Ne.symm had) (Ne.symm hbd) hab
  rw [← hwa, ← hwb, ← hwd, ia, db, dd, mulH_eq, targetAt, ← hta.T_eq] at p1
  rw [← hwa, ← hwb, ← hwd, ib, da, dd, mulH_eq, targetAt, ← htb.T_eq] at p2
  rw [← hwa, ← hwb, ← hwd, id, da, db, mulH_eq, targetAt, ← htd.T_eq] at p3
  simp only [tripleList, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  refine ⟨ea, hea, eb, heb, ed, hed, h.half, ⟨?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · cases h.half <;> simp
  · simp only [tripleIneq, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    refine ⟨⟨⟨p1, p2⟩, p3⟩, ?_⟩
    cases hhalf : h.half
    · exact .inl rfl
    · right
      obtain ⟨hsd, _⟩ := hv.2.2.2 hhalf
      rw [← sa, ← sb, ← sd, hwa, hwb, hwd]
      exact ⟨⟨hsd a ha, hsd b hb⟩, hsd d hd⟩

end Semisimple
end N2
