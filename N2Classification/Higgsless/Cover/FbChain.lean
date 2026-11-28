import N2Classification.Higgsless.Cover.FbEmb
import N2Classification.Higgsless.Cover.FbFam

/-!
# The `c = 6` chains `fa_skC L a b` with an end carrying a local witness (`fb_`)

The end gadget `a` of `fa_skC L a b` (`ub-finA`, `Cover/FinIrrFam.lean`) together with its
`USp(6)` is the catalogue end `usp6Ends[i]` (up to labels): `fb_cat`.  For thirteen gadgets the
catalogue end carries a local witness, on the end (`TrkLocalSpin`) or on the end with the adjacent
trunk `SO(8)` (`TkEnd`, `Cover/TrunkEnds.lean`); `fb_easy`.  Through a weak embedding (`FbEmb`) of
`tkX eb` (resp. `eb`) into `fa_skC L a b`, at either end, every realisation of a chain with an
easy end and `L ≥ 1` has a Higgs witness: `fb_C_wit`.

`FbEndPos t u w off ke kt ko`: in `t`, the end `USp(6)` is node `u`, the adjacent trunk `SO(8)` is
node `w` (edge `kt`), the gadget nodes are `off + j`, the attaching edge is `ke`, the gadget edges
are `ko + k`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The catalogue end `eb` is `USp(6)` (residual `rr`) joined through `(□, r)` to the gadget `g`. -/
structure FbEndOf (eb g : Skeleton) (r : Rep) (rr : Nat) : Prop where
  nlen : eb.nodes.length = g.nodes.length + 1
  elen : eb.edges.length = g.edges.length + 1
  k0 : kindAt eb 0 = .fac (.C 3)
  r0 : (eb.nodes.getD 0 dfltNode).residual = rr
  kg : ∀ j < g.nodes.length, kindAt eb (j + 1) = kindAt g j
  rg : ∀ j < g.nodes.length, (eb.nodes.getD (j + 1) dfltNode).residual = (g.nodes.getD j dfltNode).residual
  e0 : eb.edges.getD 0 dE = ⟨0, 1, .F, r, true⟩
  eg : ∀ k < g.edges.length, eb.edges.getD (k + 1) dE = shiftE 1 (g.edges.getD k dE)
  gends : ∀ k < g.edges.length, (g.edges.getD k dE).a < g.nodes.length ∧ (g.edges.getD k dE).b < g.nodes.length

/-- **Position of an end in `t`.** -/
structure FbEndPos (t g : Skeleton) (r : Rep) (rr u off ke ko : Nat) : Prop where
  ulen : u < t.nodes.length
  ku : kindAt t u = .fac (.C 3)
  ru : rr ≠ 0 → (t.nodes.getD u dfltNode).residual = rr
  glen : off + g.nodes.length ≤ t.nodes.length
  uoff : u < off
  kg : ∀ j < g.nodes.length, kindAt t (off + j) = kindAt g j
  rg : ∀ j < g.nodes.length, (t.nodes.getD (off + j) dfltNode).residual = (g.nodes.getD j dfltNode).residual
  kelen : ke < t.edges.length
  ee : t.edges.getD ke dE = ⟨off, u, r, .F, true⟩
  golen : ko + g.edges.length ≤ t.edges.length
  ke_ko : ke < ko ∨ ko + g.edges.length ≤ ke
  eg : ∀ k < g.edges.length, t.edges.getD (ko + k) dE = faShE off (g.edges.getD k dE)

/-- The adjacent trunk `SO(8)`. -/
structure FbEndSO8 (t : Skeleton) (u w kt off ke ko ng : Nat) : Prop where
  wlen : w < t.nodes.length
  kw : kindAt t w = .fac (.D 4)
  rw0 : (t.nodes.getD w dfltNode).residual = 0
  wu : w ≠ u
  woff : w < off
  ktlen : kt < t.edges.length
  et : t.edges.getD kt dE = ⟨w, u, .V, .F, true⟩
  kt_ke : kt ≠ ke
  kt_ko : kt < ko ∨ ko + ng ≤ kt

/-- The weak embedding of `eb`. -/
def fbEndEmb {eb g t : Skeleton} {r : Rep} {rr u off ke ko : Nat} (E : FbEndOf eb g r rr)
    (P : FbEndPos t g r rr u off ke ko) : FbEmb eb t where
  ι i := if i = 0 then u else off + (i - 1)
  κ k := if k = 0 then ke else ko + (k - 1)
  fl k := k == 0
  nlt i hi := by
    rw [E.nlen] at hi
    split
    · exact P.ulen
    · have := P.glen; omega
  kind i hi := by
    rw [E.nlen] at hi
    split
    · next h => subst h; rw [P.ku, E.k0]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [show j + 1 - 1 = j by omega, P.kg j (by omega), E.kg j (by omega)]
  res i hi hne := by
    rw [E.nlen] at hi
    split
    · next h => subst h; rw [E.r0] at hne ⊢; exact P.ru hne
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [show j + 1 - 1 = j by omega, P.rg j (by omega), E.rg j (by omega)]
  ιinj i hi j hj h := by
    have := P.uoff
    split at h <;> split at h <;> omega
  elt k hk := by
    rw [E.elen] at hk
    split
    · exact P.kelen
    · have := P.golen; omega
  edge k hk := by
    rw [E.elen] at hk
    by_cases h0 : k = 0
    · subst h0
      simp only [if_true, beq_self_eq_true]
      rw [P.ee, E.e0]
      simp [fbImgE]
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [show k + 1 ≠ 0 by omega, if_false, show (k + 1 == 0) = false by simp,
        show k + 1 - 1 = k by omega]
      rw [P.eg k (by omega), E.eg k (by omega)]
      have := E.gends k (by omega)
      simp only [fbImgE, shiftE, faShE, Bool.false_eq_true, if_false,
        show (g.edges.getD k dE).a + 1 ≠ 0 by omega, show (g.edges.getD k dE).b + 1 ≠ 0 by omega,
        Nat.add_sub_cancel]
      congr 1 <;> omega
  κinj k hk k' hk' h := by
    have := P.ke_ko
    rw [E.elen] at hk hk'
    split at h <;> split at h <;> omega

theorem fb_tkX_edge (eb : Skeleton) {k : Nat} (hk : k < eb.edges.length) :
    (tkX eb).edges.getD (k + 1) dE = shiftE 1 (eb.edges.getD k dE) := by
  simp [tkX, List.getD_eq_getElem?_getD, hk]

/-- The weak embedding of `tkX eb`. -/
def fbEndEmbX {eb g t : Skeleton} {r : Rep} {rr u w off ke kt ko : Nat} (E : FbEndOf eb g r rr)
    (P : FbEndPos t g r rr u off ke ko) (W : FbEndSO8 t u w kt off ke ko g.edges.length) :
    FbEmb (tkX eb) t where
  ι i := if i = 0 then w else if i = 1 then u else off + (i - 2)
  κ k := if k = 0 then kt else if k = 1 then ke else ko + (k - 2)
  fl k := k == 1
  nlt i hi := by
    simp only [tkX, List.length_cons] at hi; rw [E.nlen] at hi
    split
    · exact W.wlen
    · split
      · exact P.ulen
      · have := P.glen; omega
  kind i hi := by
    simp only [tkX, List.length_cons] at hi; rw [E.nlen] at hi
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · simp only [if_true]; rw [W.kw]; rfl
    · simp only [show (1 : Nat) ≠ 0 by omega, if_false, if_true]
      rw [P.ku]; show _ = kindAt eb 0; rw [E.k0]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, if_false,
        show j + 2 - 2 = j by omega]
      rw [P.kg j (by omega)]; show _ = kindAt eb (j + 1); rw [E.kg j (by omega)]
  res i hi hne := by
    simp only [tkX, List.length_cons] at hi; rw [E.nlen] at hi
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
    · simp only [if_true]; rw [W.rw0]; rfl
    · simp only [show (1 : Nat) ≠ 0 by omega, if_false, if_true]
      have h0 : (eb.nodes.getD 0 dfltNode).residual = rr := E.r0
      change (eb.nodes.getD 0 dfltNode).residual ≠ 0 at hne
      show _ = (eb.nodes.getD 0 dfltNode).residual
      rw [h0] at hne ⊢; exact P.ru hne
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, if_false,
        show j + 2 - 2 = j by omega]
      rw [P.rg j (by omega)]; show _ = (eb.nodes.getD (j + 1) dfltNode).residual
      rw [E.rg j (by omega)]
  ιinj i hi j hj h := by
    have := P.uoff; have := W.woff; have := W.wu
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  elt k hk := by
    simp only [tkX, List.length_cons, List.length_map] at hk; rw [E.elen] at hk
    split
    · exact W.ktlen
    · split
      · exact P.kelen
      · have := P.golen; omega
  edge k hk := by
    simp only [tkX, List.length_cons, List.length_map] at hk; rw [E.elen] at hk
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | h2
    · simp only [if_true, show ((0 : Nat) == 1) = false by rfl]
      rw [W.et]; rfl
    · simp only [show (1 : Nat) ≠ 0 by omega, if_false, if_true, beq_self_eq_true]
      rw [P.ee]
      rw [fb_tkX_edge eb (k := 0) (by have := E.elen; omega), E.e0]; rfl
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, if_false,
        show (k + 2 == 1) = false by simp, show k + 2 - 2 = k by omega]
      rw [P.eg k (by omega)]
      rw [fb_tkX_edge eb (k := k + 1) (by have := E.elen; omega), E.eg k (by omega)]
      have := E.gends k (by omega)
      simp only [fbImgE, shiftE, faShE, Bool.false_eq_true, if_false,
        show (g.edges.getD k dE).a + 1 + 1 ≠ 0 by omega, show (g.edges.getD k dE).b + 1 + 1 ≠ 0 by omega,
        show (g.edges.getD k dE).a + 1 + 1 ≠ 1 by omega, show (g.edges.getD k dE).b + 1 + 1 ≠ 1 by omega]
      congr 1 <;> omega
  κinj k hk k' hk' h := by
    have := P.ke_ko; have := W.kt_ke; have := W.kt_ko
    simp only [tkX, List.length_cons, List.length_map] at hk hk'; rw [E.elen] at hk hk'
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega


end N2.HU

/-! ## Positions in `fa_skC L a b` -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The trunk of `fa_skC L a b`. -/
def fbCT (L a b : Nat) : Skeleton :=
  faTrunk6 L (if (faCE a).2.2 then 1 else 0) (if (faCE b).2.2 then 1 else 0)
/-- The trunk with the gadget `a`. -/
def fbCA (L a b : Nat) : Skeleton :=
  faAtt (fbCT L a b) (faCE a).1 ⟨(fbCT L a b).nodes.length, 0, (faCE a).2.1, .F, true⟩

theorem fbC_eq (L a b : Nat) : fa_skC L a b =
    faAtt (fbCA L a b) (faCE b).1 ⟨(fbCA L a b).nodes.length, 2 * L, (faCE b).2.1, .F, true⟩ := rfl

theorem fbCT_nlen (L a b : Nat) : (fbCT L a b).nodes.length = 2 * L + 1 := by simp [fbCT, faTrunk6]
theorem fbCT_elen (L a b : Nat) : (fbCT L a b).edges.length = 2 * L := by simp [fbCT, faTrunk6]

theorem fbCT_node (L a b : Nat) {i : Nat} (hi : i < 2 * L + 1) :
    (fbCT L a b).nodes.getD i dfltNode = if i % 2 = 1 then faSo 8 0 else
      faSp 6 ((if i = 0 then (if (faCE a).2.2 then 1 else 0) else 0) +
        (if i = 2 * L then (if (faCE b).2.2 then 1 else 0) else 0)) :=
  fb_gd_range_map _ _ _ hi

theorem fbCT_edge (L a b : Nat) {i : Nat} (hi : i < 2 * L) :
    (fbCT L a b).edges.getD i dE =
      if i % 2 = 0 then ⟨i + 1, i, .V, .F, true⟩ else ⟨i, i + 1, .V, .F, true⟩ :=
  fb_gd_range_map _ _ _ hi

theorem fbCA_nlen (L a b : Nat) : (fbCA L a b).nodes.length = 2 * L + 1 + (faCE a).1.nodes.length := by
  rw [fbCA, fb_att_nlen, fbCT_nlen]
theorem fbCA_elen (L a b : Nat) : (fbCA L a b).edges.length = 2 * L + 1 + (faCE a).1.edges.length := by
  rw [fbCA, fb_att_elen, fbCT_elen]

theorem fbC_nlen (L a b : Nat) :
    (fa_skC L a b).nodes.length = 2 * L + 1 + (faCE a).1.nodes.length + (faCE b).1.nodes.length := by
  rw [fbC_eq, fb_att_nlen, fbCA_nlen]
theorem fbC_elen (L a b : Nat) :
    (fa_skC L a b).edges.length = 2 * L + 1 + (faCE a).1.edges.length + 1 + (faCE b).1.edges.length := by
  rw [fbC_eq, fb_att_elen, fbCA_elen]

/-- Trunk nodes of `fa_skC`. -/
theorem fbC_tnode (L a b : Nat) {i : Nat} (hi : i < 2 * L + 1) :
    (fa_skC L a b).nodes.getD i dfltNode = (fbCT L a b).nodes.getD i dfltNode := by
  rw [fbC_eq, fb_att_n_lt _ _ _ (by rw [fbCA_nlen]; omega), fbCA,
    fb_att_n_lt _ _ _ (by rw [fbCT_nlen]; exact hi)]

theorem fbC_tedge (L a b : Nat) {i : Nat} (hi : i < 2 * L) :
    (fa_skC L a b).edges.getD i dE = (fbCT L a b).edges.getD i dE := by
  rw [fbC_eq, fb_att_e_lt _ _ _ (by rw [fbCA_elen]; omega), fbCA,
    fb_att_e_lt _ _ _ (by rw [fbCT_elen]; exact hi)]

theorem fb_att_e_att' (s g : Skeleton) (E : Edge) {i : Nat} (h : i = s.edges.length) :
    (faAtt s g E).edges.getD i dE = E := by subst h; exact fb_att_e_att s g E

theorem fb_kindAt_eq {s t : Skeleton} {i j : Nat}
    (h : s.nodes.getD i dfltNode = t.nodes.getD j dfltNode) : kindAt s i = kindAt t j := by
  show (s.nodes.getD i dfltNode).k = (t.nodes.getD j dfltNode).k; rw [h]

/-- **The `a` end** (`L ≥ 1`, or `L = 0` with the gadget `b` carrying no `½□`). -/
theorem fbC_posA (L a b : Nat) (hL : 1 ≤ L ∨ (faCE b).2.2 = false ∨ (faCE a).2.2 = false) :
    FbEndPos (fa_skC L a b) (faCE a).1 (faCE a).2.1 (if (faCE a).2.2 then 1 else 0) 0
      (2 * L + 1) (2 * L) (2 * L + 1) where
  ulen := by rw [fbC_nlen]; omega
  ku := by
    show ((fa_skC L a b).nodes.getD 0 dfltNode).k = _
    rw [fbC_tnode L a b (i := 0) (by omega), fbCT_node L a b (i := 0) (by omega)]
    simp [faSp]
  ru hne := by
    rw [fbC_tnode L a b (i := 0) (by omega), fbCT_node L a b (i := 0) (by omega)]
    rcases hL with hL | hL | hL
    · simp [faSp, show (0 : Nat) ≠ 2 * L by omega]
    · simp [faSp, hL]
    · simp [hL] at hne
  glen := by rw [fbC_nlen]; omega
  uoff := by omega
  kg j hj := by
    apply fb_kindAt_eq
    rw [fbC_eq, fb_att_n_lt _ _ _ (by rw [fbCA_nlen]; omega), fbCA, ← fbCT_nlen L a b, fb_att_n_g]
  rg j hj := by
    rw [fbC_eq, fb_att_n_lt _ _ _ (by rw [fbCA_nlen]; omega), fbCA, ← fbCT_nlen L a b, fb_att_n_g]
  kelen := by rw [fbC_elen]; omega
  ee := by
    rw [fbC_eq, fb_att_e_lt _ _ _ (by rw [fbCA_elen]; omega), fbCA,
      fb_att_e_att' _ _ _ (fbCT_elen L a b).symm, fbCT_nlen]
  golen := by rw [fbC_elen]; omega
  ke_ko := by omega
  eg k hk := by
    rw [fbC_eq, fb_att_e_lt _ _ _ (by rw [fbCA_elen]; omega), fbCA,
      show 2 * L + 1 + k = (fbCT L a b).edges.length + 1 + k by rw [fbCT_elen], fb_att_e_g _ _ _ hk,
      fbCT_nlen]

theorem fbC_so8A (L a b : Nat) (hL : 1 ≤ L) :
    FbEndSO8 (fa_skC L a b) 0 1 0 (2 * L + 1) (2 * L) (2 * L + 1) (faCE a).1.edges.length where
  wlen := by rw [fbC_nlen]; omega
  kw := by
    show ((fa_skC L a b).nodes.getD 1 dfltNode).k = _
    rw [fbC_tnode L a b (i := 1) (by omega), fbCT_node L a b (i := 1) (by omega)]
    rfl
  rw0 := by rw [fbC_tnode L a b (i := 1) (by omega), fbCT_node L a b (i := 1) (by omega)]; rfl
  wu := by omega
  woff := by omega
  ktlen := by rw [fbC_elen]; omega
  et := by rw [fbC_tedge L a b (i := 0) (by omega), fbCT_edge L a b (i := 0) (by omega)]; rfl
  kt_ke := by omega
  kt_ko := by omega

/-- **The `b` end** (`L ≥ 1`, or `L = 0` with the gadget `a` carrying no `½□`). -/
theorem fbC_posB (L a b : Nat) (hL : 1 ≤ L ∨ (faCE a).2.2 = false ∨ (faCE b).2.2 = false) :
    FbEndPos (fa_skC L a b) (faCE b).1 (faCE b).2.1 (if (faCE b).2.2 then 1 else 0) (2 * L)
      (fbCA L a b).nodes.length (fbCA L a b).edges.length ((fbCA L a b).edges.length + 1) where
  ulen := by rw [fbC_nlen]; omega
  ku := by
    show ((fa_skC L a b).nodes.getD (2 * L) dfltNode).k = _
    rw [fbC_tnode L a b (i := 2 * L) (by omega), fbCT_node L a b (i := 2 * L) (by omega)]
    simp [faSp]
  ru hne := by
    rw [fbC_tnode L a b (i := 2 * L) (by omega), fbCT_node L a b (i := 2 * L) (by omega)]
    rcases hL with hL | hL | hL
    · simp [faSp, show 2 * L ≠ 0 by omega]
    · simp [faSp, hL]
    · simp [hL] at hne
  glen := by rw [fbC_nlen, fbCA_nlen]; exact Nat.le_refl _
  uoff := by rw [fbCA_nlen]; omega
  kg j hj := by apply fb_kindAt_eq; rw [fbC_eq, fb_att_n_g]
  rg j hj := by rw [fbC_eq, fb_att_n_g]
  kelen := by rw [fbC_elen, fbCA_elen]; omega
  ee := by rw [fbC_eq, fb_att_e_att]
  golen := by rw [fbC_elen, fbCA_elen]; omega
  ke_ko := by omega
  eg k hk := by rw [fbC_eq, fb_att_e_g _ _ _ hk]

theorem fbC_so8B (L a b : Nat) (hL : 1 ≤ L) :
    FbEndSO8 (fa_skC L a b) (2 * L) (2 * L - 1) (2 * L - 1) (fbCA L a b).nodes.length
      (fbCA L a b).edges.length ((fbCA L a b).edges.length + 1) (faCE b).1.edges.length where
  wlen := by rw [fbC_nlen]; omega
  kw := by
    show ((fa_skC L a b).nodes.getD (2 * L - 1) dfltNode).k = _
    rw [fbC_tnode L a b (i := 2 * L - 1) (by omega), fbCT_node L a b (i := 2 * L - 1) (by omega),
      if_pos (by omega)]
    rfl
  rw0 := by
    rw [fbC_tnode L a b (i := 2 * L - 1) (by omega), fbCT_node L a b (i := 2 * L - 1) (by omega),
      if_pos (by omega)]; rfl
  wu := by omega
  woff := by rw [fbCA_nlen]; omega
  ktlen := by rw [fbC_elen]; omega
  et := by
    rw [fbC_tedge L a b (i := 2 * L - 1) (by omega), fbCT_edge L a b (i := 2 * L - 1) (by omega),
      if_neg (by omega)]
    congr 1; omega
  kt_ke := by rw [fbCA_elen]; omega
  kt_ko := by rw [fbCA_elen]; omega


end N2.HU

/-! ## The ends with a local witness -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem fbC_posA' (L a b : Nat) (hL : 1 ≤ L) :
    FbEndPos (fa_skC L a b) (faCE a).1 (faCE a).2.1 (if (faCE a).2.2 then 1 else 0) 0
      (2 * L + 1) (2 * L) (2 * L + 1) := fbC_posA L a b (Or.inl hL)
theorem fbC_posB' (L a b : Nat) (hL : 1 ≤ L) :
    FbEndPos (fa_skC L a b) (faCE b).1 (faCE b).2.1 (if (faCE b).2.2 then 1 else 0) (2 * L)
      (fbCA L a b).nodes.length (fbCA L a b).edges.length ((fbCA L a b).edges.length + 1) :=
  fbC_posB L a b (Or.inl hL)

/-- The gadget `a` of `fa_cEnd` as a catalogue end. -/
abbrev FbCEnd (eb : Skeleton) (a : Nat) : Prop :=
  FbEndOf eb (faCE a).1 (faCE a).2.1 (if (faCE a).2.2 then 1 else 0)

theorem fbE0 : FbCEnd trkU5 0 := by constructor <;> decide
theorem fbE1 : FbCEnd tkU6 1 := by constructor <;> decide
theorem fbE2 : FbCEnd tkU7 2 := by constructor <;> decide
theorem fbE3 : FbCEnd trkU16 3 := by constructor <;> decide
theorem fbE4 : FbCEnd trkU8 4 := by constructor <;> decide
theorem fbE6 : FbCEnd tkU17 6 := by constructor <;> decide
theorem fbE9 : FbCEnd tkU28 9 := by constructor <;> decide
theorem fbE10 : FbCEnd tkU29 10 := by constructor <;> decide
theorem fbE11 : FbCEnd tkU30 11 := by constructor <;> decide
theorem fbE12 : FbCEnd tkU39 12 := by constructor <;> decide
theorem fbE13 : FbCEnd tkU31 13 := by constructor <;> decide
theorem fbE15 : FbCEnd tkU40 15 := by constructor <;> decide
theorem fbE18 : FbCEnd tkU26 18 := by constructor <;> decide

/-- The gadgets whose catalogue end carries a local witness. -/
def fbEasy : List Nat := [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13, 15, 18]

/-- **An easy end at the `a` side.** -/
theorem fb_C_endA {L a b : Nat} (hL : 1 ≤ L) (ha : a ∈ fbEasy) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fa_skC L a b) fs c) : HasHiggsWitness fs c := by
  simp only [fbEasy, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trkU5Local.fbWitness (fbEndEmb fbE0 (fbC_posA' L 0 b hL)) hfs hff hR
  · exact tkE6.fbWitness (fbEndEmbX fbE1 (fbC_posA' L 1 b hL) (fbC_so8A L 1 b hL)) hfs hff hR
  · exact tkE7.fbWitness (fbEndEmbX fbE2 (fbC_posA' L 2 b hL) (fbC_so8A L 2 b hL)) hfs hff hR
  · exact trkU16Local.fbWitness (fbEndEmb fbE3 (fbC_posA' L 3 b hL)) hfs hff hR
  · exact trkU8Local.fbWitness (fbEndEmb fbE4 (fbC_posA' L 4 b hL)) hfs hff hR
  · exact tkE17.fbWitness (fbEndEmbX fbE6 (fbC_posA' L 6 b hL) (fbC_so8A L 6 b hL)) hfs hff hR
  · exact tkE28.fbWitness (fbEndEmbX fbE9 (fbC_posA' L 9 b hL) (fbC_so8A L 9 b hL)) hfs hff hR
  · exact tkE29.fbWitness (fbEndEmbX fbE10 (fbC_posA' L 10 b hL) (fbC_so8A L 10 b hL)) hfs hff hR
  · exact tkE30.fbWitness (fbEndEmbX fbE11 (fbC_posA' L 11 b hL) (fbC_so8A L 11 b hL)) hfs hff hR
  · exact tkE39.fbWitness (fbEndEmbX fbE12 (fbC_posA' L 12 b hL) (fbC_so8A L 12 b hL)) hfs hff hR
  · exact tkE31.fbWitness (fbEndEmbX fbE13 (fbC_posA' L 13 b hL) (fbC_so8A L 13 b hL)) hfs hff hR
  · exact tkE40.fbWitness (fbEndEmbX fbE15 (fbC_posA' L 15 b hL) (fbC_so8A L 15 b hL)) hfs hff hR
  · exact tkE26.fbWitness (fbEndEmbX fbE18 (fbC_posA' L 18 b hL) (fbC_so8A L 18 b hL)) hfs hff hR

/-- **An easy end at the `b` side.** -/
theorem fb_C_endB {L a b : Nat} (hL : 1 ≤ L) (hb : b ∈ fbEasy) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fa_skC L a b) fs c) : HasHiggsWitness fs c := by
  simp only [fbEasy, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trkU5Local.fbWitness (fbEndEmb fbE0 (fbC_posB' L a 0 hL)) hfs hff hR
  · exact tkE6.fbWitness (fbEndEmbX fbE1 (fbC_posB' L a 1 hL) (fbC_so8B L a 1 hL)) hfs hff hR
  · exact tkE7.fbWitness (fbEndEmbX fbE2 (fbC_posB' L a 2 hL) (fbC_so8B L a 2 hL)) hfs hff hR
  · exact trkU16Local.fbWitness (fbEndEmb fbE3 (fbC_posB' L a 3 hL)) hfs hff hR
  · exact trkU8Local.fbWitness (fbEndEmb fbE4 (fbC_posB' L a 4 hL)) hfs hff hR
  · exact tkE17.fbWitness (fbEndEmbX fbE6 (fbC_posB' L a 6 hL) (fbC_so8B L a 6 hL)) hfs hff hR
  · exact tkE28.fbWitness (fbEndEmbX fbE9 (fbC_posB' L a 9 hL) (fbC_so8B L a 9 hL)) hfs hff hR
  · exact tkE29.fbWitness (fbEndEmbX fbE10 (fbC_posB' L a 10 hL) (fbC_so8B L a 10 hL)) hfs hff hR
  · exact tkE30.fbWitness (fbEndEmbX fbE11 (fbC_posB' L a 11 hL) (fbC_so8B L a 11 hL)) hfs hff hR
  · exact tkE39.fbWitness (fbEndEmbX fbE12 (fbC_posB' L a 12 hL) (fbC_so8B L a 12 hL)) hfs hff hR
  · exact tkE31.fbWitness (fbEndEmbX fbE13 (fbC_posB' L a 13 hL) (fbC_so8B L a 13 hL)) hfs hff hR
  · exact tkE40.fbWitness (fbEndEmbX fbE15 (fbC_posB' L a 15 hL) (fbC_so8B L a 15 hL)) hfs hff hR
  · exact tkE26.fbWitness (fbEndEmbX fbE18 (fbC_posB' L a 18 hL) (fbC_so8B L a 18 hL)) hfs hff hR

/-- **`c = 6` chains with an easy end, `L ≥ 1`: Higgs witness.** -/
theorem fb_C_wit {L a b : Nat} (hL : 1 ≤ L) (h : a ∈ fbEasy ∨ b ∈ fbEasy) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fa_skC L a b) fs c) : HasHiggsWitness fs c := by
  rcases h with h | h
  · exact fb_C_endA hL h hfs hff hR
  · exact fb_C_endB hL h hfs hff hR


end N2.HU

/-! ## `L = 0`: end patterns avoiding the trunk `SO(8)` -/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

theorem fb_tkX_node (eb : Skeleton) (i : Nat) :
    (tkX eb).nodes.getD (i + 1) dfltNode = eb.nodes.getD i dfltNode := by
  simp [tkX, List.getD_eq_getElem?_getD]

namespace LPat
variable {eb : Skeleton} {Γ : OSQ} (P : LPat (tkX eb) Γ)

/-- The pattern avoids the trunk `SO(8)` (node `0`, edge `0` of `tkX eb`). -/
def AvoidX : Prop :=
  (∀ v < P.nV, P.virt v = false → P.τ v ≠ 0) ∧ (∀ v < P.nV, P.τ v ≠ 0 ∨ P.virt v = true) ∧
  (∀ e < Γ.ne, P.virt (Γ.eso e) = false → P.σ e ≠ 0)

theorem tau_virt (h : P.AvoidX) {e : Nat} (he : e < Γ.ne) : P.τ (Γ.esp e) ≠ 0 :=
  h.1 _ (P.bnd e he).2 (P.esp_real he)

/-- **The pattern on `eb`.** -/
def unX (h : P.AvoidX) : LPat eb Γ where
  nV := P.nV
  τ v := P.τ v - 1
  virt := P.virt
  σ e := P.σ e - 1
  fwd := P.fwd
  ρ := P.ρ
  rep := P.rep
  wf := P.wf
  bnd := P.bnd
  vdim := P.vdim
  nlt v hv hr := by
    have := P.nlt v hv hr; have := h.1 v hv hr
    simp only [tkX, List.length_cons] at *; omega
  kind v hv hr := by
    have := P.kind v hv hr; have h0 := h.1 v hv hr
    obtain ⟨j, hj⟩ : ∃ j, P.τ v = j + 1 := ⟨P.τ v - 1, by omega⟩
    rw [hj] at this; rw [hj, Nat.add_sub_cancel]
    show (eb.nodes.getD j dfltNode).k ≠ _
    rw [← fb_tkX_node]; exact this
  sd := P.sd
  elt e he hr := by
    have := P.elt e he hr; have := h.2.2 e he hr
    simp only [tkX, List.length_cons, List.length_map] at *; omega
  eh e he hr := by
    have := P.eh e he hr; have h0 := h.2.2 e he hr
    obtain ⟨k, hk⟩ : ∃ k, P.σ e = k + 1 := ⟨P.σ e - 1, by omega⟩
    have hl := P.elt e he hr
    simp only [tkX, List.length_cons, List.length_map] at hl
    rw [hk, fb_tkX_edge eb (by omega)] at this
    rw [hk, Nat.add_sub_cancel]; exact this
  ea e he hr := by
    have := P.ea e he hr; have h0 := h.2.2 e he hr
    obtain ⟨k, hk⟩ : ∃ k, P.σ e = k + 1 := ⟨P.σ e - 1, by omega⟩
    have hl := P.elt e he hr
    simp only [tkX, List.length_cons, List.length_map] at hl
    rw [hk, fb_tkX_edge eb (by omega)] at this
    rw [hk, Nat.add_sub_cancel]
    simp only [shiftE] at this
    omega
  eb e he hr := by
    have := P.eb e he hr; have h0 := h.2.2 e he hr
    obtain ⟨k, hk⟩ : ∃ k, P.σ e = k + 1 := ⟨P.σ e - 1, by omega⟩
    have hl := P.elt e he hr
    simp only [tkX, List.length_cons, List.length_map] at hl
    rw [hk, fb_tkX_edge eb (by omega)] at this
    rw [hk, Nat.add_sub_cancel]
    simp only [shiftE] at this
    omega
  ra e he hr := by
    have := P.ra e he hr; have h0 := h.2.2 e he hr
    obtain ⟨k, hk⟩ : ∃ k, P.σ e = k + 1 := ⟨P.σ e - 1, by omega⟩
    have hl := P.elt e he hr
    simp only [tkX, List.length_cons, List.length_map] at hl
    rw [hk, fb_tkX_edge eb (by omega)] at this
    rw [hk, Nat.add_sub_cancel]
    simp only [shiftE] at this
    show ∃ ρ', roleOf (eb.nodes.getD _ dfltNode).k _ = _ ∧ _
    rw [← fb_tkX_node]; exact this
  rb e he hr := by
    have := P.rb e he hr; have h0 := h.2.2 e he hr
    obtain ⟨k, hk⟩ : ∃ k, P.σ e = k + 1 := ⟨P.σ e - 1, by omega⟩
    have hl := P.elt e he hr
    simp only [tkX, List.length_cons, List.length_map] at hl
    rw [hk, fb_tkX_edge eb (by omega)] at this
    rw [hk, Nat.add_sub_cancel]
    simp only [shiftE] at this
    show ∃ ρ', roleOf (eb.nodes.getD _ dfltNode).k _ = _ ∧ _
    rw [← fb_tkX_node]; exact this
  inj e he e' he' hr hr' hh := by
    have := h.2.2 e he hr; have := h.2.2 e' he' hr'
    exact P.inj e he e' he' hr hr' (by omega)
  leaf e he hv := by
    have := P.leaf e he hv; have h0 := P.tau_virt h he
    obtain ⟨j, hj⟩ : ∃ j, P.τ (Γ.esp e) = j + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
    rw [hj] at this; rw [hj, Nat.add_sub_cancel]
    show leafRole (eb.nodes.getD j dfltNode).k = _ ∧ tk_leafOK (eb.nodes.getD j dfltNode).k _ = _
    rw [← fb_tkX_node]; exact this
  leaf_inj e he e' he' hv hv' hh := by
    have := P.tau_virt h he; have := P.tau_virt h he'
    exact P.leaf_inj e he e' he' hv hv' (by omega)
  rep_lt := P.rep_lt

theorem unX_single4 (h : P.AvoidX) (hs : P.Single4) : (P.unX h).Single4 := by
  intro v hv e he e' he' hc
  apply hs v hv e he e' he'
  have hvr : P.virt v = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.1.1.1.1
  have h0 := h.1 v hv hvr
  obtain ⟨j, hj⟩ : ∃ j, P.τ v = j + 1 := ⟨P.τ v - 1, by omega⟩
  have hk : kindAt (tkX eb) (P.τ v) = kindAt eb (P.τ v - 1) := by
    rw [hj, Nat.add_sub_cancel]
    change ((tkX eb).nodes.getD (j + 1) dfltNode).k = (eb.nodes.getD j dfltNode).k
    rw [fb_tkX_node]
  have hc' : (!P.virt v && kindAt eb (P.τ v - 1) == .fac (.D 4) &&
      !P.virt (Γ.eso e) && !P.virt (Γ.eso e') &&
      (Γ.eso e == v || Γ.esp e == v) && (Γ.eso e' == v || Γ.esp e' == v)) = true := hc
  rw [← hk] at hc'
  exact hc'

theorem unX_snOK (h : P.AvoidX) {std : Nat → Bool} {sn : SNode} (hs : P.SnOK std sn) :
    (P.unX h).SnOK std sn := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := hs
  have hc0 := c0_mem sn hne
  have hc0r := (hiff _ (hlt _ hc0)).mp hc0
  refine ⟨hne, hnd, hlt, fun v hv => ?_, ?_, hgen⟩
  · rw [hiff v hv]
    show _ ↔ (P.virt v = false ∧ std v = false ∧ P.τ v - 1 = P.τ (sn.c 0) - 1)
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
    · rintro ⟨h1, h2, h3⟩
      have := h.1 v hv h1; have := h.1 _ (hlt _ hc0) hc0r.1
      exact ⟨h1, h2, by omega⟩
  · have h0 := h.1 _ (hlt _ hc0) hc0r.1
    obtain ⟨j, hj⟩ : ∃ j, P.τ (sn.c 0) = j + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero h0).symm⟩
    show ∀ f ∈ kindFacs (kindAt eb ((P.unX h).τ (sn.c 0))), ng f ≤ sn.ng
    show ∀ f ∈ kindFacs (kindAt eb (P.τ (sn.c 0) - 1)), ng f ≤ sn.ng
    rw [hj, Nat.add_sub_cancel]
    have := hng; rw [hj] at this
    show ∀ f ∈ kindFacs (eb.nodes.getD j dfltNode).k, ng f ≤ sn.ng
    rw [← fb_tkX_node]; exact this

end LPat

/-- **A `TkEnd` whose pattern avoids the trunk `SO(8)`, along a weak embedding of `eb`.** -/
theorem TkEnd.fbWitnessX {eb t : Skeleton} (T : TkEnd eb) (hX : T.P.AvoidX) (M : FbEmb eb t)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  let Q := (T.P.unX hX).fbmap M
  exact Q.exWitness D hfs hff hD (Q.uni_of_single D ((T.P.unX hX).fbmap_single4 M
    (T.P.unX_single4 hX T.single))) T.W
    (fun sn h => (T.P.unX hX).fbmap_snOK M (T.P.unX_snOK hX (T.hsn sn h))) T.hcov


/-- The gadgets whose end witness avoids the trunk `SO(8)` (all through the spinor, no `½□`). -/
def fbEasy0 : List Nat := [0, 1, 2, 3, 4, 6]

theorem fb_avoid6 : tkE6.P.AvoidX := by
  refine ⟨by decide, by decide, by decide⟩
theorem fb_avoid7 : tkE7.P.AvoidX := by
  refine ⟨by decide, by decide, by decide⟩
theorem fb_avoid17 : tkE17.P.AvoidX := by
  refine ⟨by decide, by decide, by decide⟩

/-- **A spinor end with a local witness avoiding the trunk, at the `a` side, any `L`.** -/
theorem fb_C_endA0 {L a b : Nat} (ha : a ∈ fbEasy0) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fa_skC L a b) fs c) : HasHiggsWitness fs c := by
  simp only [fbEasy0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact trkU5Local.fbWitness (fbEndEmb fbE0 (fbC_posA L 0 b (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact tkE6.fbWitnessX fb_avoid6 (fbEndEmb fbE1 (fbC_posA L 1 b (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact tkE7.fbWitnessX fb_avoid7 (fbEndEmb fbE2 (fbC_posA L 2 b (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact trkU16Local.fbWitness (fbEndEmb fbE3 (fbC_posA L 3 b (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact trkU8Local.fbWitness (fbEndEmb fbE4 (fbC_posA L 4 b (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact tkE17.fbWitnessX fb_avoid17 (fbEndEmb fbE6 (fbC_posA L 6 b (Or.inr (Or.inr rfl)))) hfs hff hR

/-- The same at the `b` side. -/
theorem fb_C_endB0 {L a b : Nat} (hb : b ∈ fbEasy0) {fs : List Factor}
    {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (fa_skC L a b) fs c) : HasHiggsWitness fs c := by
  simp only [fbEasy0, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact trkU5Local.fbWitness (fbEndEmb fbE0 (fbC_posB L a 0 (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact tkE6.fbWitnessX fb_avoid6 (fbEndEmb fbE1 (fbC_posB L a 1 (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact tkE7.fbWitnessX fb_avoid7 (fbEndEmb fbE2 (fbC_posB L a 2 (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact trkU16Local.fbWitness (fbEndEmb fbE3 (fbC_posB L a 3 (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact trkU8Local.fbWitness (fbEndEmb fbE4 (fbC_posB L a 4 (Or.inr (Or.inr rfl)))) hfs hff hR
  · exact tkE17.fbWitnessX fb_avoid17 (fbEndEmb fbE6 (fbC_posB L a 6 (Or.inr (Or.inr rfl)))) hfs hff hR

end N2.HU
