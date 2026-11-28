import N2Classification.Higgsless.Cover.ADEDt0

/-!
# Placing a whole tree pattern on a Dynkin/affine skeleton (`ade_`)

For a skeleton `s` whose effective graph is a tree pattern `P` (`IsoTo … P vs`, simple edges) and
whose edges are all half (`ffB`), every pattern edge `e` is realised by a unique skeleton edge
`ks e` (`TreeCtx`).  If every pattern vertex `a` plays one orthosymplectic role `ρ a` on all its
pattern edges, the orthosymplectic quiver `patQ P t d` (types `t a = roleSO (ρ a)`, any
dimensions `d a ≤ roleDim (ρ a)`) is placed on `s` (`TreeCtx.witness`), so a witness of
`patQ P t d` is a Higgs witness of every `D4Uniform` realisation.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- Edge `e` of a pattern. -/
def pE (P : Pattern) (e : Nat) : Nat × Nat := P.edges.getD e (0, 0)

/-- The orthosymplectic quiver on the vertices of `P`, types `t`, dimensions `d`; edge `e` of
`P` oriented `SO → USp`. -/
def patQ (P : Pattern) (t : Nat → Bool) (d : Nat → Nat) : OSQ :=
  ⟨t, d, P.edges.map fun e => if t e.1 then e else (e.2, e.1)⟩

section patQ
variable (P : Pattern) (t : Nat → Bool) (d : Nat → Nat)

theorem patQ_ne : (patQ P t d).ne = P.edges.length := by simp [patQ, OSQ.ne]

theorem patQ_get {e : Nat} (he : e < P.edges.length) :
    (patQ P t d).edges.getD e (0, 0) =
      if t (pE P e).1 then pE P e else ((pE P e).2, (pE P e).1) := by
  simp [patQ, pE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem he]

theorem patQ_eso {e : Nat} (he : e < P.edges.length) :
    (patQ P t d).eso e = if t (pE P e).1 then (pE P e).1 else (pE P e).2 := by
  unfold OSQ.eso; rw [patQ_get P t d he]; split <;> rfl

theorem patQ_esp {e : Nat} (he : e < P.edges.length) :
    (patQ P t d).esp e = if t (pE P e).1 then (pE P e).2 else (pE P e).1 := by
  unfold OSQ.esp; rw [patQ_get P t d he]; split <;> rfl

theorem patQ_wf (halt : ∀ e < P.edges.length, t (pE P e).1 ≠ t (pE P e).2)
    (hev : ∀ v, t v = false → d v % 2 = 0) : (patQ P t d).WF where
  edge_types e he := by
    rw [patQ_ne] at he
    rw [patQ_eso P t d he, patQ_esp P t d he]
    have := halt e he
    show t _ = true ∧ t _ = false
    cases h : t (pE P e).1 <;> simp_all
  usp_even v hv := hev v hv

end patQ

theorem pE_mem {P : Pattern} {e : Nat} (he : e < P.edges.length) : pE P e ∈ P.edges := by
  unfold pE; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; exact List.getElem_mem _

theorem pE_inj {P : Pattern} (hnd : (P.edges.map maxE).Nodup) {e e' : Nat}
    (he : e < P.edges.length) (he' : e' < P.edges.length) (h : maxE (pE P e) = maxE (pE P e')) :
    e = e' := by
  have h1 : (P.edges.map maxE)[e]'(by simpa using he) = (P.edges.map maxE)[e']'(by simpa using he') := by
    simp only [List.getElem_map]
    unfold pE at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he'] at h
    simpa using h
  exact (List.getElem_inj hnd).mp h1

theorem ade_nodup_map {f : Nat → Nat} : ∀ {l : List Nat}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, h, hf => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ade_nodup_map (List.nodup_cons.mp h).2
      (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    have := hf y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hxy
    subst this; exact (List.nodup_cons.mp h).1 hy

/-! ## The edges of a tree-shaped skeleton -/

/-- A skeleton whose effective graph is the tree pattern `P`, with its edge correspondence. -/
structure TreeCtx (s : Skeleton) (P : Pattern) where
  vs : List Nat
  ks : Nat → Nat
  iso : IsoTo s.nodes.length (effAdj s) P vs
  half : ∀ k < s.edges.length, (s.edges.getD k dE).half = true
  rng : ∀ e < P.edges.length, (pE P e).1 < P.m ∧ (pE P e).2 < P.m
  ne12 : ∀ e < P.edges.length, (pE P e).1 ≠ (pE P e).2
  ks_lt : ∀ e < P.edges.length, ks e < s.edges.length
  ks_j : ∀ e < P.edges.length,
    ade_joins s (ks e) (vs.getD (pE P e).1 0) (vs.getD (pE P e).2 0)
  ks_inj : ∀ e < P.edges.length, ∀ e' < P.edges.length, ks e = ks e' → e = e'

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- The skeleton node at pattern vertex `a`. -/
def vx (a : Nat) : Nat := C.vs.getD a 0
/-- The skeleton edge of pattern edge `e`. -/
def sE (e : Nat) : Edge := s.edges.getD (C.ks e) dE

theorem vx_lt {a : Nat} (ha : a < P.m) : C.vx a < s.nodes.length :=
  C.iso.2.2.1 _ (by
    unfold vx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [C.iso.1]; exact ha)]
    exact List.getElem_mem _)

theorem vx_inj {a b : Nat} (ha : a < P.m) (hb : b < P.m) (h : C.vx a = C.vx b) : a = b :=
  ade_getD_inj C.iso.2.1 (by rw [C.iso.1]; exact ha) (by rw [C.iso.1]; exact hb) h

theorem sE_half {e : Nat} (he : e < P.edges.length) : (C.sE e).half = true :=
  C.half _ (C.ks_lt e he)

theorem sE_ends {e : Nat} (he : e < P.edges.length) :
    ((C.sE e).a = C.vx (pE P e).1 ∧ (C.sE e).b = C.vx (pE P e).2) ∨
    ((C.sE e).a = C.vx (pE P e).2 ∧ (C.sE e).b = C.vx (pE P e).1) := C.ks_j e he

theorem sE_inc1 {e : Nat} (he : e < P.edges.length) :
    (C.sE e).a = C.vx (pE P e).1 ∨ (C.sE e).b = C.vx (pE P e).1 := by
  rcases C.sE_ends he with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

theorem sE_inc2 {e : Nat} (he : e < P.edges.length) :
    (C.sE e).a = C.vx (pE P e).2 ∨ (C.sE e).b = C.vx (pE P e).2 := by
  rcases C.sE_ends he with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

theorem vx_ne {e : Nat} (he : e < P.edges.length) : C.vx (pE P e).1 ≠ C.vx (pE P e).2 :=
  fun h => C.ne12 e he (C.vx_inj (C.rng e he).1 (C.rng e he).2 h)

/-- The other end of pattern edge `e` at the vertex `a` (one of its ends). -/
theorem oend1 {e : Nat} (he : e < P.edges.length) :
    ade_oend (C.vx (pE P e).1) (C.sE e) = C.vx (pE P e).2 := by
  have := C.vx_ne he
  unfold ade_oend
  rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, h2]
  · rw [if_neg (by rw [h1]; exact Ne.symm this), h1]

theorem oend2 {e : Nat} (he : e < P.edges.length) :
    ade_oend (C.vx (pE P e).2) (C.sE e) = C.vx (pE P e).1 := by
  have := C.vx_ne he
  unfold ade_oend
  rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_neg (by rw [h1]; exact this), h1]
  · rw [if_pos h1, h2]

/-- **Load lower bound**: distinct pattern edges `es` at `x`. -/
theorem load_ge (x : Nat) (es : List Nat) (hnd : es.Nodup) (hlt : ∀ e ∈ es, e < P.edges.length) :
    (es.map fun e => ade_contrib s x (C.sE e)).sum ≤ load s x := by
  rw [ade_load_eq, ade_sum_eq_nsum _ dE]
  have hnd' : (es.map C.ks).Nodup := by
    exact ade_nodup_map hnd (fun e he e' he' h => C.ks_inj e (hlt e he) e' (hlt e' he') h)
  have := ade_sum_le_nsum (fun k => ade_contrib s x (s.edges.getD k dE)) s.edges.length
    (es.map C.ks) hnd' (by
      intro k hk; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk; exact C.ks_lt e (hlt e he))
  simpa [List.map_map, sE, Function.comp_def] using this

end TreeCtx

/-- **The edge correspondence** of a flavor-free tree-shaped skeleton. -/
theorem treeCtx_of {s : Skeleton} {P : Pattern} {vs : List Nat}
    (hiso : IsoTo s.nodes.length (effAdj s) P vs) (hf : ffB s = true)
    (hne : ∀ e ∈ P.edges, e.1 ≠ e.2) (hnd : (P.edges.map maxE).Nodup)
    (hrng : ∀ e ∈ P.edges, e.1 < P.m ∧ e.2 < P.m) : ∃ C : TreeCtx s P, C.vs = vs := by
  have hhalf : ∀ k < s.edges.length, (s.edges.getD k dE).half = true := by
    intro k hk
    unfold ffB allHalfB at hf
    simp only [Bool.and_eq_true, List.all_eq_true] at hf
    apply hf.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem _
  obtain ⟨hlen, hvnd, hvlt, hall, hadj⟩ := hiso
  have hex : ∀ e, ∃ k, e < P.edges.length → k < s.edges.length ∧
      ade_joins s k (vs.getD (pE P e).1 0) (vs.getD (pE P e).2 0) := by
    intro e
    by_cases he : e < P.edges.length
    · have hr := hrng _ (pE_mem he)
      have h1 : 1 ≤ P.adj (pE P e).1 (pE P e).2 := by
        unfold Pattern.adj
        have := le_lsum_map (f := fun x : Nat × Nat =>
          (if x.1 = (pE P e).1 ∧ x.2 = (pE P e).2 then 1 else 0) +
            (if x.2 = (pE P e).1 ∧ x.1 = (pE P e).2 then 1 else 0)) (pE_mem he)
        refine Nat.le_trans ?_ this
        simp
      rw [← hadj _ _ hr.1 hr.2] at h1
      obtain ⟨k, hk, h⟩ := ade_edge_of_adj (s := s) (i := vs.getD (pE P e).1 0)
        (j := vs.getD (pE P e).2 0) (by omega)
      exact ⟨k, fun _ => ⟨hk, h⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  let ks : Nat → Nat := fun e => Classical.choose (hex e)
  have hks : ∀ e < P.edges.length, ks e < s.edges.length ∧
      ade_joins s (ks e) (vs.getD (pE P e).1 0) (vs.getD (pE P e).2 0) :=
    fun e he => Classical.choose_spec (hex e) he
  refine ⟨⟨vs, ks, ⟨hlen, hvnd, hvlt, hall, hadj⟩, hhalf, fun e he => hrng _ (pE_mem he),
    fun e he => hne _ (pE_mem he), fun e he => (hks e he).1, fun e he => (hks e he).2, ?_⟩, rfl⟩
  intro e he e' he' h
  have r := hrng _ (pE_mem he); have r' := hrng _ (pE_mem he')
  have j := (hks e he).2; have j' := (hks e' he').2
  rw [h] at j
  have inj : ∀ a b, a < P.m → b < P.m → vs.getD a 0 = vs.getD b 0 → a = b :=
    fun a b ha hb hab => ade_getD_inj hvnd (by rw [hlen]; exact ha) (by rw [hlen]; exact hb) hab
  apply pE_inj hnd he he'
  unfold ade_joins at j j'
  unfold maxE
  rcases j with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases j' with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · have := inj _ _ r.1 r'.1 (a1.symm.trans a2); have := inj _ _ r.2 r'.2 (b1.symm.trans b2)
    omega
  · have := inj _ _ r.1 r'.2 (a1.symm.trans a2); have := inj _ _ r.2 r'.1 (b1.symm.trans b2)
    omega
  · have := inj _ _ r.2 r'.1 (a1.symm.trans a2); have := inj _ _ r.1 r'.2 (b1.symm.trans b2)
    omega
  · have := inj _ _ r.2 r'.2 (a1.symm.trans a2); have := inj _ _ r.1 r'.1 (b1.symm.trans b2)
    omega

/-! ## Placement -/

namespace TreeCtx
variable {s : Skeleton} {P : Pattern} (C : TreeCtx s P)

/-- The role hypotheses at both ends of every pattern edge. -/
def Roles (ρ : Nat → Role) : Prop :=
  ∀ e < P.edges.length,
    roleOf (kindAt s (C.vx (pE P e).1)) (ade_crep (C.vx (pE P e).1) (C.sE e)) = some (ρ (pE P e).1) ∧
    roleOf (kindAt s (C.vx (pE P e).2)) (ade_crep (C.vx (pE P e).2) (C.sE e)) = some (ρ (pE P e).2)

theorem crep_a {e : Nat} (he : e < P.edges.length) {a : Nat}
    (ha : (C.sE e).a = C.vx a) : ade_crep (C.vx a) (C.sE e) = (C.sE e).ra := by
  unfold ade_crep; rw [if_pos ha]

theorem crep_b {e : Nat} (he : e < P.edges.length) {a : Nat}
    (ha : (C.sE e).b = C.vx a) : ade_crep (C.vx a) (C.sE e) = (C.sE e).rb := by
  unfold ade_crep
  have hne : (C.sE e).a ≠ (C.sE e).b := by
    have := C.vx_ne he
    rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> first | exact this | exact Ne.symm this
  rw [if_neg (by rw [← ha]; exact hne)]

/-- Types alternate along pattern edges (pseudoreality of the half-hypers). -/
theorem alt {fs : List Factor} {c : List SHyper} (D : RealData s fs c) (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) {ρ : Nat → Role} (hR : C.Roles ρ)
    (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4) {e : Nat} (he : e < P.edges.length) :
    roleSO (ρ (pE P e).1) = !roleSO (ρ (pE P e).2) := by
  obtain ⟨r1, r2⟩ := hR e he
  have hk := C.ks_lt e he
  have hh := C.sE_half he
  rcases C.sE_ends he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : kindAt s (s.edges.getD (C.ks e) dE).b ≠ .so4 := by
      show kindAt s (C.sE e).b ≠ .so4; rw [h2]; exact hso4 _ (C.rng e he).2
    rw [C.crep_a he h1] at r1; rw [C.crep_b he h2] at r2
    rw [← h1] at r1; rw [← h2] at r2
    exact (ade_edge_types D hfs hff hk hh hb r1 r2).2.2
  · have hb : kindAt s (s.edges.getD (C.ks e) dE).b ≠ .so4 := by
      show kindAt s (C.sE e).b ≠ .so4; rw [h2]; exact hso4 _ (C.rng e he).1
    rw [C.crep_b he h2] at r1; rw [C.crep_a he h1] at r2
    rw [← h2] at r1; rw [← h1] at r2
    have := (ade_edge_types D hfs hff hk hh hb r2 r1).2.2
    rw [this]; cases roleSO (ρ (pE P e).1) <;> rfl

/-- **Placement of `patQ P t d`.** -/
noncomputable def sub (t : Nat → Bool) (d : Nat → Nat) (ρ : Nat → Role) (hR : C.Roles ρ)
    (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4)
    (hsd : ∀ a < P.m, (ade_SD (ρ a)).isSome ∧ roleSO (ρ a) = t a ∧ d a ≤ roleDim (ρ a))
    (hinc : ∀ a < P.m, ∃ e < P.edges.length, (pE P e).1 = a ∨ (pE P e).2 = a)
    (hwf : (patQ P t d).WF) : AdeSub s (patQ P t d) where
  nV := P.m
  node := C.vx
  virt _ := false
  sk := C.ks
  fwd e := decide ((C.sE e).a = C.vx ((patQ P t d).eso e))
  ρ := ρ
  inc a := if h : a < P.m then Classical.choose (hinc a h) else 0
  wf := hwf
  bnd e he := by
    rw [patQ_ne] at he
    rw [patQ_eso P t d he, patQ_esp P t d he]
    have := C.rng e he
    split <;> exact ⟨by omega, by omega⟩
  vdim _ _ h := absurd h (by decide)
  node_lt v hv _ := ⟨C.vx_lt hv, hso4 v hv⟩
  sd v hv _ := by
    obtain ⟨a, b, c'⟩ := hsd v hv
    exact ⟨a, b, c'⟩
  sk_lt e he _ := by
    rw [patQ_ne] at he
    refine ⟨C.ks_lt e he, C.sE_half he, ?_⟩
    obtain ⟨r1, r2⟩ := hR e he
    show EdgeOK s (C.sE e) _ _ _ _ _
    rw [patQ_eso P t d he, patQ_esp P t d he]
    have key : ∀ x y, (x = (pE P e).1 ∧ y = (pE P e).2) ∨ (x = (pE P e).2 ∧ y = (pE P e).1) →
        EdgeOK s (C.sE e) (decide ((C.sE e).a = C.vx x)) (C.vx x) (C.vx y) (ρ x) (ρ y) := by
      intro x y hxy
      have rx : roleOf (kindAt s (C.vx x)) (ade_crep (C.vx x) (C.sE e)) = some (ρ x) := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact r1
        · exact r2
      have ry : roleOf (kindAt s (C.vx y)) (ade_crep (C.vx y) (C.sE e)) = some (ρ y) := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact r2
        · exact r1
      have hends : ((C.sE e).a = C.vx x ∧ (C.sE e).b = C.vx y) ∨
          ((C.sE e).a = C.vx y ∧ (C.sE e).b = C.vx x) := by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact C.sE_ends he
        · rcases C.sE_ends he with h | h
          · exact Or.inr h
          · exact Or.inl h
      unfold EdgeOK
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos (by simpa using h1)]
        rw [C.crep_a he h1] at rx; rw [C.crep_b he h2] at ry
        exact ⟨h1, h2, by rw [h1]; exact rx, by rw [h2]; exact ry⟩
      · have hxy' : C.vx x ≠ C.vx y := by
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact C.vx_ne he
          · exact Ne.symm (C.vx_ne he)
        rw [if_neg (by simp only [decide_eq_true_eq]; rw [h1]; exact Ne.symm hxy')]
        rw [C.crep_b he h2] at rx; rw [C.crep_a he h1] at ry
        exact ⟨h2, h1, by rw [h2]; exact rx, by rw [h1]; exact ry⟩
    split
    · exact key _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact key _ _ (Or.inr ⟨rfl, rfl⟩)
  sk_inj e he e' he' _ _ h := by
    rw [patQ_ne] at he he'
    exact C.ks_inj e he e' he' h
  leaf_inj _ _ _ _ h := absurd h (by decide)
  inc_ok v hv _ := by
    simp only [dif_pos hv]
    obtain ⟨he, hor⟩ := Classical.choose_spec (hinc v hv)
    refine ⟨by rw [patQ_ne]; exact he, trivial, ?_⟩
    rw [patQ_eso P t d he, patQ_esp P t d he]
    split <;> rcases hor with h | h <;> simp [h]

/-- **A witness of `patQ P t d` is a Higgs witness** of every `D4Uniform` realisation. -/
theorem witness {fs : List Factor} {c : List SHyper} (D : RealData s fs c)
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (t : Nat → Bool) (d : Nat → Nat) (ρ : Nat → Role) (hR : C.Roles ρ)
    (hso4 : ∀ a < P.m, kindAt s (C.vx a) ≠ .so4)
    (hsd : ∀ a < P.m, (ade_SD (ρ a)).isSome ∧ roleSO (ρ a) = t a ∧ d a ≤ roleDim (ρ a))
    (hinc : ∀ a < P.m, ∃ e < P.edges.length, (pE P e).1 = a ∨ (pE P e).2 = a)
    (hev : ∀ v, t v = false → d v % 2 = 0) (W : Witness GI (patQ P t d)) :
    HasHiggsWitness fs c := by
  have hwf : (patQ P t d).WF := patQ_wf P t d (fun e he => by
    have h := C.alt D hfs hff hR hso4 he
    rw [← (hsd _ (C.rng e he).1).2.1, ← (hsd _ (C.rng e he).2).2.1, h]
    cases roleSO (ρ (pE P e).2) <;> simp) hev
  exact (C.sub t d ρ hR hso4 hsd hinc hwf).witness_noleaf D hfs hff hU (fun _ _ => rfl) W

end TreeCtx

end N2.HU
