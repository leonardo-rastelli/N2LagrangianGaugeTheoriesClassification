import N2Classification.Higgsless.DTilde.PathStruct

/-!
# Path-type mixed `SO(7)`: the embedding of `tkX` of a mixed end (`dpa_`)

The mixed ends `tkU6, tkU7` are `dpaU rA rB resA resB` (a `USp(6)` joined through `8_s` to an
`SO(7)` with two `SU(2)` leaves through `rA, rB`).  `dpa_embed`: from the local data at five
skeleton nodes (`SO(8) – USp(6) – SO(7)[SU(2), SU(2)]`) an embedding
`SkMap (tkX (dpaU …)) (dpa_norm s fl)`, the edges oriented by a rank function (`dpa_fl`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- The mixed `USp(6)` ends. -/
def dpaU (rA rB : Rep) (resA resB : Nat) : Skeleton :=
  ⟨[⟨.fac (.C 3), 6, 0⟩, ⟨.fac (.B 3), 5, 0⟩, ⟨.fac (.A 1), 2, resA⟩, ⟨.fac (.A 1), 2, resB⟩],
   [⟨0, 1, .F, .S, true⟩, ⟨1, 2, rA, .F, true⟩, ⟨1, 3, rB, .F, true⟩]⟩

theorem dpa_tkU6 : tkU6 = dpaU .S .V 0 1 := by decide
theorem dpa_tkU7 : tkU7 = dpaU .V .V 1 1 := by decide

/-- Rank of a skeleton node (`SO(8)`, `USp(6)`, `SO(7)`, the rest). -/
def dpa_rk (zn qn un : Nat) (i : Nat) : Nat :=
  if i = zn then 0 else if i = qn then 1 else if i = un then 2 else 3

/-- Edges oriented by increasing rank. -/
def dpa_fl (zn qn un : Nat) (E : Edge) : Bool := decide (dpa_rk zn qn un E.b < dpa_rk zn qn un E.a)

theorem dpa_orient {zn qn un x y : Nat} {E : Edge}
    (h : (E.a = x ∧ E.b = y) ∨ (E.a = y ∧ E.b = x)) (hr : dpa_rk zn qn un x < dpa_rk zn qn un y) :
    N2.Catalogue.imgE (fun i => i) (dpa_fl zn qn un) E = ⟨x, y, ade_crep x E, ade_crep y E, E.half⟩ := by
  have hxy : x ≠ y := fun h => by subst h; omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : dpa_fl zn qn un E = false := by unfold dpa_fl; rw [h1, h2]; simp; omega
    unfold N2.Catalogue.imgE; rw [this]
    simp only [Bool.false_eq_true, if_false, N2.Catalogue.mapE, ade_crep, h1, h2, if_true]
    rw [if_neg hxy]
  · have : dpa_fl zn qn un E = true := by unfold dpa_fl; rw [h1, h2]; simp; omega
    unfold N2.Catalogue.imgE; rw [this]
    simp only [if_true, N2.Catalogue.mapE, N2.Catalogue.flipE, ade_crep, h1, h2]
    rw [if_neg (Ne.symm hxy)]

theorem dpa_node_eq {s : Skeleton} (fl : Edge → Bool) {i : Nat} (hi : i < s.nodes.length)
    {K : Kind} {R : Nat} (hk : kindAt s i = K) (hr : (s.nodes.getD i dfltNode).residual = R) :
    (dpa_norm s fl).nodes.getD i dfltNode = ⟨K, aff_lab K, R⟩ := by
  rw [dpa_norm_node s fl hi]
  have hk' : (s.nodes.getD i dfltNode).k = K := hk
  generalize s.nodes.getD i dfltNode = n at hk' hr ⊢
  subst hk' hr; rfl

/-- **The embedding.** -/
def dpa_embed {s : Skeleton} {zn qn un an bn kz kq ka kb : Nat} {rA rB : Rep} {resA resB : Nat}
    (hn : zn < s.nodes.length ∧ qn < s.nodes.length ∧ un < s.nodes.length ∧ an < s.nodes.length ∧
      bn < s.nodes.length)
    (hd : zn ≠ qn ∧ zn ≠ un ∧ zn ≠ an ∧ zn ≠ bn ∧ qn ≠ un ∧ qn ≠ an ∧ qn ≠ bn ∧ un ≠ an ∧
      un ≠ bn ∧ an ≠ bn)
    (kZ : kindAt s zn = .fac (.D 4)) (kQ : kindAt s qn = .fac (.C 3))
    (kU : kindAt s un = .fac (.B 3)) (kA : kindAt s an = .fac (.A 1))
    (kB : kindAt s bn = .fac (.A 1))
    (rZ : (s.nodes.getD zn dfltNode).residual = 0) (rQ : (s.nodes.getD qn dfltNode).residual = 0)
    (rU : (s.nodes.getD un dfltNode).residual = 0)
    (rAn : (s.nodes.getD an dfltNode).residual = resA)
    (rBn : (s.nodes.getD bn dfltNode).residual = resB)
    (he : kz < s.edges.length ∧ kq < s.edges.length ∧ ka < s.edges.length ∧ kb < s.edges.length)
    (hed : kz ≠ kq ∧ kz ≠ ka ∧ kz ≠ kb ∧ kq ≠ ka ∧ kq ≠ kb ∧ ka ≠ kb)
    (eZ : (((s.edges.getD kz dE).a = zn ∧ (s.edges.getD kz dE).b = qn) ∨
      ((s.edges.getD kz dE).a = qn ∧ (s.edges.getD kz dE).b = zn)) ∧
      ade_crep zn (s.edges.getD kz dE) = .V ∧ ade_crep qn (s.edges.getD kz dE) = .F ∧
      (s.edges.getD kz dE).half = true)
    (eQ : (((s.edges.getD kq dE).a = qn ∧ (s.edges.getD kq dE).b = un) ∨
      ((s.edges.getD kq dE).a = un ∧ (s.edges.getD kq dE).b = qn)) ∧
      ade_crep qn (s.edges.getD kq dE) = .F ∧ ade_crep un (s.edges.getD kq dE) = .S ∧
      (s.edges.getD kq dE).half = true)
    (eA : (((s.edges.getD ka dE).a = un ∧ (s.edges.getD ka dE).b = an) ∨
      ((s.edges.getD ka dE).a = an ∧ (s.edges.getD ka dE).b = un)) ∧
      ade_crep un (s.edges.getD ka dE) = rA ∧ ade_crep an (s.edges.getD ka dE) = .F ∧
      (s.edges.getD ka dE).half = true)
    (eB : (((s.edges.getD kb dE).a = un ∧ (s.edges.getD kb dE).b = bn) ∨
      ((s.edges.getD kb dE).a = bn ∧ (s.edges.getD kb dE).b = un)) ∧
      ade_crep un (s.edges.getD kb dE) = rB ∧ ade_crep bn (s.edges.getD kb dE) = .F ∧
      (s.edges.getD kb dE).half = true) :
    SkMap (tkX (dpaU rA rB resA resB)) (dpa_norm s (dpa_fl zn qn un)) where
  ι i := [zn, qn, un, an, bn].getD i 0
  κ k := [kz, kq, ka, kb].getD k 0
  nlt i hi := by
    have : i < 5 := by simpa [tkX, dpaU] using hi
    simp only [dpa_norm, List.length_map]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      assumption
  node i hi := by
    have : i < 5 := by simpa [tkX, dpaU] using hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact dpa_node_eq _ h1 kZ rZ
    · exact dpa_node_eq _ h2 kQ rQ
    · exact dpa_node_eq _ h3 kU rU
    · exact dpa_node_eq _ h4 kA rAn
    · exact dpa_node_eq _ h5 kB rBn
  ιinj i hi j hj h := by
    have : i < 5 := by simpa [tkX, dpaU] using hi
    have : j < 5 := by simpa [tkX, dpaU] using hj
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hd
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp at h <;> first | rfl | omega
  elt k hk := by
    have : k < 4 := by simpa [tkX, dpaU] using hk
    simp only [dpa_norm, List.length_map]
    obtain ⟨h1, h2, h3, h4⟩ := he
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption
  edge k hk := by
    have : k < 4 := by simpa [tkX, dpaU] using hk
    obtain ⟨h1, h2, h3, h4⟩ := he
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hd
    have rk : ∀ i, dpa_rk zn qn un i =
        if i = zn then 0 else if i = qn then 1 else if i = un then 2 else 3 := fun _ => rfl
    have r0 : dpa_rk zn qn un zn = 0 := by rw [rk]; simp
    have r1 : dpa_rk zn qn un qn = 1 := by rw [rk]; simp [Ne.symm d1]
    have r2 : dpa_rk zn qn un un = 2 := by rw [rk]; simp [Ne.symm d2, Ne.symm d5]
    have r3 : dpa_rk zn qn un an = 3 := by rw [rk]; simp [Ne.symm d3, Ne.symm d6, Ne.symm d8]
    have r4 : dpa_rk zn qn un bn = 3 := by rw [rk]; simp [Ne.symm d4, Ne.symm d7, Ne.symm d9]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · show (dpa_norm s _).edges.getD kz dE = ⟨zn, qn, .V, .F, true⟩
      rw [dpa_norm_edge _ _ h1, dpa_orient eZ.1 (by omega), eZ.2.1, eZ.2.2.1, eZ.2.2.2]
    · show (dpa_norm s _).edges.getD kq dE = ⟨qn, un, .F, .S, true⟩
      rw [dpa_norm_edge _ _ h2, dpa_orient eQ.1 (by omega), eQ.2.1, eQ.2.2.1, eQ.2.2.2]
    · show (dpa_norm s _).edges.getD ka dE = ⟨un, an, rA, .F, true⟩
      rw [dpa_norm_edge _ _ h3, dpa_orient eA.1 (by omega), eA.2.1, eA.2.2.1, eA.2.2.2]
    · show (dpa_norm s _).edges.getD kb dE = ⟨un, bn, rB, .F, true⟩
      rw [dpa_norm_edge _ _ h4, dpa_orient eB.1 (by omega), eB.2.1, eB.2.2.1, eB.2.2.2]
  κinj k hk k' hk' h := by
    have : k < 4 := by simpa [tkX, dpaU] using hk
    have : k' < 4 := by simpa [tkX, dpaU] using hk'
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hed
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp at h <;> first | rfl | omega

end N2.HU
