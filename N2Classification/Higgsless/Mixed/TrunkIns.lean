import N2Classification.Higgsless.Mixed.SplitEx
import N2Classification.Higgsless.Mixed.Insert
import N2Classification.Higgsless.Cover.TrunkSk

/-!
# Trunk insertion for placed patterns (`th3_`)

A pattern `G` placed (`LPat`) on the short trunk `trunk ea eb 0`, with an edge `e₀` on the chain
edge `SO(8)_a – USp(6)_b`, is lifted to the pattern `insQ G e₀ N K` (`2K` new nodes
`USp(6), SO(8), …` inserted into `e₀`, `Witness/Insert.lean`) placed on `trunk ea eb (2K)`:
old nodes move by the trunk shift `th3_sh` (the `eb` part moves by `2K`), old edges by
`th3_shE`, `e₀` stays on the first chain edge and the new edges are the other chain edges.

`th3_trunk_witness`: an `ExWitness` on `G` whose walk runs along `e₀`, with standard `soV 8`
nodes, transports of the `SO(8)` edges and `Q₀ e₀` in the common equaliser of the three `8`s,
gives a Higgs witness of every realisation of `trunk ea eb L`, `L` even (`mx_selSplit` on the
lifted pattern, uniform `ExWitness` insertion `ExWitness.mx_insert`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The trunk shift -/

/-- Node shift `trunk ea eb 0 → trunk ea eb L`. -/
def th3_sh (n L i : Nat) : Nat := if i < n then i else i + L
/-- Edge shift `trunk ea eb 0 → trunk ea eb L` (the chain edge `m` stays). -/
def th3_shE (m L j : Nat) : Nat := if j ≤ m then j else j + L

theorem th3_sh_inj {n L i j : Nat} (h : th3_sh n L i = th3_sh n L j) : i = j := by
  unfold th3_sh at h; split at h <;> split at h <;> omega

section Shift
variable (ea eb : Skeleton) (L : Nat)

theorem th3_sh_node (i : Nat) :
    (trunk ea eb L).nodes.getD (th3_sh ea.nodes.length L i) dfltNode =
      (trunk ea eb 0).nodes.getD i dfltNode := by
  unfold th3_sh
  split
  · rename_i h; rw [dfltNode, node_left ea eb L h, node_left ea eb 0 h]
  · rename_i h
    have e1 := node_right ea eb L (i - ea.nodes.length)
    have e2 := node_right ea eb 0 (i - ea.nodes.length)
    rw [show ea.nodes.length + L + (i - ea.nodes.length) = i + L by omega] at e1
    rw [show ea.nodes.length + 0 + (i - ea.nodes.length) = i by omega] at e2
    rw [dfltNode, e1, e2]

theorem th3_sh_kind (i : Nat) :
    kindAt (trunk ea eb L) (th3_sh ea.nodes.length L i) = kindAt (trunk ea eb 0) i := by
  rw [kindAt_eq, kindAt_eq]; rw [← dfltNode, th3_sh_node]

theorem th3_sh_lt {i : Nat} (hi : i < (trunk ea eb 0).nodes.length) :
    th3_sh ea.nodes.length L i < (trunk ea eb L).nodes.length := by
  rw [trk_nodes_len] at hi ⊢; unfold th3_sh; split <;> omega

/-- The non-chain edges of `trunk ea eb 0` reappear in `trunk ea eb L`, with shifted ends. -/
theorem th3_shE_edge (hea : ∀ e ∈ ea.edges, e.a < ea.nodes.length ∧ e.b < ea.nodes.length)
    {j : Nat} (hj : j < (trunk ea eb 0).edges.length) (hm : j ≠ ea.edges.length) :
    (trunk ea eb L).edges.getD (th3_shE ea.edges.length L j) dE =
      { (trunk ea eb 0).edges.getD j dE with
        a := th3_sh ea.nodes.length L ((trunk ea eb 0).edges.getD j dE).a,
        b := th3_sh ea.nodes.length L ((trunk ea eb 0).edges.getD j dE).b } := by
  rw [trk_edges_len] at hj
  unfold th3_shE
  by_cases hl : j < ea.edges.length
  · rw [if_pos (by omega), trk_edge_left _ _ _ hl, trk_edge_left _ _ _ hl]
    have hmem : ea.edges.getD j dE ∈ ea.edges := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem _
    obtain ⟨h1, h2⟩ := hea _ hmem
    unfold th3_sh; rw [if_pos h1, if_pos h2]
  · rw [if_neg (by omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = ea.edges.length + (0 + 1) + i := ⟨j - ea.edges.length - 1, by omega⟩
    have hi : i < eb.edges.length := by omega
    rw [show ea.edges.length + (0 + 1) + i + L = ea.edges.length + (L + 1) + i by omega,
      trk_edge_right _ _ _ hi, trk_edge_right _ _ _ hi]
    dsimp only [shiftE, th3_sh]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1 <;> omega

theorem th3_shE_lt {j : Nat} (hj : j < (trunk ea eb 0).edges.length) :
    th3_shE ea.edges.length L j < (trunk ea eb L).edges.length := by
  rw [trk_edges_len] at hj ⊢; unfold th3_shE; split <;> omega

end Shift

/-! ## The insertion conditions -/

/-- Conditions on a pattern on `trunk ea eb 0` for trunk insertion along `e₀`. -/
structure th3_TkIns {ea eb : Skeleton} {G : OSQ} (P0 : LPat (trunk ea eb 0) G) (e0 : Nat) :
    Prop where
  he0 : e0 < G.ne
  hr0 : P0.virt (G.eso e0) = false
  hσ0 : P0.σ e0 = ea.edges.length
  hf0 : P0.fwd e0 = true
  hA0 : kindAt ea 0 = .fac (.D 4)
  hn : 0 < ea.nodes.length
  hB0 : kindAt eb 0 = .fac (.C 3)
  hea : ∀ e ∈ ea.edges, e.a < ea.nodes.length ∧ e.b < ea.nodes.length
  hτ : P0.τ (G.eso e0) = 0 ∧ P0.τ (G.esp e0) = ea.nodes.length
  hρ : P0.ρ (G.eso e0) = .soV 8 ∧ P0.ρ (G.esp e0) = .uspF 3
  hd : G.dim (G.eso e0) = 8 ∧ G.dim (G.esp e0) = 6
  hso : G.so (G.eso e0) = true ∧ G.so (G.esp e0) = false

section Ins
variable {ea eb : Skeleton} {G : OSQ} {P0 : LPat (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns P0 e0) (K : Nat)

/-- The inserted pattern quiver. -/
abbrev th3_Q (P0 : LPat (trunk ea eb 0) G) (e0 K : Nat) : OSQ := insQ G e0 P0.nV K

theorem th3_hN : ∀ e < G.ne, G.eso e < P0.nV ∧ G.esp e < P0.nV := P0.bnd

theorem th3_old {e : Nat} (he : e < G.ne) (hne : e ≠ e0) :
    (th3_Q P0 e0 K).eso e = G.eso e ∧ (th3_Q P0 e0 K).esp e = G.esp e :=
  ⟨insQ_eso_old G e0 P0.nV K he, insQ_esp_old G e0 P0.nV K he hne⟩

include I in
theorem th3_e0 : (th3_Q P0 e0 K).eso e0 = G.eso e0 ∧ (th3_Q P0 e0 K).esp e0 = P0.nV :=
  ⟨insQ_eso_old G e0 P0.nV K I.he0, insQ_esp_e0 G e0 P0.nV K I.he0⟩

theorem th3_new {j : Nat} (hj : j < 2 * K) :
    (th3_Q P0 e0 K).eso (G.ne + j) = P0.nV + (if j % 2 = 0 then j + 1 else j) ∧
    (th3_Q P0 e0 K).esp (G.ne + j) = if j % 2 = 0 then P0.nV + j else
      (if j + 1 = 2 * K then G.esp e0 else P0.nV + j + 1) := by
  refine ⟨(insQ_eso_new G e0 P0.nV K hj).trans (ie_fst _ _ _ _),
    (insQ_esp_new G e0 P0.nV K hj).trans (ie_snd _ _ _ _)⟩

theorem th3_Q_ne : (th3_Q P0 e0 K).ne = G.ne + 2 * K := insQ_ne G e0 P0.nV K

theorem th3_Q_old {v : Nat} (hv : v < P0.nV) :
    (th3_Q P0 e0 K).so v = G.so v ∧ (th3_Q P0 e0 K).dim v = G.dim v :=
  ⟨insQ_so_old G e0 P0.nV K hv, insQ_dim_old G e0 P0.nV K hv⟩

include I in
theorem th3_Q_newv (i : Nat) :
    (th3_Q P0 e0 K).so (P0.nV + i) = (i % 2 == 1) ∧
    (th3_Q P0 e0 K).dim (P0.nV + i) = if i % 2 = 0 then 6 else 8 := by
  constructor
  · simp only [insQ, show ¬ (P0.nV + i < P0.nV) by omega, if_false, Nat.add_sub_cancel_left]
  · simp only [insQ, show ¬ (P0.nV + i < P0.nV) by omega, if_false, Nat.add_sub_cancel_left,
      I.hd.1, I.hd.2]

/-! ### Placement data -/

/-- Node map. -/
def th3_τ (P0 : LPat (trunk ea eb 0) G) (K v : Nat) : Nat :=
  if v < P0.nV then th3_sh ea.nodes.length (2 * K) (P0.τ v) else ea.nodes.length + (v - P0.nV)
/-- Edge map. -/
def th3_σ (P0 : LPat (trunk ea eb 0) G) (e0 K e : Nat) : Nat :=
  if e < G.ne then (if e = e0 then ea.edges.length else th3_shE ea.edges.length (2 * K) (P0.σ e))
  else ea.edges.length + (e - G.ne) + 1
def th3_fwd (P0 : LPat (trunk ea eb 0) G) (e : Nat) : Bool :=
  if e < G.ne then P0.fwd e else (e - G.ne) % 2 == 1
def th3_virt (P0 : LPat (trunk ea eb 0) G) (v : Nat) : Bool := if v < P0.nV then P0.virt v else false
def th3_ρ (P0 : LPat (trunk ea eb 0) G) (v : Nat) : Role :=
  if v < P0.nV then P0.ρ v else if (v - P0.nV) % 2 = 0 then .uspF 3 else .soV 8
def th3_rep (P0 : LPat (trunk ea eb 0) G) (e0 K v : Nat) : Nat :=
  if v < P0.nV then (if v = G.esp e0 then G.ne + 2 * K - 1 else P0.rep v) else G.ne + (v - P0.nV)

theorem th3_τ_old {v : Nat} (hv : v < P0.nV) :
    th3_τ P0 K v = th3_sh ea.nodes.length (2 * K) (P0.τ v) := by simp [th3_τ, hv]
theorem th3_τ_new (i : Nat) : th3_τ P0 K (P0.nV + i) = ea.nodes.length + i := by
  simp [th3_τ, show ¬ (P0.nV + i < P0.nV) by omega]

include I in
theorem th3_τ_e0 : th3_τ P0 K (G.eso e0) = 0 ∧ th3_τ P0 K (G.esp e0) = ea.nodes.length + 2 * K := by
  have hb := P0.bnd e0 I.he0
  rw [th3_τ_old K hb.1, th3_τ_old K hb.2, I.hτ.1, I.hτ.2]
  unfold th3_sh; rw [if_pos I.hn, if_neg (by omega)]; exact ⟨rfl, by omega⟩

include I in
/-- Every real old edge other than `e₀` is not on the chain edge. -/
theorem th3_σ_ne {e : Nat} (he : e < G.ne) (hne : e ≠ e0) (hr : P0.virt (G.eso e) = false) :
    P0.σ e ≠ ea.edges.length := by
  intro h
  exact hne (P0.inj e he e0 I.he0 hr I.hr0 (by rw [h, I.hσ0]))

include I in
/-- Ends of real edges in the skeleton (old edges other than `e₀`). -/
theorem th3_old_sk {e : Nat} (he : e < G.ne) (hne : e ≠ e0) (hr : P0.virt (G.eso e) = false) :
    (trunk ea eb (2 * K)).edges.getD (th3_σ P0 e0 K e) dE =
      { (trunk ea eb 0).edges.getD (P0.σ e) dE with
        a := th3_sh ea.nodes.length (2 * K) ((trunk ea eb 0).edges.getD (P0.σ e) dE).a,
        b := th3_sh ea.nodes.length (2 * K) ((trunk ea eb 0).edges.getD (P0.σ e) dE).b } := by
  unfold th3_σ; rw [if_pos he, if_neg hne]
  exact th3_shE_edge ea eb (2 * K) I.hea (P0.elt e he hr) (th3_σ_ne I he hne hr)

/-- The chain edge `k ≤ 2K` of `trunk ea eb (2K)`. -/
theorem th3_chain {k : Nat} (hk : k ≤ 2 * K) :
    (trunk ea eb (2 * K)).edges.getD (ea.edges.length + k) dE = chainE ea.nodes.length k :=
  trk_edge_chain ea eb (2 * K) hk

end Ins

section Pat
variable {ea eb : Skeleton} {G : OSQ} {P0 : LPat (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns P0 e0) (K : Nat)

theorem th3_edge_cases {e : Nat} (he : e < G.ne + 2 * K) :
    (e < G.ne ∧ e ≠ e0) ∨ e0 = e ∨ ∃ j < 2 * K, e = G.ne + j := by
  by_cases h : e < G.ne
  · by_cases h0 : e = e0
    · exact Or.inr (Or.inl h0.symm)
    · exact Or.inl ⟨h, h0⟩
  · exact Or.inr (Or.inr ⟨e - G.ne, by omega, by omega⟩)

theorem th3_σ_e0 (he0 : e0 < G.ne) : th3_σ P0 e0 K e0 = ea.edges.length := by
  simp [th3_σ, he0]

theorem th3_σ_new (j : Nat) : th3_σ P0 e0 K (G.ne + j) = ea.edges.length + (j + 1) := by
  simp only [th3_σ, show ¬ (G.ne + j < G.ne) by omega, if_false, Nat.add_sub_cancel_left]; omega

theorem th3_fwd_new (j : Nat) : th3_fwd P0 (G.ne + j) = (j % 2 == 1) := by
  simp [th3_fwd, show ¬ (G.ne + j < G.ne) by omega]

theorem th3_virt_new (i : Nat) : th3_virt P0 (P0.nV + i) = false := by
  simp [th3_virt, show ¬ (P0.nV + i < P0.nV) by omega]

theorem th3_ρ_new (i : Nat) :
    th3_ρ P0 (P0.nV + i) = if i % 2 = 0 then .uspF 3 else .soV 8 := by
  simp [th3_ρ, show ¬ (P0.nV + i < P0.nV) by omega]

include I in
/-- The chain edge `k + 1` carries new edge `k`; facts for the placement. -/
theorem th3_new_facts {j : Nat} (hj : j < 2 * K) :
    let E := chainE ea.nodes.length (j + 1)
    let a := if th3_fwd P0 (G.ne + j) then (th3_Q P0 e0 K).eso (G.ne + j)
      else (th3_Q P0 e0 K).esp (G.ne + j)
    let b := if th3_fwd P0 (G.ne + j) then (th3_Q P0 e0 K).esp (G.ne + j)
      else (th3_Q P0 e0 K).eso (G.ne + j)
    E.half = true ∧ E.a = th3_τ P0 K a ∧ E.b = th3_τ P0 K b ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.a) E.ra = some ρ' ∧ trk_orth ρ' = th3_ρ P0 a) ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.b) E.rb = some ρ' ∧ trk_orth ρ' = th3_ρ P0 b) ∧
    th3_virt P0 a = false ∧ th3_virt P0 b = false := by
  intro E a b
  have hB : kindAt eb 0 = kc (2 * K + 1) := by
    rw [I.hB0]; unfold kc; rw [if_neg (by omega)]
  obtain ⟨hr1, hr2⟩ := trk_chain_roles (L := 2 * K) I.hA0 I.hn hB (k := j + 1) (by omega)
  have ha : E.a = ea.nodes.length + j := by
    show (chainE _ _).a = _; rw [trk_chainE_a]; unfold cpos; rw [if_neg (by omega)]; omega
  have hb : E.b = ea.nodes.length + j + 1 := by
    show (chainE _ _).b = _; rw [trk_chainE_b]; unfold cpos; rw [if_neg (by omega)]; omega
  have hn := th3_new (P0 := P0) (e0 := e0) K hj
  have hesp := P0.bnd e0 I.he0
  by_cases hp : j % 2 = 0
  · have hf : th3_fwd P0 (G.ne + j) = false := by rw [th3_fwd_new]; simp; omega
    have ea' : a = P0.nV + j := by
      show (if th3_fwd P0 (G.ne + j) then _ else _) = _; rw [hf, hn.2, if_pos hp]; rfl
    have eb' : b = P0.nV + (j + 1) := by
      show (if th3_fwd P0 (G.ne + j) then _ else _) = _; rw [hf, hn.1, if_pos hp]; rfl
    rw [ea', eb', th3_τ_new, th3_τ_new, th3_ρ_new, th3_ρ_new, th3_virt_new, th3_virt_new,
      if_pos hp, if_neg (by omega)]
    have hj1 : ¬ (j + 1) % 2 = 0 := by omega
    rw [if_neg hj1] at hr1; rw [if_neg hj1] at hr2
    exact ⟨trk_chainE_half _ _, ha, by rw [hb]; omega, ⟨_, hr1, rfl⟩, ⟨_, hr2, rfl⟩, rfl, rfl⟩
  · have hf : th3_fwd P0 (G.ne + j) = true := by rw [th3_fwd_new]; simp; omega
    have ea' : a = P0.nV + j := by
      show (if th3_fwd P0 (G.ne + j) then _ else _) = _; rw [hf, hn.1, if_neg hp]; rfl
    have hj1 : (j + 1) % 2 = 0 := by omega
    rw [if_pos hj1] at hr1; rw [if_pos hj1] at hr2
    refine ⟨trk_chainE_half _ _, by rw [ea', th3_τ_new, ha], ?_, ⟨_, hr1, ?_⟩, ⟨_, hr2, ?_⟩,
      by rw [ea', th3_virt_new], ?_⟩
    · rw [hb]
      show _ = th3_τ P0 K (if th3_fwd P0 (G.ne + j) then _ else _)
      rw [hf, if_pos rfl, hn.2, if_neg hp]
      split
      · rename_i h; rw [(th3_τ_e0 I K).2]; omega
      · rw [show P0.nV + j + 1 = P0.nV + (j + 1) by omega, th3_τ_new]; omega
    · rw [ea', th3_ρ_new, if_neg hp]; rfl
    · show _ = th3_ρ P0 (if th3_fwd P0 (G.ne + j) then _ else _)
      rw [hf, if_pos rfl, hn.2, if_neg hp]
      split
      · simp only [th3_ρ, hesp.2, if_true, I.hρ.2]; rfl
      · rw [show P0.nV + j + 1 = P0.nV + (j + 1) by omega, th3_ρ_new, if_pos hj1]; rfl
    · show th3_virt P0 (if th3_fwd P0 (G.ne + j) then _ else _) = false
      rw [hf, if_pos rfl, hn.2, if_neg hp]
      split
      · simp only [th3_virt, hesp.2, if_true]; exact P0.esp_real I.he0
      · rw [show P0.nV + j + 1 = P0.nV + (j + 1) by omega, th3_virt_new]

include I in
theorem th3_e0_facts :
    let E := chainE ea.nodes.length 0
    E.half = true ∧ E.a = th3_τ P0 K (G.eso e0) ∧ E.b = th3_τ P0 K P0.nV ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.a) E.ra = some ρ' ∧
      trk_orth ρ' = th3_ρ P0 (G.eso e0)) ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.b) E.rb = some ρ' ∧ trk_orth ρ' = th3_ρ P0 P0.nV) := by
  intro E
  have hB : kindAt eb 0 = kc (2 * K + 1) := by
    rw [I.hB0]; unfold kc; rw [if_neg (by omega)]
  obtain ⟨hr1, hr2⟩ := trk_chain_roles (L := 2 * K) I.hA0 I.hn hB (k := 0) (by omega)
  simp only [Nat.zero_mod, if_true] at hr1 hr2
  have hb := P0.bnd e0 I.he0
  refine ⟨trk_chainE_half _ _, ?_, ?_, ⟨_, hr1, ?_⟩, ⟨_, hr2, ?_⟩⟩
  · show (chainE _ _).a = _; rw [trk_chainE_a, (th3_τ_e0 I K).1]; rfl
  · show (chainE _ _).b = _
    rw [trk_chainE_b, show P0.nV = P0.nV + 0 by rfl, th3_τ_new]; unfold cpos; simp
  · simp only [th3_ρ, hb.1, if_true, I.hρ.1]; rfl
  · rw [show P0.nV = P0.nV + 0 by rfl, th3_ρ_new]; rfl

include I in
theorem th3_old_facts {e : Nat} (he : e < G.ne) (hne : e ≠ e0) (hr : P0.virt (G.eso e) = false) :
    let E := (trunk ea eb (2 * K)).edges.getD (th3_σ P0 e0 K e) dE
    let a := if th3_fwd P0 e then (th3_Q P0 e0 K).eso e else (th3_Q P0 e0 K).esp e
    let b := if th3_fwd P0 e then (th3_Q P0 e0 K).esp e else (th3_Q P0 e0 K).eso e
    E.half = true ∧ E.a = th3_τ P0 K a ∧ E.b = th3_τ P0 K b ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.a) E.ra = some ρ' ∧ trk_orth ρ' = th3_ρ P0 a) ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.b) E.rb = some ρ' ∧ trk_orth ρ' = th3_ρ P0 b) := by
  intro E a b
  have hE := th3_old_sk I K he hne hr
  have ho := th3_old (P0 := P0) K he hne
  have hb := P0.bnd e he
  have hf : th3_fwd P0 e = P0.fwd e := by simp [th3_fwd, he]
  have ha' : a = if P0.fwd e then G.eso e else G.esp e := by
    show (if th3_fwd P0 e then _ else _) = _; rw [hf, ho.1, ho.2]
  have hb' : b = if P0.fwd e then G.esp e else G.eso e := by
    show (if th3_fwd P0 e then _ else _) = _; rw [hf, ho.1, ho.2]
  have hal : a < P0.nV := by rw [ha']; split <;> omega
  have hbl : b < P0.nV := by rw [hb']; split <;> omega
  have hτa : th3_τ P0 K a = th3_sh ea.nodes.length (2 * K) (P0.τ a) := th3_τ_old K hal
  have hτb : th3_τ P0 K b = th3_sh ea.nodes.length (2 * K) (P0.τ b) := th3_τ_old K hbl
  have hρa : th3_ρ P0 a = P0.ρ a := by simp [th3_ρ, hal]
  have hρb : th3_ρ P0 b = P0.ρ b := by simp [th3_ρ, hbl]
  have e1 := P0.ea e he hr
  have e2 := P0.eb e he hr
  rw [← ha'] at e1; rw [← hb'] at e2
  have hka : ((trunk ea eb 0).edges.getD (P0.σ e) dE).a < (trunk ea eb 0).nodes.length := by
    rw [e1]; exact P0.nlt _ hal (by rw [ha']; split; exact hr; exact P0.esp_real he)
  have hkb : ((trunk ea eb 0).edges.getD (P0.σ e) dE).b < (trunk ea eb 0).nodes.length := by
    rw [e2]; exact P0.nlt _ hbl (by rw [hb']; split; exact P0.esp_real he; exact hr)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((trunk ea eb (2 * K)).edges.getD _ dE).half = true
    rw [hE]; exact P0.eh e he hr
  · show ((trunk ea eb (2 * K)).edges.getD _ dE).a = _
    rw [hE, hτa]; show th3_sh _ _ _ = _; rw [e1]
  · show ((trunk ea eb (2 * K)).edges.getD _ dE).b = _
    rw [hE, hτb]; show th3_sh _ _ _ = _; rw [e2]
  · show ∃ ρ', roleOf (kindAt _ ((trunk ea eb (2 * K)).edges.getD _ dE).a)
      ((trunk ea eb (2 * K)).edges.getD _ dE).ra = some ρ' ∧ _
    rw [hE]
    show ∃ ρ', roleOf (kindAt _ (th3_sh _ _ _)) _ = some ρ' ∧ _
    rw [th3_sh_kind, hρa]
    obtain ⟨ρ', h1, h2⟩ := P0.ra e he hr
    rw [← ha'] at h2
    exact ⟨ρ', h1, h2⟩
  · show ∃ ρ', roleOf (kindAt _ ((trunk ea eb (2 * K)).edges.getD _ dE).b)
      ((trunk ea eb (2 * K)).edges.getD _ dE).rb = some ρ' ∧ _
    rw [hE]
    show ∃ ρ', roleOf (kindAt _ (th3_sh _ _ _)) _ = some ρ' ∧ _
    rw [th3_sh_kind, hρb]
    obtain ⟨ρ', h1, h2⟩ := P0.rb e he hr
    rw [← hb'] at h2
    exact ⟨ρ', h1, h2⟩

end Pat

section Pat2
variable {ea eb : Skeleton} {G : OSQ} {P0 : LPat (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns P0 e0) (K : Nat)

theorem th3_virt_old {v : Nat} (hv : v < P0.nV) : th3_virt P0 v = P0.virt v := by
  simp [th3_virt, hv]

theorem th3_ρ_old {v : Nat} (hv : v < P0.nV) : th3_ρ P0 v = P0.ρ v := by simp [th3_ρ, hv]

theorem th3_fwd_old {e : Nat} (he : e < G.ne) : th3_fwd P0 e = P0.fwd e := by
  simp [th3_fwd, he]

theorem th3_σ_old {e : Nat} (he : e < G.ne) (hne : e ≠ e0) :
    th3_σ P0 e0 K e = th3_shE ea.edges.length (2 * K) (P0.σ e) := by
  simp [th3_σ, he, hne]

/-- Real edges of the inserted pattern. -/
theorem th3_virt_eso {e : Nat} (he : e < G.ne + 2 * K) :
    th3_virt P0 ((th3_Q P0 e0 K).eso e) = if e < G.ne then P0.virt (G.eso e) else false := by
  by_cases hl : e < G.ne
  · rw [if_pos hl, insQ_eso_old G e0 P0.nV K hl, th3_virt_old (P0.bnd e hl).1]
  · rw [if_neg hl]
    obtain ⟨j, rfl⟩ : ∃ j, e = G.ne + j := ⟨e - G.ne, by omega⟩
    rw [(th3_new (P0 := P0) (e0 := e0) K (j := j) (by omega)).1, th3_virt_new]

include I in
theorem th3_facts {e : Nat} (he : e < G.ne + 2 * K)
    (hr : th3_virt P0 ((th3_Q P0 e0 K).eso e) = false) :
    let E := (trunk ea eb (2 * K)).edges.getD (th3_σ P0 e0 K e) dE
    let a := if th3_fwd P0 e then (th3_Q P0 e0 K).eso e else (th3_Q P0 e0 K).esp e
    let b := if th3_fwd P0 e then (th3_Q P0 e0 K).esp e else (th3_Q P0 e0 K).eso e
    E.half = true ∧ E.a = th3_τ P0 K a ∧ E.b = th3_τ P0 K b ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.a) E.ra = some ρ' ∧ trk_orth ρ' = th3_ρ P0 a) ∧
    (∃ ρ', roleOf (kindAt (trunk ea eb (2 * K)) E.b) E.rb = some ρ' ∧ trk_orth ρ' = th3_ρ P0 b) := by
  rw [th3_virt_eso (e0 := e0) K he] at hr
  rcases th3_edge_cases (e0 := e0) K he with ⟨hl, hne⟩ | rfl | ⟨j, hj, rfl⟩
  · rw [if_pos hl] at hr; exact th3_old_facts I K hl hne hr
  · intro E a b
    have hE : E = chainE ea.nodes.length 0 := by
      show (trunk ea eb (2 * K)).edges.getD _ dE = _
      rw [th3_σ_e0 K I.he0, show ea.edges.length = ea.edges.length + 0 from rfl,
        th3_chain K (Nat.zero_le _)]
    have hf : th3_fwd P0 e0 = true := by rw [th3_fwd_old I.he0, I.hf0]
    have ha : a = G.eso e0 := by
      show (if th3_fwd P0 e0 then _ else _) = _; rw [hf, if_pos rfl, (th3_e0 I K).1]
    have hb : b = P0.nV := by
      show (if th3_fwd P0 e0 then _ else _) = _; rw [hf, if_pos rfl, (th3_e0 I K).2]
    rw [hE, ha, hb]
    exact th3_e0_facts I K
  · intro E a b
    have hE : E = chainE ea.nodes.length (j + 1) := by
      show (trunk ea eb (2 * K)).edges.getD _ dE = _
      rw [th3_σ_new, th3_chain K (by omega)]
    rw [hE]
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := th3_new_facts I K hj
    exact ⟨h1, h2, h3, h4, h5⟩

theorem th3_shE_inj {m L j j' : Nat} (h : th3_shE m L j = th3_shE m L j') (hj : j ≠ m)
    (hj' : j' ≠ m) : j = j' := by
  unfold th3_shE at h; split at h <;> split at h <;> omega

include I in
theorem th3_σ_range {e : Nat} (he : e < G.ne + 2 * K)
    (hr : th3_virt P0 ((th3_Q P0 e0 K).eso e) = false) :
    (e < G.ne → e ≠ e0 → (th3_σ P0 e0 K e < ea.edges.length ∨
      ea.edges.length + 2 * K < th3_σ P0 e0 K e)) ∧
    (G.ne ≤ e → th3_σ P0 e0 K e = ea.edges.length + (e - G.ne) + 1) := by
  rw [th3_virt_eso (e0 := e0) K he] at hr
  refine ⟨fun hl hne => ?_, fun hl => ?_⟩
  · rw [if_pos hl] at hr
    rw [th3_σ_old K hl hne]
    have := th3_σ_ne I hl hne hr
    unfold th3_shE; split <;> omega
  · simp only [th3_σ, show ¬ (e < G.ne) by omega, if_false]

include I in
/-- **The inserted pattern on `trunk ea eb (2K)`.** -/
def th3_insPat (hK : 1 ≤ K) : LPat (trunk ea eb (2 * K)) (th3_Q P0 e0 K) where
  nV := P0.nV + 2 * K
  τ := th3_τ P0 K
  virt := th3_virt P0
  σ := th3_σ P0 e0 K
  fwd := th3_fwd P0
  ρ := th3_ρ P0
  rep := th3_rep P0 e0 K
  wf := insQ_wf P0.wf I.he0 P0.bnd
  bnd e he := by
    rw [th3_Q_ne] at he
    rcases th3_edge_cases (e0 := e0) K he with ⟨hl, hne⟩ | rfl | ⟨j, hj, rfl⟩
    · rw [(th3_old K hl hne).1, (th3_old K hl hne).2]; have := P0.bnd e hl; omega
    · rw [(th3_e0 I K).1, (th3_e0 I K).2]; have := P0.bnd e0 I.he0; omega
    · obtain ⟨h1, h2⟩ := th3_new (P0 := P0) (e0 := e0) K hj
      have := P0.bnd e0 I.he0
      rw [h1, h2]; constructor
      · split <;> omega
      · split
        · omega
        · split <;> omega
  vdim v hv h := by
    by_cases hl : v < P0.nV
    · rw [th3_virt_old hl] at h
      rw [(th3_Q_old K hl).1, (th3_Q_old K hl).2]; exact P0.vdim v hl h
    · obtain ⟨i, rfl⟩ : ∃ i, v = P0.nV + i := ⟨v - P0.nV, by omega⟩
      rw [th3_virt_new] at h; exact absurd h (by decide)
  nlt v hv hr := by
    by_cases hl : v < P0.nV
    · rw [th3_virt_old hl] at hr
      rw [th3_τ_old K hl]; exact th3_sh_lt ea eb (2 * K) (P0.nlt v hl hr)
    · obtain ⟨i, rfl⟩ : ∃ i, v = P0.nV + i := ⟨v - P0.nV, by omega⟩
      rw [th3_τ_new, trk_nodes_len]; omega
  kind v hv hr := by
    by_cases hl : v < P0.nV
    · rw [th3_virt_old hl] at hr
      rw [th3_τ_old K hl, th3_sh_kind]; exact P0.kind v hl hr
    · obtain ⟨i, rfl⟩ : ∃ i, v = P0.nV + i := ⟨v - P0.nV, by omega⟩
      rw [th3_τ_new, kindAt_eq, ← dfltNode]
      have hi : i < 2 * K := by omega
      rw [dfltNode, node_mid ea eb (2 * K) hi]
      split <;> decide
  sd v hv hr := by
    by_cases hl : v < P0.nV
    · rw [th3_virt_old hl] at hr
      rw [th3_ρ_old hl, (th3_Q_old K hl).1, (th3_Q_old K hl).2]; exact P0.sd v hl hr
    · obtain ⟨i, rfl⟩ : ∃ i, v = P0.nV + i := ⟨v - P0.nV, by omega⟩
      rw [th3_ρ_new, (th3_Q_newv I K i).1, (th3_Q_newv I K i).2]
      by_cases h : i % 2 = 0
      · simp [h, cov_roleSD]
      · have : i % 2 = 1 := by omega
        simp [h, this, cov_roleSD]
  elt e he hr := by
    rw [th3_Q_ne] at he
    rw [trk_edges_len]
    rcases th3_edge_cases (e0 := e0) K he with ⟨hl, hne⟩ | rfl | ⟨j, hj, rfl⟩
    · rw [th3_σ_old K hl hne]
      have := th3_shE_lt ea eb (2 * K) (P0.elt e hl (by
        rw [th3_virt_eso (e0 := e0) K (by omega), if_pos hl] at hr; exact hr))
      rw [trk_edges_len] at this; exact this
    · rw [th3_σ_e0 K I.he0]; omega
    · rw [th3_σ_new]; omega
  eh e he hr := by rw [th3_Q_ne] at he; exact (th3_facts I K he hr).1
  ea e he hr := by rw [th3_Q_ne] at he; exact (th3_facts I K he hr).2.1
  eb e he hr := by rw [th3_Q_ne] at he; exact (th3_facts I K he hr).2.2.1
  ra e he hr := by rw [th3_Q_ne] at he; exact (th3_facts I K he hr).2.2.2.1
  rb e he hr := by rw [th3_Q_ne] at he; exact (th3_facts I K he hr).2.2.2.2
  inj e he e' he' hr hr' h := by
    rw [th3_Q_ne] at he he'
    have R := th3_σ_range I K he hr
    have R' := th3_σ_range I K he' hr'
    rcases th3_edge_cases (e0 := e0) K he with ⟨hl, hne⟩ | rfl | ⟨j, hj, rfl⟩ <;>
    rcases th3_edge_cases (e0 := e0) K he' with ⟨hl', hne'⟩ | rfl | ⟨j', hj', rfl⟩
    · rw [th3_σ_old K hl hne, th3_σ_old K hl' hne'] at h
      have hr0 : P0.virt (G.eso e) = false := by
        rw [th3_virt_eso (e0 := e0) K (by omega), if_pos hl] at hr; exact hr
      have hr0' : P0.virt (G.eso e') = false := by
        rw [th3_virt_eso (e0 := e0) K (by omega), if_pos hl'] at hr'; exact hr'
      exact P0.inj e hl e' hl' hr0 hr0' (th3_shE_inj h (th3_σ_ne I hl hne hr0)
        (th3_σ_ne I hl' hne' hr0'))
    · have := R.1 hl hne; rw [h, th3_σ_e0 K I.he0] at this; omega
    · have := R.1 hl hne; rw [h, R'.2 (by omega)] at this; omega
    · have := R'.1 hl' hne'; rw [← h, th3_σ_e0 K I.he0] at this; omega
    · rfl
    · rw [th3_σ_e0 K I.he0, R'.2 (by omega)] at h; omega
    · have := R'.1 hl' hne'; rw [← h, R.2 (by omega)] at this; omega
    · rw [th3_σ_e0 K I.he0, R.2 (by omega)] at h; omega
    · rw [R.2 (by omega), R'.2 (by omega)] at h; omega
  leaf e he hv := by
    rw [th3_Q_ne] at he
    rw [th3_virt_eso (e0 := e0) K he] at hv
    have hl : e < G.ne := by
      by_cases h : e < G.ne
      · exact h
      · rw [if_neg h] at hv; exact absurd hv (by decide)
    rw [if_pos hl] at hv
    have hne : e ≠ e0 := fun h => by rw [h, I.hr0] at hv; exact absurd hv (by decide)
    rw [(th3_old K hl hne).2, th3_τ_old K (P0.bnd e hl).2, th3_ρ_old (P0.bnd e hl).2,
      th3_sh_kind, th3_sh_node]
    exact P0.leaf e hl hv
  leaf_inj e he e' he' hv hv' h := by
    rw [th3_Q_ne] at he he'
    rw [th3_virt_eso (e0 := e0) K he] at hv
    rw [th3_virt_eso (e0 := e0) K he'] at hv'
    have hl : e < G.ne := by
      by_cases h : e < G.ne
      · exact h
      · rw [if_neg h] at hv; exact absurd hv (by decide)
    have hl' : e' < G.ne := by
      by_cases h : e' < G.ne
      · exact h
      · rw [if_neg h] at hv'; exact absurd hv' (by decide)
    rw [if_pos hl] at hv; rw [if_pos hl'] at hv'
    have hne : e ≠ e0 := fun h => by rw [h, I.hr0] at hv; exact absurd hv (by decide)
    have hne' : e' ≠ e0 := fun h => by rw [h, I.hr0] at hv'; exact absurd hv' (by decide)
    rw [(th3_old K hl hne).2, (th3_old K hl' hne').2, th3_τ_old K (P0.bnd e hl).2,
      th3_τ_old K (P0.bnd e' hl').2] at h
    exact P0.leaf_inj e hl e' hl' hv hv' (th3_sh_inj h)
  rep_lt v hv hr := by
    rw [th3_Q_ne]
    by_cases hl : v < P0.nV
    · rw [th3_virt_old hl] at hr
      by_cases hb : v = G.esp e0
      · have hrep : th3_rep P0 e0 K v = G.ne + (2 * K - 1) := by
          unfold th3_rep; rw [if_pos hl, if_pos hb]; omega
        rw [hrep]
        have hn := th3_new (P0 := P0) (e0 := e0) K (j := 2 * K - 1) (by omega)
        have hp : ¬ (2 * K - 1) % 2 = 0 := by omega
        refine ⟨by omega, ?_, Or.inr ?_⟩
        · rw [hn.1, if_neg hp, th3_virt_new]
        · rw [hn.2, if_neg hp, if_pos (by omega), hb]
      · have hrep : th3_rep P0 e0 K v = P0.rep v := by simp [th3_rep, hl, hb]
        rw [hrep]
        obtain ⟨h1, h2, h3⟩ := P0.rep_lt v hl hr
        refine ⟨by omega, ?_, ?_⟩
        · rw [insQ_eso_old G e0 P0.nV K h1, th3_virt_old (P0.bnd _ h1).1]; exact h2
        · rw [insQ_eso_old G e0 P0.nV K h1]
          rcases h3 with h3 | h3
          · exact Or.inl h3
          · right
            have hne : P0.rep v ≠ e0 := fun h => hb (by rw [← h3, h])
            rw [insQ_esp_old G e0 P0.nV K h1 hne]; exact h3
    · obtain ⟨i, rfl⟩ : ∃ i, v = P0.nV + i := ⟨v - P0.nV, by omega⟩
      have hi : i < 2 * K := by omega
      have hrep : th3_rep P0 e0 K (P0.nV + i) = G.ne + i := by
        unfold th3_rep; rw [if_neg hl]; omega
      rw [hrep]
      have hn := th3_new (P0 := P0) (e0 := e0) K hi
      refine ⟨by omega, by rw [hn.1, th3_virt_new], ?_⟩
      by_cases hp : i % 2 = 0
      · right; rw [hn.2, if_pos hp]
      · left; rw [hn.1, if_neg hp]

end Pat2

/-! ## Transfer of the witness data and the assembled theorem -/

section Wit
variable {ea eb : Skeleton} {G : OSQ} {P0 : LPat (trunk ea eb 0) G} {e0 : Nat}
  (I : th3_TkIns P0 e0) (K : Nat) (hK : 1 ≤ K)

theorem th3_is8_old {v : Nat} (hv : v < P0.nV) : (th3_insPat I K hK).is8 v = P0.is8 v := by
  show (!th3_virt P0 v && decide (th3_ρ P0 v = .soV 8)) = (!P0.virt v && decide (P0.ρ v = .soV 8))
  rw [th3_virt_old hv, th3_ρ_old hv]

theorem th3_is8_new (i : Nat) : (th3_insPat I K hK).is8 (P0.nV + i) = (i % 2 == 1) := by
  show (!th3_virt P0 (P0.nV + i) && decide (th3_ρ P0 (P0.nV + i) = .soV 8)) = _
  rw [th3_virt_new, th3_ρ_new]
  by_cases h : i % 2 = 0
  · simp [h]
  · have : i % 2 = 1 := by omega
    simp [h, this]

theorem th3_sel_old {e : Nat} (he : e < G.ne) : (th3_insPat I K hK).mxSel e = P0.mxSel e := by
  show (th3_insPat I K hK).is8 ((th3_Q P0 e0 K).eso e) = P0.is8 (G.eso e)
  rw [insQ_eso_old G e0 P0.nV K he, th3_is8_old I K hK (P0.bnd e he).1]

theorem th3_sel_new {j : Nat} (hj : j < 2 * K) : (th3_insPat I K hK).mxSel (G.ne + j) = true := by
  show (th3_insPat I K hK).is8 ((th3_Q P0 e0 K).eso (G.ne + j)) = true
  rw [(th3_new (P0 := P0) (e0 := e0) K hj).1, th3_is8_new]
  split <;> simp <;> omega

theorem th3_snOK {std : Nat → Bool} {sn : SNode} (h : P0.SnOK std sn) :
    (th3_insPat I K hK).SnOK (mx_insStd std P0.nV) sn := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := h
  have hc0 := LPat.c0_mem sn hne
  have hc0l := hlt _ hc0
  refine ⟨hne, hnd, fun v hv => by have := hlt v hv; show v < P0.nV + 2 * K; omega,
    fun v hv => ?_, ?_, fun i hi => ?_⟩
  · show v ∈ sn.cs ↔ (th3_virt P0 v = false ∧ mx_insStd std P0.nV v = false ∧
      th3_τ P0 K v = th3_τ P0 K (sn.c 0))
    by_cases hl : v < P0.nV
    · rw [th3_virt_old hl, th3_τ_old K hl, th3_τ_old K hc0l, hiff v hl]
      simp only [mx_insStd, hl, if_true]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, th3_sh_inj h3⟩
    · simp only [mx_insStd, hl, if_false]
      constructor
      · intro hm; exact absurd (hlt v hm) hl
      · rintro ⟨_, h, _⟩; exact absurd h (by decide)
  · show ∀ f ∈ kindFacs (kindAt (trunk ea eb (2 * K)) (th3_τ P0 K (sn.c 0))), ng f ≤ sn.ng
    rw [th3_τ_old K hc0l, th3_sh_kind]; exact hng
  · have hci : sn.c i ∈ sn.cs := by
      show sn.cs.getD i 0 ∈ sn.cs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
    have hcl := hlt _ hci
    have hg := hgen i hi
    show match roleM (th3_ρ P0 (sn.c i)) with
      | some M => ∀ A < sn.ng, ∀ r < (th3_Q P0 e0 K).dim (sn.c i),
          ∀ t < (th3_Q P0 e0 K).dim (sn.c i), sn.gen i A r t = M.gen A r t
      | none => False
    rw [th3_ρ_old hcl, (th3_Q_old K hcl).2]
    exact hg

theorem th3_hcov {std : Nat → Bool} {sns : List SNode}
    (hcov : ∀ v < P0.nV, P0.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs) :
    ∀ v < (th3_insPat I K hK).nV, (th3_insPat I K hK).virt v = false →
      mx_insStd std P0.nV v = false → ∃ sn ∈ sns, v ∈ sn.cs := by
  intro v _ hr hs
  by_cases hl : v < P0.nV
  · simp only [mx_insStd, hl, if_true] at hs
    change th3_virt P0 v = false at hr
    rw [th3_virt_old hl] at hr
    exact hcov v hl hr hs
  · simp [mx_insStd, hl] at hs

theorem th3_h8 {std : Nat → Bool} (h8 : ∀ v < P0.nV, P0.is8 v = true → std v = true) :
    ∀ v < (th3_insPat I K hK).nV, (th3_insPat I K hK).is8 v = true →
      mx_insStd std P0.nV v = true := by
  intro v _ h
  by_cases hl : v < P0.nV
  · simp only [mx_insStd, hl, if_true]
    rw [th3_is8_old I K hK hl] at h; exact h8 v hl h
  · simp [mx_insStd, hl]

end Wit

/-- **Every even trunk with a lifted witness.**  The data live on `trunk ea eb 0`: a placed
pattern `P0` with the trunk edge `e₀`, an `ExWitness` on `G` whose walk runs along `e₀` and whose
`soV 8` nodes are standard, transports of the `SO(8)` edges, `Q₀ e₀` in the common equaliser. -/
theorem th3_trunk_witness {ea eb : Skeleton} {G : OSQ} {P0 : LPat (trunk ea eb 0) G} {e0 : Nat}
    (I : th3_TkIns P0 e0) {std : Nat → Bool} {sns : List SNode} (W : ExWitness G std sns)
    (hws : W.s = ⟨e0, true⟩) (hwss : W.ss = [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩])
    (hsn : ∀ sn ∈ sns, P0.SnOK std sn)
    (hcov : ∀ v < P0.nV, P0.virt v = false → std v = false → ∃ sn ∈ sns, v ∈ sn.cs)
    (h8 : ∀ v < P0.nV, P0.is8 v = true → std v = true)
    (T : Nat → Nat → Mat GI)
    (htr : ∀ e < G.ne, P0.mxSel e = true → ∀ l A, A < 64 →
      tr 8 (mmul 8 (ml_so8Gen l A) (soC (G.dim (G.esp e)) (T e l))) =
        tr 8 (mmul 8 (ml_so8Gen 0 A) (soC (G.dim (G.esp e)) (W.Q e))))
    (hsp : ∀ e < G.ne, P0.mxSel e = true → ∀ l, ∀ a < G.dim (G.esp e), ∀ b < G.dim (G.esp e),
      spC 8 (T e l) a b = spC 8 (W.Q e) a b)
    (hT : ∀ e < G.ne, P0.mxSel e = false → ∀ l, T e l = W.Q e)
    (hT0 : ∀ l, T e0 l = W.Q e0)
    (hY : ∀ l A, A < 64 → tr 8 (mmul 8 (ml_so8Gen l A) (soC 6 (W.Q e0))) =
      tr 8 (mmul 8 (ml_so8Gen 0 A) (soC 6 (W.Q e0))))
    {L : Nat} (hL : L % 2 = 0) {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm)
    (hff : FlavorFree fs c) (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  obtain ⟨K, rfl⟩ : ∃ K, L = 2 * K := ⟨L / 2, by omega⟩
  obtain ⟨D, hD⟩ := tk_realData hR
  have hinv0 : wtrace G W.Q ⟨e0, true⟩ [⟨e0, false⟩, ⟨e0, true⟩, ⟨e0, false⟩] ≠ 0 := by
    have := W.ne; rw [hws, hwss] at this; exact this
  cases K with
  | zero => exact P0.mx_selSplit D hfs hff hD W hsn hcov h8 T htr hsp hT I.he0 hT0 hinv0
  | succ k =>
    have hK : 1 ≤ k + 1 := by omega
    have hw : InsWalk G e0 W.s W.ss := by
      right; intro t ht; rw [hws, hwss] at ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> rfl
    have hcs : ∀ sn ∈ sns, ∀ i < sn.cs.length, sn.c i < P0.nV := by
      intro sn hm i hi
      obtain ⟨_, _, hlt, _⟩ := hsn sn hm
      exact hlt _ (by
        show sn.cs.getD i 0 ∈ sn.cs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _)
    let W' := W.mx_insert P0.wf e0 P0.nV (k + 1) I.he0 P0.bnd hK hw hcs
    let P := th3_insPat I (k + 1) hK
    have hQ' : W'.Q = insC W.Q e0 G.ne := rfl
    have hspAll : ∀ e < G.ne, ∀ l, ∀ a < G.dim (G.esp e), ∀ b < G.dim (G.esp e),
        spC 8 (T e l) a b = spC 8 (W.Q e) a b := by
      intro e he l a ha b hb
      cases hs : P0.mxSel e
      · rw [hT e he hs l]
      · exact hsp e he hs l a ha b hb
    have hsp' := mx_ins_hsp (k := k + 1) P0.wf I.he0 P0.bnd W.Q T hspAll
    refine P.mx_selSplit D hfs hff hD W' (fun sn hm => th3_snOK I (k + 1) hK (hsn sn hm))
      (th3_hcov I (k + 1) hK hcov) (th3_h8 I (k + 1) hK h8) (mx_insT T W.Q e0 G.ne) ?_
      (fun e he _ => hsp' e he) ?_ (e₀ := e0) (by rw [insQ_ne]; have := I.he0; omega) ?_ ?_
    · intro e he hs l A hA
      rw [hQ', mx_ins_dim_esp P0.wf I.he0 P0.bnd he]
      rw [insQ_ne] at he
      unfold mx_insT
      by_cases hl : e < G.ne
      · rw [if_pos hl, if_pos hl, insC_old W.Q hl]
        exact htr e hl (by rw [← th3_sel_old I (k + 1) hK hl]; exact hs) l A hA
      · rw [if_neg hl, if_neg hl, I.hd.2]
        obtain ⟨j, rfl⟩ : ∃ j, e = G.ne + j := ⟨e - G.ne, by omega⟩
        rw [insC_new (q := G) W.Q j]
        split
        · rw [soC_smul, mmul_smul_right, mmul_smul_right, QModel.tr_msmul, QModel.tr_msmul,
            hY l A hA]
        · exact hY l A hA
    · intro e he hs l
      rw [insQ_ne] at he
      have hl : e < G.ne := by
        by_cases h : e < G.ne
        · exact h
        · obtain ⟨j, rfl⟩ : ∃ j, e = G.ne + j := ⟨e - G.ne, by omega⟩
          rw [th3_sel_new I (k + 1) hK (by omega)] at hs; exact absurd hs (by decide)
      rw [th3_sel_old I (k + 1) hK hl] at hs
      unfold mx_insT; rw [if_pos hl, hQ', insC_old W.Q hl]; exact hT e hl hs l
    · intro l
      unfold mx_insT; rw [if_pos I.he0, hQ', insC_old W.Q I.he0]; exact hT0 l
    · have := W'.ne
      rw [show W'.s = W.s from rfl, show W'.ss = W.ss from rfl, hws, hwss] at this
      exact this

end N2.HU
