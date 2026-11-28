import N2Classification.Higgsless.Converse.Place4
import N2Classification.Higgsless.Upper.Paper
import N2Classification.Higgsless.Cover.FbSpinC
import N2Classification.Catalogue.CycBridge

/-!
# (v): the `D_n` contents in a uniform frame have no Higgs witness (`cv_Dn_noWitness`)

The quiver `cvQD k` (`Converse/Main.lean`) placed on the skeleton `skDn k` (`Upper/Paper.lean`),
for every `k ≥ 2`: quiver nodes `0, 1` are the two `SO(2k+2)` leaves (skeleton nodes `1, 2`),
node `2` the centre `USp(4k)` (skeleton node `0`), nodes `v ≥ 3` the chain (skeleton node `v`);
quiver edge `e` is skeleton edge `e`; the last edge is the `SO(4)` edge.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-! ## The skeleton `skDn k` -/

theorem cvDn_nlen (k : Nat) (hk : 1 ≤ k) : (skDn k).nodes.length = 2 * k + 2 := by
  simp [skDn, dnChainNodes]; omega
theorem cvDn_elen (k : Nat) (hk : 1 ≤ k) : (skDn k).edges.length = 2 * k + 1 := by
  simp [skDn, dnChainEdges]; omega

theorem cvDn_nodeC (k u : Nat) (hu : u < 2 * k - 1) :
    (skDn k).nodes.getD (3 + u) dfltNode =
      if u % 2 = 0 then soN (4 * k - 2 * u) else spN (4 * k - 2 * u - 2) := by
  show ([spN (4 * k), soN (2 * k + 2), soN (2 * k + 2)] ++ dnChainNodes k).getD (3 + u) dfltNode = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3 + u - (0 + 1 + 1 + 1) = u by omega]
  unfold dnChainNodes
  rw [List.getElem?_map, List.getElem?_range hu]; rfl

theorem cvDn_edgeC (k u : Nat) (hu : u < 2 * k - 1) :
    (skDn k).edges.getD (2 + u) dE =
      if u % 2 = 0 then bfe (4 * k - 2 * u) (3 + u) (if u = 0 then 0 else 2 + u)
      else bfe (4 * k - 2 * u + 2) (2 + u) (3 + u) := by
  show ([bfe (2 * k + 2) 1 0, bfe (2 * k + 2) 2 0] ++ dnChainEdges k).getD (2 + u) dE = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [show 2 + u - (0 + 1 + 1) = u by omega]
  unfold dnChainEdges
  rw [List.getElem?_map, List.getElem?_range hu]; rfl

theorem cvDn_soK_ne {N : Nat} (h : N ≠ 4) : soK N ≠ .so4 := by
  unfold soK; rw [if_neg h]; split <;> simp

theorem cvDn_soRole {N : Nat} (h4 : N ≠ 4) (he : N % 2 = 0) :
    roleOf (soK N) (soR N) = some (.soV N) := by
  unfold soK soR
  rw [if_neg h4]
  by_cases h6 : N = 6
  · subst h6; rfl
  · rw [if_neg h6, if_neg h6, cyc_roleOf_DV]
    congr 2; omega

theorem cvDn_bfe {N i j : Nat} (h : N ≠ 4) : bfe N i j = ⟨i, j, soR N, .F, true⟩ := by
  unfold bfe; rw [if_neg h]

/-! ## The quiver `cvQD k` -/

theorem cvQD_ne (k : Nat) : (cvQD k).ne = 2 * k + 1 := by
  unfold OSQ.ne; simp only [cvQD]; rw [dEdges_length]

theorem cvQD_eso (k e : Nat) (he : e < 2 * k + 1) : (cvQD k).eso e = (dEdge e).1 := by
  unfold OSQ.eso; simp only [cvQD]; rw [dEdges_getD _ e he]
theorem cvQD_esp (k e : Nat) (he : e < 2 * k + 1) : (cvQD k).esp e = (dEdge e).2 := by
  unfold OSQ.esp; simp only [cvQD]; rw [dEdges_getD _ e he]

/-- The ends of the quiver edges: `e = 0, 1`: `(e, 2)`; `e ≥ 2` even: `(e + 1, e)`; odd:
`(e, e + 1)`. -/
theorem cvQD_ends (k e : Nat) (he : e < 2 * k + 1) :
    ((cvQD k).eso e, (cvQD k).esp e) =
      if e < 2 then (e, 2) else if e % 2 = 0 then (e + 1, e) else (e, e + 1) := by
  rw [cvQD_eso k e he, cvQD_esp k e he]
  unfold dEdge
  by_cases h0 : e = 0
  · subst h0; rfl
  · by_cases h1 : e = 1
    · subst h1; rfl
    · have h2' : ¬ e < 2 := by omega
      by_cases h2 : e % 2 = 0
      · have h3 : (e - 1) % 2 = 1 := by omega
        simp [h0, h1, h2', h2, h3]
      · have h3 : ¬ (e - 1) % 2 = 1 := by omega
        simp [h0, h1, h2', h2, h3]

/-! ## The placement -/

/-- Skeleton node of a quiver node. -/
def cvDnτ (v : Nat) : Nat := if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 0 else v
/-- Role of a quiver node. -/
def cvDnρ (k v : Nat) : Role :=
  if v < 2 then .soV (2 * k + 2) else if v % 2 = 1 then .soV (4 * k - 2 * (v - 3))
  else .uspF (2 * k - (v - 2))

theorem cvDn_kind01 (k v : Nat) (hv : v < 2) : kindAt (skDn k) (cvDnτ v) = soK (2 * k + 2) := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> rfl

theorem cvDn_kind2 (k : Nat) : kindAt (skDn k) 0 = .fac (.C (2 * k)) := by
  show Kind.fac (.C (4 * k / 2)) = _
  congr 2; omega

theorem cvDn_kindC (k v : Nat) (h3 : 3 ≤ v) (hv : v ≤ 2 * k + 1) :
    kindAt (skDn k) v = if v % 2 = 1 then soK (4 * k - 2 * (v - 3))
      else .fac (.C (2 * k - (v - 2))) := by
  obtain ⟨u, rfl⟩ : ∃ u, v = 3 + u := ⟨v - 3, by omega⟩
  unfold kindAt
  rw [show (⟨.so4, 0, 0⟩ : Node) = dfltNode from rfl, cvDn_nodeC k u (by omega)]
  by_cases hu : u % 2 = 0
  · rw [if_pos hu, if_pos (by omega), show 3 + u - 3 = u by omega]; rfl
  · rw [if_neg hu, if_neg (by omega)]
    show Kind.fac (.C ((4 * k - 2 * u - 2) / 2)) = _
    congr 2; omega

theorem cvDnρ_sd (k v : Nat) :
    cov_roleSD (cvDnρ k v) = some ((cvQD k).so v, (cvQD k).dim v) := by
  unfold cvDnρ
  simp only [cvQD]
  by_cases h2 : v < 2
  · rw [if_pos h2, if_pos h2, if_pos h2]; rfl
  · rw [if_neg h2, if_neg h2, if_neg h2]
    by_cases h1 : v % 2 = 1
    · rw [if_pos h1, show decide ((v - 1) % 2 = 0) = true from decide_eq_true (by omega)]
      show some (true, 4 * k - 2 * (v - 3)) = _
      congr 2; omega
    · rw [if_neg h1, show decide ((v - 1) % 2 = 0) = false from decide_eq_false (by omega)]
      show some (false, 2 * (2 * k - (v - 2))) = _
      congr 2; omega

/-- **The skeleton edge of the quiver edge `e < 2k`** (an ordinary edge). -/
theorem cvDn_edge_data (k : Nat) (hk : 2 ≤ k) (e : Nat) (he : e < 2 * k) :
    ((skDn k).edges.getD e dE).half = true ∧
    ((skDn k).edges.getD e dE).a = cvDnτ ((cvQD k).eso e) ∧
    ((skDn k).edges.getD e dE).b = cvDnτ ((cvQD k).esp e) ∧
    roleOf (kindAt (skDn k) ((skDn k).edges.getD e dE).a) ((skDn k).edges.getD e dE).ra =
      some (cvDnρ k ((cvQD k).eso e)) ∧
    roleOf (kindAt (skDn k) ((skDn k).edges.getD e dE).b) ((skDn k).edges.getD e dE).rb =
      some (cvDnρ k ((cvQD k).esp e)) := by
  have hends := cvQD_ends k e (by omega)
  have hN : 2 * k + 2 ≠ 4 := by omega
  by_cases h2 : e < 2
  · rw [if_pos h2] at hends
    obtain ⟨h1, h1'⟩ := Prod.mk.inj hends
    rw [h1, h1']
    have hE : (skDn k).edges.getD e dE = ⟨e + 1, 0, soR (2 * k + 2), .F, true⟩ := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · show bfe (2 * k + 2) 1 0 = _; rw [cvDn_bfe hN]
      · show bfe (2 * k + 2) 2 0 = _; rw [cvDn_bfe hN]
    rw [hE]
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> rfl
    · show roleOf (kindAt (skDn k) (e + 1)) (soR (2 * k + 2)) = _
      have : e + 1 = cvDnτ e := by
        rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> rfl
      rw [this, cvDn_kind01 k e h2, cvDn_soRole hN (by omega)]
      unfold cvDnρ; rw [if_pos h2]
    · show roleOf (kindAt (skDn k) 0) .F = _
      rw [cvDn_kind2, fb_roleOf_CF]
      unfold cvDnρ; simp
  · rw [if_neg h2] at hends
    obtain ⟨u, rfl⟩ : ∃ u, e = 2 + u := ⟨e - 2, by omega⟩
    have hE := cvDn_edgeC k u (by omega)
    by_cases hu : u % 2 = 0
    · rw [if_pos (by omega)] at hends
      obtain ⟨h1, h1'⟩ := Prod.mk.inj hends
      rw [h1, h1']
      have hN' : 4 * k - 2 * u ≠ 4 := by omega
      rw [if_pos hu, cvDn_bfe hN'] at hE
      rw [hE]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · show 3 + u = cvDnτ (2 + u + 1)
        unfold cvDnτ; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · show (if u = 0 then 0 else 2 + u) = cvDnτ (2 + u)
        unfold cvDnτ
        by_cases h0 : u = 0
        · subst h0; rfl
        · rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · show roleOf (kindAt (skDn k) (3 + u)) (soR (4 * k - 2 * u)) = _
        rw [cvDn_kindC k (3 + u) (by omega) (by omega), if_pos (by omega),
          show 3 + u - 3 = u by omega, cvDn_soRole hN' (by omega)]
        unfold cvDnρ
        rw [if_neg (by omega), if_pos (by omega)]
        congr 2; omega
      · show roleOf (kindAt (skDn k) (if u = 0 then 0 else 2 + u)) .F = _
        by_cases h0 : u = 0
        · subst h0
          rw [if_pos rfl, cvDn_kind2, fb_roleOf_CF]
          unfold cvDnρ; simp
        · rw [if_neg h0, cvDn_kindC k (2 + u) (by omega) (by omega), if_neg (by omega),
            fb_roleOf_CF]
          unfold cvDnρ
          rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega)] at hends
      obtain ⟨h1, h1'⟩ := Prod.mk.inj hends
      rw [h1, h1']
      have hN' : 4 * k - 2 * u + 2 ≠ 4 := by omega
      rw [if_neg hu, cvDn_bfe hN'] at hE
      rw [hE]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · show 2 + u = cvDnτ (2 + u)
        unfold cvDnτ; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · show 3 + u = cvDnτ (2 + u + 1)
        unfold cvDnτ; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · show roleOf (kindAt (skDn k) (2 + u)) (soR (4 * k - 2 * u + 2)) = _
        rw [cvDn_kindC k (2 + u) (by omega) (by omega), if_pos (by omega),
          show 4 * k - 2 * (2 + u - 3) = 4 * k - 2 * u + 2 by omega, cvDn_soRole hN' (by omega)]
        unfold cvDnρ
        rw [if_neg (by omega), if_pos (by omega)]
        congr 2; omega
      · show roleOf (kindAt (skDn k) (3 + u)) .F = _
        rw [cvDn_kindC k (3 + u) (by omega) (by omega), if_neg (by omega), fb_roleOf_CF]
        unfold cvDnρ
        rw [if_neg (by omega), if_neg (by omega)]
        congr 2; omega

theorem cvDn_orth (k v : Nat) : trk_orth (cvDnρ k v) = cvDnρ k v := by
  unfold cvDnρ; split
  · rfl
  · split <;> rfl

theorem cvDn_take_ne (k : Nat) : ((cvQD k).take (2 * k)).ne = 2 * k :=
  OSQ.take_ne (by rw [cvQD_ne]; omega)

/-- The ends of an ordinary edge. -/
theorem cvDn_ends_lt (k e : Nat) (he : e < 2 * k) :
    (cvQD k).eso e < 2 * k + 1 ∧ (cvQD k).esp e < 2 * k + 1 := by
  have hends := cvQD_ends k e (by omega)
  by_cases h2 : e < 2
  · rw [if_pos h2] at hends
    obtain ⟨a, b⟩ := Prod.mk.inj hends
    rw [a, b]; omega
  · rw [if_neg h2] at hends
    by_cases h : e % 2 = 0
    · rw [if_pos h] at hends
      obtain ⟨a, b⟩ := Prod.mk.inj hends
      rw [a, b]; omega
    · rw [if_neg h] at hends
      obtain ⟨a, b⟩ := Prod.mk.inj hends
      rw [a, b]; omega

/-- **The ordinary part of the placement** (all edges but the last). -/
def cvDnP (k : Nat) (hk : 2 ≤ k) : LPat (skDn k) ((cvQD k).take (2 * k)) where
  nV := 2 * k + 1
  τ := cvDnτ
  virt _ := false
  σ e := e
  fwd _ := true
  ρ := cvDnρ k
  rep v := if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 0 else v - 1
  wf := ⟨fun e he => by
      have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
      rw [OSQ.take_eso he', OSQ.take_esp he']
      exact (cvQD_wf k).edge_types e (by rw [cvQD_ne]; omega),
    (cvQD_wf k).usp_even⟩
  bnd e he := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    rw [OSQ.take_eso he', OSQ.take_esp he']
    exact cvDn_ends_lt k e he'
  vdim v hv h := by cases h
  nlt v hv _ := by
    rw [cvDn_nlen k (by omega)]; unfold cvDnτ; (repeat' split) <;> omega
  kind v hv _ := by
    by_cases h2 : v < 2
    · rw [cvDn_kind01 k v h2]; exact cvDn_soK_ne (by omega)
    · by_cases h3 : v = 2
      · subst h3
        show kindAt (skDn k) 0 ≠ _
        rw [cvDn_kind2]; simp
      · have hτ : cvDnτ v = v := by
          unfold cvDnτ; rw [if_neg (by omega), if_neg (by omega), if_neg h3]
        rw [hτ, cvDn_kindC k v (by omega) (by omega)]
        split
        · exact cvDn_soK_ne (by omega)
        · simp
  sd v hv _ := cvDnρ_sd k v
  elt e he _ := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    rw [cvDn_elen k (by omega)]; omega
  eh e he _ := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    exact (cvDn_edge_data k hk e he').1
  ea e he _ := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    rw [if_pos rfl, OSQ.take_eso he']
    exact (cvDn_edge_data k hk e he').2.1
  eb e he _ := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    rw [if_pos rfl, OSQ.take_esp he']
    exact (cvDn_edge_data k hk e he').2.2.1
  ra e he _ := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    rw [if_pos rfl, OSQ.take_eso he']
    exact ⟨_, (cvDn_edge_data k hk e he').2.2.2.1, cvDn_orth k _⟩
  rb e he _ := by
    have he' : e < 2 * k := by rw [cvDn_take_ne] at he; exact he
    rw [if_pos rfl, OSQ.take_esp he']
    exact ⟨_, (cvDn_edge_data k hk e he').2.2.2.2, cvDn_orth k _⟩
  inj e he e' he' _ _ h := h
  leaf e he h := by cases h
  leaf_inj e he e' he' h := by cases h
  rep_lt v hv _ := by
    have hv' : v < 2 * k + 1 := hv
    rw [cvDn_take_ne]
    by_cases h0 : v = 0
    · subst h0
      refine ⟨by show 0 < 2 * k; omega, rfl, Or.inl ?_⟩
      show ((cvQD k).take (2 * k)).eso 0 = 0
      rw [OSQ.take_eso (by omega), cvQD_eso k 0 (by omega)]; rfl
    · by_cases h1 : v = 1
      · subst h1
        refine ⟨by show 1 < 2 * k; omega, rfl, Or.inl ?_⟩
        show ((cvQD k).take (2 * k)).eso 1 = 1
        rw [OSQ.take_eso (by omega), cvQD_eso k 1 (by omega)]; rfl
      · by_cases h2 : v = 2
        · subst h2
          refine ⟨by show 0 < 2 * k; omega, rfl, Or.inr ?_⟩
          show ((cvQD k).take (2 * k)).esp 0 = 2
          rw [OSQ.take_esp (by omega), cvQD_esp k 0 (by omega)]; rfl
        · have hrep : (if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 0 else v - 1) =
              v - 1 := by rw [if_neg h0, if_neg h1, if_neg h2]
          rw [hrep]
          refine ⟨by omega, rfl, ?_⟩
          have hends := cvQD_ends k (v - 1) (by omega)
          rw [if_neg (by omega)] at hends
          rw [OSQ.take_eso (by omega), OSQ.take_esp (by omega)]
          by_cases h : (v - 1) % 2 = 0
          · rw [if_pos h] at hends
            obtain ⟨a, b⟩ := Prod.mk.inj hends
            left; rw [a]; omega
          · rw [if_neg h] at hends
            obtain ⟨a, b⟩ := Prod.mk.inj hends
            right; rw [b]; omega

/-- The last quiver edge `2k` joins the `SO(4)` node `2k + 1` to the `USp(4)` node `2k`. -/
theorem cvDn_last (k : Nat) (hk : 2 ≤ k) :
    (cvQD k).eso (2 * k) = 2 * k + 1 ∧ (cvQD k).esp (2 * k) = 2 * k := by
  have hends := cvQD_ends k (2 * k) (by omega)
  rw [if_neg (by omega), if_pos (by omega)] at hends
  exact Prod.mk.inj hends

theorem cvDn_lastE (k : Nat) (hk : 2 ≤ k) :
    (skDn k).edges.getD (2 * k) dE = ⟨2 * k, 2 * k + 1, .F, .V, true⟩ := by
  have h := cvDn_edgeC k (2 * k - 2) (by omega)
  rw [show 2 + (2 * k - 2) = 2 * k by omega, if_pos (by omega),
    show 4 * k - 2 * (2 * k - 2) = 4 by omega, if_neg (by omega),
    show 3 + (2 * k - 2) = 2 * k + 1 by omega] at h
  rw [h]; rfl

/-- **The placement of `cvQD k` on `skDn k`**, `k ≥ 2`. -/
def cvDnL (k : Nat) (hk : 2 ≤ k) : LPat4 (skDn k) (cvQD k) where
  n₀ := 2 * k
  P := cvDnP k hk
  nV := 2 * k + 2
  isF _ := false
  τ4 v := v
  σ4 e := e
  rep4 _ := 0
  wf := cvQD_wf k
  n₀_le := by rw [cvQD_ne]; omega
  nV_le := by show 2 * k + 1 ≤ 2 * k + 2; omega
  e_so e he h0 := by
    rw [cvQD_ne] at he
    have : e = 2 * k := by omega
    subst this
    rw [(cvDn_last k hk).1]
    exact ⟨by show 2 * k + 1 ≤ 2 * k + 1; omega, by omega, rfl⟩
  e_sp e he h0 := by
    rw [cvQD_ne] at he
    have : e = 2 * k := by omega
    subst this
    rw [(cvDn_last k hk).2]
    refine ⟨by omega, fun _ => ⟨rfl, ?_⟩, fun h => ?_⟩
    · show cvDnρ k (2 * k) = .uspF 2
      unfold cvDnρ
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1; omega
    · have h' : 2 * k + 1 ≤ 2 * k := h
      omega
  e_sk e he h0 := by
    rw [cvQD_ne] at he
    have : e = 2 * k := by omega
    subst this
    rw [cvDn_lastE k hk, (cvDn_last k hk).1, (cvDn_last k hk).2, cvDn_elen k (by omega)]
    refine ⟨by omega, rfl, rfl, ?_⟩
    have hlt : 2 * k < (cvDnP k hk).nV := by show 2 * k < 2 * k + 1; omega
    rw [if_pos hlt]
    show 2 * k = cvDnτ (2 * k)
    unfold cvDnτ; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  σ4_inj e he e' he' _ _ h := h
  n_4 v hv h0 _ := by
    have h0' : 2 * k + 1 ≤ v := h0
    have : v = 2 * k + 1 := by omega
    subst this
    refine ⟨by rw [cvDn_nlen k (by omega)]; omega, ?_⟩
    rw [cvDn_kindC k (2 * k + 1) (by omega) (by omega), if_pos (by omega),
      show 4 * k - 2 * (2 * k + 1 - 3) = 4 by omega]
    rfl
  n_F v hv h0 h := by cases h
  n_sd v hv h0 := by
    have h0' : 2 * k + 1 ≤ v := h0
    have : v = 2 * k + 1 := by omega
    subst this
    simp only [cvQD]
    rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨by simp, by omega⟩

theorem cvDn_budget_soK {N : Nat} (h4 : 4 ≤ N) (he : N % 2 = 0) : 0 < budget (soK N) := by
  unfold soK
  by_cases a : N = 4
  · rw [if_pos a]; decide
  · rw [if_neg a]
    by_cases b : N = 6
    · rw [if_pos b]; decide
    · rw [if_neg b]; show 0 < 4 * (2 * (N / 2)) - 8; omega

/-- **(v) The `D_n` quiver theories in a uniform frame have no Higgs witness** (`k ≥ 2`, i.e.
`USp(4k)` centre with `4k ≥ 8`), assuming the classical input `CvClassical4`. -/
theorem cv_Dn_noWitness {k : Nat} (hk : 2 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes (skDn k) fs c) (hF : CvClassical4) : ¬ HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  refine (cvDnL k hk).cv_noWitness D hD hfs hv hc hff
    ((cvDnP k hk).uni_of_D4Uniform D hfs hU) (fun _ _ => rfl) ?_ ?_ ?_ ?_ (4 * (2 * k) + 2)
    (fun Q hQ => cvD_paths (cvQD_isD k (by omega)) (cvQD_wf k) Q hQ
      (fun x hx => cvc_gi_two (by grind))) hF
  · intro v hv1 v' hv2 h
    have hv1' : v < 2 * k + 2 := hv1
    have hv2' : v' < 2 * k + 2 := hv2
    unfold LPat4.τ' at h
    have hn : (cvDnL k hk).P.nV = 2 * k + 1 := rfl
    have hτ4 : ∀ x, (cvDnL k hk).τ4 x = x := fun _ => rfl
    have hτ : ∀ x, (cvDnL k hk).P.τ x = cvDnτ x := fun _ => rfl
    rw [hn, hτ4, hτ4, hτ, hτ] at h
    unfold cvDnτ at h
    (repeat' split at h) <;> omega
  · intro e he
    rw [cvDn_elen k (by omega)] at he
    refine ⟨e, by rw [cvQD_ne]; exact he, ?_⟩
    split <;> rfl
  · intro i hi
    rw [cvDn_nlen k (by omega)] at hi
    by_cases h3 : i < 3
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ⟨rfl, by rw [cvDn_kind2]; show 0 < 4 * (2 * k) + 4; omega⟩
      · exact ⟨rfl, cvDn_budget_soK (by omega) (by omega)⟩
      · exact ⟨rfl, cvDn_budget_soK (by omega) (by omega)⟩
    · obtain ⟨u, rfl⟩ : ∃ u, i = 3 + u := ⟨i - 3, by omega⟩
      have hn := cvDn_nodeC k u (by omega)
      have hkd := cvDn_kindC k (3 + u) (by omega) (by omega)
      rw [hn, hkd]
      by_cases hu : u % 2 = 0
      · rw [if_pos hu, if_pos (by omega)]
        exact ⟨rfl, cvDn_budget_soK (by omega) (by omega)⟩
      · rw [if_neg hu, if_neg (by omega)]
        exact ⟨rfl, by show 0 < 4 * (2 * k - (3 + u - 2)) + 4; omega⟩
  · intro v hv'
    have hv1 : v < 2 * k + 1 := hv'
    show (∃ N, cvDnρ k v = .soV N) ∨ ∃ m, 2 ≤ m ∧ cvDnρ k v = .uspF m
    unfold cvDnρ
    by_cases h2 : v < 2
    · rw [if_pos h2]; exact Or.inl ⟨_, rfl⟩
    · rw [if_neg h2]
      by_cases h1 : v % 2 = 1
      · rw [if_pos h1]; exact Or.inl ⟨_, rfl⟩
      · rw [if_neg h1]; exact Or.inr ⟨_, by omega, rfl⟩

/-! ## `k = 1`: `USp(4)[SO(4)³]` -/

/-- The empty ordinary part. -/
def cvD1P : LPat (skDn 1) ((cvQD 1).take 0) where
  nV := 0
  τ _ := 0
  virt _ := false
  σ _ := 0
  fwd _ := true
  ρ _ := .g2F
  rep _ := 0
  wf := ⟨fun e he => by have : ((cvQD 1).take 0).ne = 0 := rfl; omega, (cvQD_wf 1).usp_even⟩
  bnd e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  vdim v hv := by omega
  nlt v hv := by omega
  kind v hv := by omega
  sd v hv := by omega
  elt e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  eh e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  ea e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  eb e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  ra e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  rb e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  inj e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  leaf e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  leaf_inj e he := by have : ((cvQD 1).take 0).ne = 0 := rfl; omega
  rep_lt v hv := by omega

/-- `cvQD 1` on `skDn 1 = USp(4)[SO(4)³]`: three `SO(4)` edges, the `USp(4)` as an extra node. -/
def cvD1L : LPat4 (skDn 1) (cvQD 1) where
  n₀ := 0
  P := cvD1P
  nV := 4
  isF v := v == 2
  τ4 v := ([1, 2, 0, 3] : List Nat).getD v 0
  σ4 e := e
  rep4 _ := 0
  wf := cvQD_wf 1
  n₀_le := by decide
  nV_le := by decide
  e_so := by decide
  e_sp := by decide
  e_sk := by decide
  σ4_inj := by decide
  n_4 := by decide
  n_F := by decide
  n_sd := by decide

/-- **(v) at `k = 1`**: `USp(4)[SO(4)³]` has no Higgs witness, assuming `CvClassical4`. -/
theorem cv_D1_noWitness {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes (skDn 1) fs c) (hF : CvClassical4) : ¬ HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact cvD1L.cv_noWitness D hD hfs hv hc hff (cvD1P.uni_of_D4Uniform D hfs hU)
    (fun v hv' => by have : v < 0 := hv'; omega) (by decide) (by decide) (by decide)
    (fun v hv' => by have : v < 0 := hv'; omega) (4 * 2 + 2)
    (fun Q hQ => cvD_paths (cvQD_isD 1 (by omega)) (cvQD_wf 1) Q hQ
      (fun x hx => cvc_gi_two (by grind))) hF

/-- **(v) The `D_n` quiver theories in a uniform frame have no Higgs witness**, every `k ≥ 1`. -/
theorem cv_DnAll_noWitness {k : Nat} (hk : 1 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hv : ∀ h ∈ c, Valid (gaugeOf fs) h)
    (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes (skDn k) fs c) (hF : CvClassical4) : ¬ HasHiggsWitness fs c := by
  by_cases h1 : k = 1
  · subst h1; exact cv_D1_noWitness hfs hv hc hff hU hR hF
  · exact cv_Dn_noWitness (by omega) hfs hv hc hff hU hR hF

end N2.HU
