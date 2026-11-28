import N2Classification.Higgsless.Cover.FbG2
import N2Classification.Higgsless.Cover.FinIrrFam

/-!
# Witnesses for `ub-finA`'s family skeleta `fa_skV3`, `fa_skV4` (`fb_`)

* `fb_V3_wit`: every flavor-free `D4Uniform` realisation of `fa_skV3 k` (`k ≥ 3`, `m = 4k`,
  tail `USp(8)+½□[G₂]`) has a Higgs witness (the placed `D̃_{2k−4}`, `FbG2.lean`).
* `fb_V4_wit`: every flavor-free realisation of `fa_skV4 k b` (`k ≥ 3`, family (c)) has a Higgs
  witness (`pm_spinC (k − 2)`, `FbSpinC.lean`).

Both by explicit relabellings of the pattern into `ub-finA`'s numbering (`faDBase`, `faAtt`):
centre `0`, legs `1, 2`, the chain `3 + u` (`SO(4k − 2u)` for `u` even, `USp(4k − 2u − 2)` for `u`
odd), then the gadget from node `2k − 2`.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-! ## List lemmas -/

theorem fb_gd_app_l {α : Type} (l l' : List α) (d : α) {i : Nat} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem fb_gd_app_r {α : Type} (l l' : List α) (d : α) (i : Nat) :
    (l ++ l').getD (l.length + i) d = l'.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem fb_gd_range_map {α : Type} (n : Nat) (f : Nat → α) (d : α) {i : Nat} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## `faDBase`, `faAtt` -/

theorem fb_base_nlen (m N len : Nat) : (faDBase m N len).nodes.length = 3 + len := by
  simp [faDBase, faChN]; omega

theorem fb_base_elen (m N len : Nat) : (faDBase m N len).edges.length = 2 + len := by
  simp [faDBase, faChE]; omega

theorem fb_base_n0 (m N len : Nat) : (faDBase m N len).nodes.getD 0 dfltNode = faSp m 0 := rfl
theorem fb_base_n1 (m N len : Nat) : (faDBase m N len).nodes.getD 1 dfltNode = faSo N 0 := rfl
theorem fb_base_n2 (m N len : Nat) : (faDBase m N len).nodes.getD 2 dfltNode = faSo N 0 := rfl

theorem fb_base_nch (m N len : Nat) {u : Nat} (hu : u < len) :
    (faDBase m N len).nodes.getD (3 + u) dfltNode =
      if u % 2 = 0 then faSo (m - 2 * u) 0 else faSp (m - 2 * u - 2) 0 := by
  show ([faSp m 0, faSo N 0, faSo N 0] ++ faChN m len).getD (3 + u) dfltNode = _
  rw [show 3 + u = [faSp m 0, faSo N 0, faSo N 0].length + u from rfl, fb_gd_app_r]
  exact fb_gd_range_map _ _ _ hu

theorem fb_base_e0 (m N len : Nat) : (faDBase m N len).edges.getD 0 dE = faBf N 1 0 := rfl
theorem fb_base_e1 (m N len : Nat) : (faDBase m N len).edges.getD 1 dE = faBf N 2 0 := rfl

theorem fb_base_ech (m N len : Nat) {u : Nat} (hu : u < len) :
    (faDBase m N len).edges.getD (2 + u) dE =
      (if u % 2 = 0 then faBf (m - 2 * u) (3 + u) (if u = 0 then 0 else 3 + u - 1)
       else faBf (m - 2 * u + 2) (if u = 0 then 0 else 3 + u - 1) (3 + u)) := by
  show ([faBf N 1 0, faBf N 2 0] ++ faChE m len 3 0).getD (2 + u) dE = _
  rw [show 2 + u = [faBf N 1 0, faBf N 2 0].length + u from rfl, fb_gd_app_r]
  exact fb_gd_range_map _ _ _ hu

theorem fb_att_n_lt (s g : Skeleton) (E : Edge) {i : Nat} (h : i < s.nodes.length) :
    (faAtt s g E).nodes.getD i dfltNode = s.nodes.getD i dfltNode :=
  fb_gd_app_l _ _ _ h

theorem fb_att_n_g (s g : Skeleton) (E : Edge) (i : Nat) :
    (faAtt s g E).nodes.getD (s.nodes.length + i) dfltNode = g.nodes.getD i dfltNode :=
  fb_gd_app_r _ _ _ _

theorem fb_att_e_lt (s g : Skeleton) (E : Edge) {i : Nat} (h : i < s.edges.length) :
    (faAtt s g E).edges.getD i dE = s.edges.getD i dE :=
  fb_gd_app_l _ _ _ h

theorem fb_att_e_att (s g : Skeleton) (E : Edge) :
    (faAtt s g E).edges.getD s.edges.length dE = E := by
  show (s.edges ++ E :: _).getD (s.edges.length + 0) dE = E
  rw [fb_gd_app_r]; rfl

theorem fb_att_e_g (s g : Skeleton) (E : Edge) {i : Nat} (h : i < g.edges.length) :
    (faAtt s g E).edges.getD (s.edges.length + 1 + i) dE =
      faShE s.nodes.length (g.edges.getD i dE) := by
  show (s.edges ++ E :: g.edges.map (faShE s.nodes.length)).getD (s.edges.length + 1 + i) dE = _
  rw [Nat.add_assoc, fb_gd_app_r, Nat.add_comm 1 i]
  simp [List.getD_eq_getElem?_getD, h]

theorem fb_att_nlen (s g : Skeleton) (E : Edge) :
    (faAtt s g E).nodes.length = s.nodes.length + g.nodes.length := by simp [faAtt]

theorem fb_att_elen (s g : Skeleton) (E : Edge) :
    (faAtt s g E).edges.length = s.edges.length + 1 + g.edges.length := by simp [faAtt]; omega

/-! ## Kinds and irreps -/

theorem fb_soK_D {N : Nat} (h : 8 ≤ N) (he : N % 2 = 0) : faSoK N = .fac (.D (N / 2)) := by
  unfold faSoK
  simp [show N ≠ 3 by omega, show N ≠ 4 by omega, show N ≠ 5 by omega, show N ≠ 6 by omega,
    show N % 2 ≠ 1 by omega]

theorem fb_soR_V {N : Nat} (h : 7 ≤ N) : faSoR N = .V := by
  unfold faSoR; simp [show N ≠ 3 by omega, show N ≠ 5 by omega, show N ≠ 6 by omega]

theorem fb_faBf {N i j : Nat} (h : 7 ≤ N) : faBf N i j = ⟨i, j, .V, .F, true⟩ := by
  unfold faBf; rw [if_neg (by omega), fb_soR_V h]

/-! ## The common base of `fa_skV3`, `fa_skV4` at `k = j + 2` -/

theorem fbB_nlen (j : Nat) (hj : 1 ≤ j) : (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.length = 2 * j + 2 := by
  rw [fb_base_nlen]; omega

theorem fbB_elen (j : Nat) (hj : 1 ≤ j) : (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).edges.length = 2 * j + 1 := by
  rw [fb_base_elen]; omega

theorem fbB_node (j : Nat) (hj : 1 ≤ j) {i : Nat} (hi : i < 2 * j + 2) :
    (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.getD i dfltNode =
      if i = 0 then faSp (4 * (j + 2)) 0 else if i ≤ 2 then faSo (2 * (j + 2) + 2) 0
      else if (i - 3) % 2 = 0 then faSo (4 * (j + 2) - 2 * (i - 3)) 0
      else faSp (4 * (j + 2) - 2 * (i - 3) - 2) 0 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | h3
  · rw [fb_base_n0]; simp
  · rw [fb_base_n1]; simp
  · rw [fb_base_n2]; simp
  · obtain ⟨u, rfl⟩ : ∃ u, i = 3 + u := ⟨i - 3, by omega⟩
    rw [fb_base_nch _ _ _ (by omega)]
    simp only [show 3 + u ≠ 0 by omega, show ¬ (3 + u ≤ 2) by omega, if_false,
      show 3 + u - 3 = u by omega]

theorem fbB_edge (j : Nat) (hj : 1 ≤ j) {u : Nat} (hu : u < 2 * j - 1) :
    (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).edges.getD (2 + u) dE =
      if u % 2 = 0 then ⟨3 + u, if u = 0 then 0 else 2 + u, .V, .F, true⟩
      else ⟨2 + u, 3 + u, .V, .F, true⟩ := by
  rw [fb_base_ech _ _ _ (by omega)]
  split
  · rw [fb_faBf (by omega)]
    congr 1; split <;> omega
  · rw [fb_faBf (by omega)]
    simp only [show u ≠ 0 by omega, if_false]
    congr 1; omega

/-! ## `fa_skV4`: family (c) -/

/-- Relabelling of the pattern `pm_spinCQ j` into `fa_skV4 (j + 2) b`. -/
def fbV4τ (j v : Nat) : Nat := if v ≤ 2 then v else if v = 3 then 2 * j + 3 else 2 * j + 6 - v
def fbV4σ (j e : Nat) : Nat := if e ≤ 1 then e else if e = 2 then 2 * j + 2 else 2 * j + 4 - e

theorem fbV4τ_ge {j v : Nat} (h : 4 ≤ v) : fbV4τ j v = 2 * j + 6 - v := by
  simp [fbV4τ, show ¬ v ≤ 2 by omega, show v ≠ 3 by omega]

theorem fbV4σ_ge {j e : Nat} (h : 3 ≤ e) : fbV4σ j e = 2 * j + 4 - e := by
  simp [fbV4σ, show ¬ e ≤ 1 by omega, show e ≠ 2 by omega]

theorem fb_V4_kind (j : Nat) (hj : 1 ≤ j) (b : Bool) {v : Nat} (hv : v < 2 * j + 4) :
    kindAt (fa_skV4 (j + 2) b) (fbV4τ j v) = fbc_K j v := by
  change ((fa_skV4 (j + 2) b).nodes.getD (fbV4τ j v) dfltNode).k = _
  unfold fa_skV4
  rcases fbc_cases v with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show fbV4τ j 0 = 0 from rfl, fb_att_n_lt _ _ _ (by rw [fbB_nlen j hj]; omega),
      fbB_node j hj (by omega)]
    rw [(fbc_c0 j).1]; simp [faSp]; omega
  · rw [show fbV4τ j v = v by simp [fbV4τ, h2], fb_att_n_lt _ _ _ (by rw [fbB_nlen j hj]; omega),
      fbB_node j hj (by omega), (fbc_c12 j h1 h2).1]
    simp only [show v ≠ 0 by omega, h2, if_false, if_true, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega
  · rw [show fbV4τ j 3 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.length + 1 by rw [fbB_nlen j hj]; rfl, fb_att_n_g,
      (fbc_c3 j).1]; rfl
  · rcases (show v = 4 ∨ 5 ≤ v by omega) with rfl | h5
    · rw [show fbV4τ j 4 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.length + 0 by rw [fbB_nlen j hj]; simp [fbV4τ], fb_att_n_g,
        (fbc_cU j h1 h2).1]; rfl
    · rw [fbV4τ_ge (by omega),
        fb_att_n_lt _ _ _ (by rw [fbB_nlen j hj]; omega), fbB_node j hj (by omega),
        (fbc_cU j h1 h2).1]
      simp only [show 2 * j + 6 - v ≠ 0 by omega, show ¬ (2 * j + 6 - v ≤ 2) by omega, if_false,
        show (2 * j + 6 - v - 3) % 2 ≠ 0 by omega, faSp]
      congr 2; omega
  · rw [fbV4τ_ge (by omega),
      fb_att_n_lt _ _ _ (by rw [fbB_nlen j hj]; omega), fbB_node j hj (by omega),
      (fbc_cO j h1 h2).1]
    simp only [show 2 * j + 6 - v ≠ 0 by omega, show ¬ (2 * j + 6 - v ≤ 2) by omega, if_false,
      show (2 * j + 6 - v - 3) % 2 = 0 by omega, if_true, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega

theorem fb_V4_edge (j : Nat) (hj : 1 ≤ j) (b : Bool) {e : Nat} (he : e < (pm_spinCQ j).ne) :
    (fa_skV4 (j + 2) b).edges.getD (fbV4σ j e) dE =
      fb_edge (fbV4τ j) fbc_R ((pm_spinCQ j).edges.getD e (0, 0)) := by
  have hne := fbc_ne j
  have hEl := fbB_elen j hj
  have hNl := fbB_nlen j hj
  show _ = fb_edge (fbV4τ j) fbc_R ((pm_spinCQ j).eso e, (pm_spinCQ j).esp e)
  unfold fa_skV4
  rcases fbc_ends j he with ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ | ⟨rfl, a, b'⟩ | ⟨h3, hp, a, b'⟩ |
    ⟨h3, hp, a, b'⟩ <;> rw [a, b']
  · rw [show fbV4σ j 0 = 0 from rfl, fb_att_e_lt _ _ _ (by omega), fb_base_e0, fb_faBf (by omega)]
    rfl
  · rw [show fbV4σ j 1 = 1 from rfl, fb_att_e_lt _ _ _ (by omega), fb_base_e1, fb_faBf (by omega)]
    rfl
  · rw [show fbV4σ j 2 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).edges.length + 1 + 0 by rw [fbB_elen j hj]; rfl,
      fb_att_e_g _ _ _ (by simp)]
    simp only [fb_edge, fbV4τ, faShE, hNl]
    simp [fbc_R]; omega
  · rcases (show e = 3 ∨ 5 ≤ e by omega) with rfl | h5
    · rw [fbV4σ_ge (by omega), show 2 * j + 4 - 3 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).edges.length by
        rw [fb_base_elen]; omega, fb_att_e_att, fb_faBf (by omega)]
      simp only [fb_edge]
      rw [fbV4τ_ge (by omega), fbV4τ_ge (by omega), (fbc_cO j (v := 5) (by omega) (by omega)).2.1,
        (fbc_cU j (v := 4) (by omega) (by omega)).2.1]
      simp only [faTip, show 2 * (j + 2) - 5 ≠ 0 by omega, if_false]
      congr 1 <;> omega
    · rw [fbV4σ_ge (by omega), show 2 * j + 4 - e = 2 + (2 * j + 2 - e) by omega,
        fb_att_e_lt _ _ _ (by rw [fb_base_elen]; omega), fbB_edge j hj (by omega),
        if_neg (by omega)]
      simp only [fb_edge]
      rw [fbV4τ_ge (by omega), fbV4τ_ge (by omega), (fbc_cO j (v := e + 2) (by omega) (by omega)).2.1,
        (fbc_cU j (v := e + 1) (by omega) (by omega)).2.1]
      congr 1 <;> omega
  · rw [fbV4σ_ge (by omega), show 2 * j + 4 - e = 2 + (2 * j + 2 - e) by omega,
      fb_att_e_lt _ _ _ (by rw [fb_base_elen]; omega), fbB_edge j hj (by omega),
      if_pos (by omega)]
    simp only [fb_edge]
    rw [fbV4τ_ge (by omega), (fbc_cO j (v := e + 1) (by omega) (by omega)).2.1]
    by_cases hl : e - 3 + 1 = 2 * j
    · rw [if_pos hl, if_pos (show 2 * j + 2 - e = 0 by omega)]
      show _ = Edge.mk _ (fbV4τ j 0) _ (fbc_R 0) _
      rw [show fbV4τ j 0 = 0 from rfl, show fbc_R 0 = .F from rfl]
      congr 1; omega
    · rw [if_neg hl, if_neg (show 2 * j + 2 - e ≠ 0 by omega), fbV4τ_ge (by omega),
        (fbc_cU j (v := e + 2) (by omega) (by omega)).2.1]
      congr 1 <;> omega

theorem fb_V4_shape (j : Nat) (hj : 1 ≤ j) (b : Bool) :
    FbShape (fa_skV4 (j + 2) b) (pm_spinCQ j) (2 * j + 4) (fbc_K j) fbc_R (fbV4τ j) (fbV4σ j) where
  nlen v hv := by
    rw [fa_skV4, fb_att_nlen, fbB_nlen j hj]; simp [fbV4τ]; split <;> (try split) <;> omega
  elen e he := by
    rw [fbc_ne] at he
    rw [fa_skV4, fb_att_elen, fbB_elen j hj]; simp [fbV4σ]; split <;> (try split) <;> omega
  kind v hv := fb_V4_kind j hj b hv
  edge e he := fb_V4_edge j hj b he
  inj e he e' he' h := by
    rw [fbc_ne] at he he'
    unfold fbV4σ at h; split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

/-- **`fa_skV4 k b`, `k ≥ 3` (family (c)): Higgs witness.** -/
theorem fb_V4_wit {k : Nat} (hk : 3 ≤ k) (b : Bool) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hR : Realizes (fa_skV4 k b) fs c) :
    HasHiggsWitness fs c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  exact fb_spinC_shape j (by omega) (fb_V4_shape j (by omega) b) hfs hff hR

/-! ## `fa_skV3`: family (3) -/

/-- Relabelling of `D̃_{2j}` into `fa_skV3 (j + 2)`. -/
def fbV3nd (j v : Nat) : Nat :=
  if v = 0 then 0 else if v ≤ 2 * j then v + 2 else if v ≤ 2 * j + 2 then v - 2 * j else v
def fbV3sk (j e : Nat) : Nat := if e < 2 then e else if e = 2 then 2 * j + 2 else e - 2
def fbV3fw (j e : Nat) : Bool := if e < 2 then true else if e = 2 then false else (e - 4) % 2 == 1

theorem fbV3nd_0 (j : Nat) : fbV3nd j 0 = 0 := rfl
theorem fbV3nd_mid {j v : Nat} (h1 : 1 ≤ v) (h2 : v ≤ 2 * j) : fbV3nd j v = v + 2 := by
  unfold fbV3nd; rw [if_neg (by omega), if_pos h2]
theorem fbV3nd_leg {j v : Nat} (h1 : 2 * j < v) (h2 : v ≤ 2 * j + 2) : fbV3nd j v = v - 2 * j := by
  unfold fbV3nd; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
theorem fbV3nd_g2 (j : Nat) : fbV3nd j (2 * j + 3) = 2 * j + 3 := by
  unfold fbV3nd; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem fbV3sk_lt {j e : Nat} (h : e < 2) : fbV3sk j e = e := by unfold fbV3sk; rw [if_pos h]
theorem fbV3sk_2 (j : Nat) : fbV3sk j 2 = 2 * j + 2 := rfl
theorem fbV3sk_ge {j e : Nat} (h : 4 ≤ e) : fbV3sk j e = e - 2 := by
  unfold fbV3sk; rw [if_neg (by omega), if_neg (by omega)]
theorem fbV3fw_lt {j e : Nat} (h : e < 2) : fbV3fw j e = true := by unfold fbV3fw; rw [if_pos h]
theorem fbV3fw_ge {j e : Nat} (h : 4 ≤ e) : fbV3fw j e = ((e - 4) % 2 == 1) := by
  unfold fbV3fw; rw [if_neg (by omega), if_neg (by omega)]

theorem g2R_ev {j v : Nat} (h : v ≤ 2 * j) (he : v % 2 = 0) : g2R j v = .F := by
  unfold g2R; rw [if_pos h, if_pos he]
theorem g2R_od {j v : Nat} (h : v ≤ 2 * j) (he : v % 2 = 1) : g2R j v = .V := by
  unfold g2R; rw [if_pos h, if_neg (by omega)]
theorem g2R_leg {j v : Nat} (h1 : 2 * j < v) (h2 : v ≤ 2 * j + 2) : g2R j v = .V := by
  unfold g2R; rw [if_neg (by omega), if_pos h2]
theorem g2R_g2 (j : Nat) : g2R j (2 * j + 3) = .seven := by
  unfold g2R; rw [if_neg (by omega), if_neg (by omega)]

theorem fb_V3_nlen (j : Nat) (hj : 1 ≤ j) : (fa_skV3 (j + 2)).nodes.length = 2 * j + 4 := by
  rw [fa_skV3, fb_att_nlen, fbB_nlen j hj]; rfl

theorem fb_V3_elen (j : Nat) (hj : 1 ≤ j) : (fa_skV3 (j + 2)).edges.length = 2 * j + 3 := by
  rw [fa_skV3, fb_att_elen, fbB_elen j hj]; rfl

theorem fb_V3_kind (j : Nat) (hj : 1 ≤ j) {v : Nat} (hv : v < 2 * j + 4) :
    kindAt (fa_skV3 (j + 2)) (fbV3nd j v) = g2K j v := by
  have hNl := fbB_nlen j hj
  change ((fa_skV3 (j + 2)).nodes.getD (fbV3nd j v) dfltNode).k = _
  unfold fa_skV3
  rcases (show v = 0 ∨ (1 ≤ v ∧ v < 2 * j) ∨ v = 2 * j ∨ (2 * j < v ∧ v ≤ 2 * j + 2) ∨ v = 2 * j + 3
    by omega) with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl
  · rw [fbV3nd_0, fb_att_n_lt _ _ _ (by omega), fbB_node j hj (by omega)]
    simp only [g2K, if_true, Nat.zero_le, Nat.zero_mod, faSp]
    congr 2; omega
  · rw [fbV3nd_mid h1 (by omega), fb_att_n_lt _ _ _ (by omega), fbB_node j hj (by omega)]
    simp only [g2K, show v + 2 ≠ 0 by omega, show ¬ (v + 2 ≤ 2) by omega, show v ≤ 2 * j by omega,
      if_false, if_true, show v + 2 - 3 = v - 1 by omega]
    by_cases hp : v % 2 = 1
    · simp only [show (v - 1) % 2 = 0 by omega, show ¬ (v % 2 = 0) by omega, if_true, if_false, faSo]
      rw [fb_soK_D (by omega) (by omega)]; congr 2; omega
    · simp only [show ¬ ((v - 1) % 2 = 0) by omega, show v % 2 = 0 by omega, if_true, if_false, faSp]
      congr 2; omega
  · rw [show fbV3nd j (2 * j) = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.length + 0 by
      rw [hNl, fbV3nd_mid (by omega) (by omega)], fb_att_n_g]
    simp only [g2K, Nat.le_refl, Nat.mul_mod_right, if_true, show 4 + 2 * j - 2 * j = 4 by omega]
    rfl
  · rw [fbV3nd_leg h1 h2, fb_att_n_lt _ _ _ (by omega), fbB_node j hj (by omega)]
    simp only [g2K, show v - 2 * j ≠ 0 by omega, show v - 2 * j ≤ 2 by omega,
      show ¬ (v ≤ 2 * j) by omega, h2, if_true, if_false, faSo]
    rw [fb_soK_D (by omega) (by omega)]; congr 2; omega
  · rw [fbV3nd_g2]
    simp only [g2K, show ¬ (2 * j + 3 ≤ 2 * j) by omega, show ¬ (2 * j + 3 ≤ 2 * j + 2) by omega,
      if_false]
    rw [show 2 * j + 3 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.length + 1 by
      rw [hNl], fb_att_n_g]
    rfl

theorem fb_V3_edge (j : Nat) (hj : 1 ≤ j) {e : Nat} (he : e < 2 * j + 4) (he3 : e ≠ 3) :
    (fa_skV3 (j + 2)).edges.getD (fbV3sk j e) dE =
      g2E j (fbV3nd j) (fbV3fw j e) (pE (dtilde (2 * j)) e) := by
  have hEl := fbB_elen j hj
  have hNl := fbB_nlen j hj
  unfold fa_skV3
  rcases (show e < 2 ∨ e = 2 ∨ 4 ≤ e by omega) with h2 | rfl | h4
  · rw [fbV3sk_lt h2, fb_att_e_lt _ _ _ (by omega), dt_pE_leaf _ (by omega), fbV3fw_lt h2,
      if_pos h2]
    unfold g2E; simp only [if_true]
    rw [g2R_leg (v := 2 * j + 1 + e) (by omega) (by omega), g2R_ev (v := 0) (by omega) (by omega),
      fbV3nd_leg (v := 2 * j + 1 + e) (by omega) (by omega), fbV3nd_0]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · rw [fb_base_e0, fb_faBf (by omega)]; congr 1; omega
    · rw [fb_base_e1, fb_faBf (by omega)]; congr 1; omega
  · rw [fbV3sk_2, show 2 * j + 2 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).edges.length + 1 + 0 by
      rw [hEl], fb_att_e_g _ _ _ (by simp), dt_pE_leaf _ (by omega),
      show fbV3fw j 2 = false from rfl, if_neg (by omega)]
    unfold g2E; simp only [Bool.false_eq_true, if_false]
    rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, g2R_g2, g2R_ev (v := 2 * j) (by omega) (by omega),
      fbV3nd_g2, fbV3nd_mid (v := 2 * j) (by omega) (by omega)]
    show faShE _ ⟨0, 1, .F, .seven, true⟩ = _
    unfold faShE; simp only [hNl]
    congr 1 <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a, e = 4 + a := ⟨e - 4, by omega⟩
    have ha : a < 2 * j := by omega
    rw [dt_pE_path _ ha, fbV3sk_ge (by omega), fbV3fw_ge (by omega), show 4 + a - 2 = 2 + a by omega,
      show 4 + a - 4 = a by omega]
    rcases (show a < 2 * j - 1 ∨ a = 2 * j - 1 by omega) with hl | hl
    · rw [fb_att_e_lt _ _ _ (by omega), fbB_edge j hj hl]
      by_cases hp : a % 2 = 0
      · rw [if_pos hp, show (a % 2 == 1) = false by simp [hp]]
        unfold g2E; simp only [Bool.false_eq_true, if_false]
        rw [g2R_od (show a + 1 ≤ 2 * j by omega) (by omega), g2R_ev (show a ≤ 2 * j by omega) hp,
          fbV3nd_mid (v := a + 1) (by omega) (by omega)]
        by_cases h0 : a = 0
        · subst h0; rw [fbV3nd_0, if_pos rfl]
        · rw [fbV3nd_mid (by omega) (by omega), if_neg h0]; congr 1 <;> omega
      · rw [if_neg hp, show (a % 2 == 1) = true by simp; omega]
        unfold g2E; simp only [if_true]
        rw [g2R_od (show a ≤ 2 * j by omega) (by omega), g2R_ev (show a + 1 ≤ 2 * j by omega) (by omega),
          fbV3nd_mid (v := a) (by omega) (by omega), fbV3nd_mid (v := a + 1) (by omega) (by omega)]
        congr 1 <;> omega
    · rw [show 2 + a = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).edges.length by
        rw [hEl]; omega, fb_att_e_att, fb_faBf (by omega), show (a % 2 == 1) = true by simp; omega]
      unfold g2E; simp only [if_true]
      rw [g2R_od (show a ≤ 2 * j by omega) (by omega), g2R_ev (show a + 1 ≤ 2 * j by omega) (by omega),
        fbV3nd_mid (v := a) (by omega) (by omega), fbV3nd_mid (v := a + 1) (by omega) (by omega)]
      unfold faTip; rw [if_neg (by omega)]
      congr 1 <;> omega

theorem fb_V3_shape (j : Nat) (hj : 1 ≤ j) :
    FbG2Shape (fa_skV3 (j + 2)) j (fbV3nd j) (fbV3sk j) (fbV3fw j) where
  nlen v hv := by
    rw [fb_V3_nlen j hj]
    rcases (show v = 0 ∨ (1 ≤ v ∧ v ≤ 2 * j) ∨ (2 * j < v ∧ v ≤ 2 * j + 2) ∨ v = 2 * j + 3
      by omega) with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rw [fbV3nd_0]; omega
    · rw [fbV3nd_mid h1 h2]; omega
    · rw [fbV3nd_leg h1 h2]; omega
    · rw [fbV3nd_g2]; omega
  ndinj v hv v' hv' h := by
    have g : ∀ x, x < 2 * j + 4 → (x = 0 ∧ fbV3nd j x = 0) ∨ (1 ≤ x ∧ x ≤ 2 * j ∧ fbV3nd j x = x + 2) ∨
        (2 * j < x ∧ x ≤ 2 * j + 2 ∧ fbV3nd j x = x - 2 * j) ∨ (x = 2 * j + 3 ∧ fbV3nd j x = 2 * j + 3) := by
      intro x hx
      rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ 2 * j) ∨ (2 * j < x ∧ x ≤ 2 * j + 2) ∨ x = 2 * j + 3
        by omega) with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨h1, h2, fbV3nd_mid h1 h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, fbV3nd_leg h1 h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, fbV3nd_g2 j⟩))
    rcases g v hv with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
      rcases g v' hv' with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;> omega
  kind v hv := fb_V3_kind j hj hv
  elen e he he3 := by
    rw [fb_V3_elen j hj]
    rcases (show e < 2 ∨ e = 2 ∨ 4 ≤ e by omega) with h | rfl | h
    · rw [fbV3sk_lt h]; omega
    · rw [fbV3sk_2]; omega
    · rw [fbV3sk_ge h]; omega
  edge e he he3 := fb_V3_edge j hj he he3
  res := by
    have hNl := fbB_nlen j hj
    rw [fbV3nd_mid (by omega) (by omega), fa_skV3,
      show 2 * j + 2 = (faDBase (4 * (j + 2)) (2 * (j + 2) + 2) (2 * (j + 2) - 5)).nodes.length + 0 by
        rw [hNl], fb_att_n_g]
    rfl

/-- **`fa_skV3 k`, `k ≥ 3` (family (3), `USp(8)+½□[G₂]` tail): Higgs witness.** -/
theorem fb_V3_wit {k : Nat} (hk : 3 ≤ k) {fs : List Factor} {c : List SHyper}
    (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c) (hU : D4Uniform fs c)
    (hR : Realizes (fa_skV3 k) fs c) : HasHiggsWitness fs c := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  exact fb_g2_shape j (by omega) (fb_V3_shape j (by omega)) hfs hff hU hR

end N2.HU
