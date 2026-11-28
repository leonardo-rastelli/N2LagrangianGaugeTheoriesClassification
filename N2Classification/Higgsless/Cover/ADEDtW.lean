import N2Classification.Higgsless.Cover.ADEDtilde
import N2Classification.Higgsless.Cover.TrunkDoo

/-!
# The `D̃` chain witnesses on the canonical numbering (`ade_`)

`ade_DtW`: for every `M ≥ 1` and every type `b0` of vertex `0`, `patQ (dtilde M) (dtT b0 M)
(dtD b0 M)` has a witness, by an isomorphic embedding (`Emb`) of the certificate quivers
`wDtuu3`, `pm_Dtuu k` (both ends `USp`, `M = 2k + 2`), `wDtoo3`, `pm_Dtoo k` (both ends `SO`),
`wDtuo2`, `pm_Dtuo k` (mixed, `M = 2k + 1`, both orientations).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless Quiver

/-- **An embedding into `patQ (dtilde M) t d`** from an edge map that respects the ends. -/
def ade_dtEmb {P : OSQ} {M : Nat} {t : Nat → Bool} {d : Nat → Nat} (nP : Nat)
    (φ ψ : Nat → Nat)
    (hb : ∀ e < P.ne, P.eso e < nP ∧ P.esp e < nP)
    (hφ : ∀ v < nP, ∀ v' < nP, φ v = φ v' → v = v')
    (hψ : ∀ e < P.ne, ψ e < M + 4)
    (hψi : ∀ e < P.ne, ∀ e' < P.ne, ψ e = ψ e' → e = e')
    (hE : ∀ e < P.ne, (pE (dtilde M) (ψ e) = (φ (P.eso e), φ (P.esp e)) ∨
      pE (dtilde M) (ψ e) = (φ (P.esp e), φ (P.eso e))) ∧
      t (φ (P.eso e)) = true ∧ t (φ (P.esp e)) = false)
    (hd : ∀ v, P.dim v ≤ d (φ v)) : Emb P (patQ (dtilde M) t d) where
  φ := φ
  ψ := ψ
  ψ_lt e he := by rw [patQ_ne, dt_len]; exact hψ e he
  ψ_inj := hψi
  h_so e he := by
    have hl : ψ e < (dtilde M).edges.length := by rw [dt_len]; exact hψ e he
    rw [patQ_eso _ _ _ hl]
    obtain ⟨h1, h2, h3⟩ := hE e he
    rcases h1 with h | h <;> rw [h] <;> simp [h2, h3]
  h_sp e he := by
    have hl : ψ e < (dtilde M).edges.length := by rw [dt_len]; exact hψ e he
    rw [patQ_esp _ _ _ hl]
    obtain ⟨h1, h2, h3⟩ := hE e he
    rcases h1 with h | h <;> rw [h] <;> simp [h2, h3]
  φ_inj_so e he e' he' h := hφ _ (hb e he).1 _ (hb e' he').1 h
  φ_inj_sp e he e' he' h := hφ _ (hb e he).2 _ (hb e' he').2 h
  dim_le := hd

theorem dt_pE_gen (M : Nat) {i : Nat} (hi : i < M) {x y : Nat} (hx : x = i) (hy : y = i + 1) :
    pE (dtilde M) (4 + i) = (x, y) := by rw [dt_pE_path M hi, hx, hy]

theorem dt_pE4 (M : Nat) (hM : 1 ≤ M) : pE (dtilde M) 4 = (0, 1) := by
  have := dt_pE_path M (i := 0) hM; simpa using this

theorem dt_pElast (M : Nat) (hM : 1 ≤ M) : pE (dtilde M) (M + 3) = (M - 1, M) := by
  have := dt_pE_path M (i := M - 1) (by omega)
  rwa [show 4 + (M - 1) = M + 3 by omega, show M - 1 + 1 = M by omega] at this

theorem dt_pE0 (M : Nat) : pE (dtilde M) 0 = (M + 1, 0) := by
  have := dt_pE_leaf M (j := 0) (by omega); simpa using this
theorem dt_pE1 (M : Nat) : pE (dtilde M) 1 = (M + 2, 0) := by
  have := dt_pE_leaf M (j := 1) (by omega); simpa using this
theorem dt_pE2 (M : Nat) : pE (dtilde M) 2 = (M + 3, M) := by
  have := dt_pE_leaf M (j := 2) (by omega); simpa using this
theorem dt_pE3 (M : Nat) : pE (dtilde M) 3 = (M + 4, M) := by
  have := dt_pE_leaf M (j := 3) (by omega); simpa using this

theorem dtT_0 (b0 : Bool) (M : Nat) : dtT b0 M 0 = b0 := by rw [dtT_path (by omega)]; rfl
theorem dtT_1 {b0 : Bool} {M : Nat} (h : 1 ≤ M) : dtT b0 M 1 = !b0 := by
  rw [dtT_path h]; rfl
theorem dtT_M (b0 : Bool) (M : Nat) : dtT b0 M M = if M % 2 = 0 then b0 else !b0 :=
  dtT_path (Nat.le_refl M)
theorem dtT_Mm1 {b0 : Bool} {M : Nat} (h : 1 ≤ M) :
    dtT b0 M (M - 1) = if M % 2 = 0 then !b0 else b0 := by
  rw [dtT_path (by omega)]
  by_cases hM : M % 2 = 0
  · rw [if_neg (by omega), if_pos hM]
  · rw [if_pos (by omega), if_neg hM]

theorem dt_hE {M : Nat} {t : Nat → Bool} {i x y : Nat}
    (hp : pE (dtilde M) i = (x, y) ∨ pE (dtilde M) i = (y, x)) (h1 : t x = true)
    (h2 : t y = false) {P : OSQ} {φ ψ : Nat → Nat} {e : Nat} (hψ : ψ e = i)
    (hx : φ (P.eso e) = x) (hy : φ (P.esp e) = y) :
    (pE (dtilde M) (ψ e) = (φ (P.eso e), φ (P.esp e)) ∨
      pE (dtilde M) (ψ e) = (φ (P.esp e), φ (P.eso e))) ∧
      t (φ (P.eso e)) = true ∧ t (φ (P.esp e)) = false := by
  rw [hψ, hx, hy]; exact ⟨hp, h1, h2⟩

theorem dtD_uu {M x : Nat} (h : M % 2 = 0) : dtD false M x = if x ≤ M then 2 else 1 := by
  unfold dtD; rw [if_pos ⟨rfl, h⟩]
theorem dtD_dd {b0 : Bool} {M x : Nat} (h : b0 = true ∨ M % 2 = 1) :
    dtD b0 M x = if x ≤ M then 4 else 2 := by
  unfold dtD
  have : ¬ (b0 = false ∧ M % 2 = 0) := by
    rintro ⟨h1, h2⟩; rcases h with h | h
    · rw [h1] at h; cases h
    · omega
  rw [if_neg this]

theorem dt_wf (b0 : Bool) (M : Nat) : (patQ (dtilde M) (dtT b0 M) (dtD b0 M)).WF :=
  patQ_wf _ _ _ (fun e he => by
      rw [dt_len] at he
      by_cases h4 : e < 4
      · rw [dt_pE_leaf _ h4]
        by_cases h2 : e < 2
        · simp only [h2, if_true]; rw [dtT_l0 (by omega) (by omega), dtT_path (by omega)]; simp
        · simp only [h2, if_false]; rw [dtT_lM (by omega), dtT_path (by omega)]
          cases b0 <;> by_cases hM : M % 2 = 0 <;> simp [hM]
      · obtain ⟨i, rfl⟩ : ∃ i, e = 4 + i := ⟨e - 4, by omega⟩
        rw [dt_pE_path _ (by omega), dtT_path (by omega), dtT_path (by omega)]
        by_cases hi : i % 2 = 0
        · rw [if_pos hi, if_neg (by omega)]; cases b0 <;> simp
        · rw [if_neg hi, if_pos (by omega)]; cases b0 <;> simp)
    (dtD_even _ _)

/-! ## Both ends `USp`: `M = 2k + 2` -/

def dtUUBase : Nat → OSQ
  | 0 => wDtuu3Q
  | k + 1 => pm_DtuuQ (k + 1)

def dtUUBaseW : (k : Nat) → Witness GI (dtUUBase k)
  | 0 => wDtuu3
  | k + 1 => pm_Dtuu (k + 1) (by omega)

theorem dtUUBase_wf : ∀ k, (dtUUBase k).WF
  | 0 => wDtuu3_wf
  | k + 1 => pm_DtuuQ_wf (k + 1)

theorem dtUU_ne (k : Nat) : (dtUUBase k).ne = 6 + 2 * k := by
  cases k with
  | zero => rfl
  | succ k => rw [dtUUBase, pm_DtuuQ, insQ_ne]; rfl

theorem dtUU_old (k : Nat) {e : Nat} (he : e < 6) :
    (dtUUBase k).eso e = ([1, 1, 3, 4, 5, 6] : List Nat).getD e 0 ∧
    (dtUUBase k).esp e = if e = 1 then (if k = 0 then 2 else 7) else
      ([0, 2, 0, 0, 2, 2] : List Nat).getD e 0 := by
  cases k with
  | zero =>
    match e, he with
    | 0, _ => exact ⟨rfl, rfl⟩ | 1, _ => exact ⟨rfl, rfl⟩ | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩ | 4, _ => exact ⟨rfl, rfl⟩ | 5, _ => exact ⟨rfl, rfl⟩
  | succ k =>
    have h6 : e < wDtuu3Q.ne := he
    refine ⟨insQ_eso_old wDtuu3Q 1 7 (k + 1) h6 |>.trans ?_, ?_⟩
    · match e, he with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
    · by_cases h1 : e = 1
      · subst h1; rw [if_pos rfl, if_neg (by omega)]
        exact insQ_esp_e0 wDtuu3Q 1 7 (k + 1) (by decide)
      · rw [if_neg h1]
        refine (insQ_esp_old wDtuu3Q 1 7 (k + 1) h6 h1).trans ?_
        match e, he with
        | 0, _ => rfl | 1, _ => exact absurd rfl h1 | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
        | 5, _ => rfl

theorem dtUU_new {k j : Nat} (hj : j < 2 * k) :
    (dtUUBase k).eso (6 + j) = 7 + (if j % 2 = 0 then j + 1 else j) ∧
    (dtUUBase k).esp (6 + j) = if j % 2 = 0 then 7 + j else
      (if j + 1 = 2 * k then 2 else 7 + j + 1) := by
  cases k with
  | zero => omega
  | succ k =>
    have a := insQ_eso_new wDtuu3Q 1 7 (k + 1) hj
    have b := insQ_esp_new wDtuu3Q 1 7 (k + 1) hj
    refine ⟨a.trans ?_, b.trans ?_⟩
    · rw [ie_fst]
    · rw [ie_snd]; rfl

theorem dtUU_dimv (k v : Nat) : (dtUUBase k).dim v ≤ if 3 ≤ v ∧ v < 7 then 1 else 2 := by
  cases k with
  | zero =>
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | v + 7 => simp [dtUUBase, wDtuu3Q, mkQ]
  | succ k =>
    show (insQ wDtuu3Q 1 7 (k + 1)).dim v ≤ _
    simp only [insQ]
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | v + 7 =>
      simp only [show ¬ v + 7 < 7 by omega, if_false, Nat.add_sub_cancel]
      have e1 : wDtuu3Q.dim (wDtuu3Q.esp 1) = 2 := by decide
      have e2 : wDtuu3Q.dim (wDtuu3Q.eso 1) = 2 := by decide
      rw [e1, e2]; simp

/-- Node map, both ends `USp`. -/
def dtUUφ (k v : Nat) : Nat :=
  if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 * k + 2 else if v < 7 then 2 * k + v
  else if v < 7 + 2 * k then v - 5 else 0
/-- Edge map, both ends `USp`. -/
def dtUUψ (e : Nat) : Nat := if e = 0 then 4 else if e = 1 then 5 else if e < 6 then e - 2 else e

def dtUUEmb (k : Nat) : Emb (dtUUBase k) (patQ (dtilde (2 * k + 2)) (dtT false (2 * k + 2))
    (dtD false (2 * k + 2))) :=
  ade_dtEmb (7 + 2 * k) (dtUUφ k) dtUUψ
    (fun e he => by
      rw [dtUU_ne] at he
      by_cases h6 : e < 6
      · obtain ⟨h1, h2⟩ := dtUU_old k h6
        rw [h1, h2]
        match e, h6 with
        | 0, _ => simp <;> omega | 1, _ => simp <;> split <;> omega | 2, _ => simp <;> omega
        | 3, _ => simp <;> omega | 4, _ => simp <;> omega | 5, _ => simp <;> omega
      · obtain ⟨j, rfl⟩ : ∃ j, e = 6 + j := ⟨e - 6, by omega⟩
        obtain ⟨h1, h2⟩ := dtUU_new (k := k) (j := j) (by omega)
        rw [h1, h2]; split <;> (try split) <;> omega)
    (fun v hv v' hv' h => by unfold dtUUφ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by rw [dtUU_ne] at he; unfold dtUUψ; (repeat' split) <;> omega)
    (fun e he e' he' h => by
      rw [dtUU_ne] at he he'; unfold dtUUψ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by
      rw [dtUU_ne] at he
      have hM : 1 ≤ 2 * k + 2 := by omega
      have hev : (2 * k + 2) % 2 = 0 := by omega
      by_cases h6 : e < 6
      · obtain ⟨h1, h2⟩ := dtUU_old k h6
        match e, h6 with
        | 0, _ =>
          exact dt_hE (i := 4) (x := 1) (y := 0) (Or.inr (dt_pE4 _ hM)) (by rw [dtT_1 hM]; rfl)
            (dtT_0 _ _) (by simp [dtUUψ]) (by rw [h1]; simp [dtUUφ]) (by rw [h2]; simp [dtUUφ])
        | 1, _ =>
          have hp : pE (dtilde (2 * k + 2)) 5 = (1, 2) := by
            have := dt_pE_path (2 * k + 2) (i := 1) (by omega); simpa using this
          exact dt_hE (i := 5) (x := 1) (y := 2) (Or.inl hp) (by rw [dtT_1 hM]; rfl)
            (by rw [dtT_path (by omega)]; rfl) (by simp [dtUUψ]) (by rw [h1]; simp [dtUUφ])
            (by rw [h2]; cases k <;> simp [dtUUφ])
        | 2, _ =>
          exact dt_hE (i := 0) (x := 2 * k + 3) (y := 0) (Or.inl (dt_pE0 _))
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (dtT_0 _ _) (by simp [dtUUψ])
            (by rw [h1]; simp [dtUUφ] <;> omega) (by rw [h2]; simp [dtUUφ])
        | 3, _ =>
          exact dt_hE (i := 1) (x := 2 * k + 4) (y := 0) (Or.inl (dt_pE1 _))
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (dtT_0 _ _) (by simp [dtUUψ])
            (by rw [h1]; simp [dtUUφ] <;> omega) (by rw [h2]; simp [dtUUφ])
        | 4, _ =>
          exact dt_hE (i := 2) (x := 2 * k + 5) (y := 2 * k + 2) (Or.inl (dt_pE2 _))
            (by rw [dtT_lM (by omega), if_pos hev]; rfl) (by rw [dtT_M, if_pos hev])
            (by simp [dtUUψ]) (by rw [h1]; simp [dtUUφ] <;> omega) (by rw [h2]; simp [dtUUφ])
        | 5, _ =>
          exact dt_hE (i := 3) (x := 2 * k + 6) (y := 2 * k + 2) (Or.inl (dt_pE3 _))
            (by rw [dtT_lM (by omega), if_pos hev]; rfl) (by rw [dtT_M, if_pos hev])
            (by simp [dtUUψ]) (by rw [h1]; simp [dtUUφ] <;> omega) (by rw [h2]; simp [dtUUφ])
      · obtain ⟨j, rfl⟩ : ∃ j, e = 6 + j := ⟨e - 6, by omega⟩
        obtain ⟨h1, h2⟩ := dtUU_new (k := k) (j := j) (by omega)
        have hψ : dtUUψ (6 + j) = 4 + (2 + j) := by unfold dtUUψ; (repeat' split) <;> omega
        have hp := dt_pE_path (2 * k + 2) (i := 2 + j) (by omega)
        by_cases hj : j % 2 = 0
        · exact dt_hE (i := 4 + (2 + j)) (x := 2 + j + 1) (y := 2 + j) (Or.inr hp)
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl)
            (by rw [dtT_path (by omega), if_pos (by omega)]) hψ
            (by rw [h1, if_pos hj]; unfold dtUUφ; (repeat' split) <;> omega)
            (by rw [h2, if_pos hj]; unfold dtUUφ; (repeat' split) <;> omega)
        · exact dt_hE (i := 4 + (2 + j)) (x := 2 + j) (y := 2 + j + 1) (Or.inl hp)
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl)
            (by rw [dtT_path (by omega), if_pos (by omega)]) hψ
            (by rw [h1, if_neg hj]; unfold dtUUφ; (repeat' split) <;> omega)
            (by rw [h2, if_neg hj]; unfold dtUUφ; (repeat' split) <;> omega))
    (fun v => by
      have := dtUU_dimv k v
      rw [dtD_uu (by omega)]
      revert this; unfold dtUUφ; (repeat' split) <;> omega)

def dtUUW (k : Nat) : Witness GI (patQ (dtilde (2 * k + 2)) (dtT false (2 * k + 2))
    (dtD false (2 * k + 2))) :=
  Witness.ofEmb (dtUUBase_wf k) (dt_wf _ _) (dtUUEmb k) (dtUUBaseW k)

/-! ## Both ends `SO`: `M = 2k + 2` (`trkDooBase`) -/

theorem dtOO_dimv (k v : Nat) : (trkDooBase k).dim v ≤ if 3 ≤ v ∧ v < 7 then 2 else 4 := by
  cases k with
  | zero =>
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | v + 7 => simp [trkDooBase, wDtoo3Q, mkQ]
  | succ k =>
    show (insQ wDtoo3Q 1 7 (k + 1)).dim v ≤ _
    simp only [insQ]
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | 6 => decide
    | v + 7 =>
      simp only [show ¬ v + 7 < 7 by omega, if_false, Nat.add_sub_cancel]
      have e1 : wDtoo3Q.dim (wDtoo3Q.esp 1) = 4 := by decide
      have e2 : wDtoo3Q.dim (wDtoo3Q.eso 1) = 4 := by decide
      rw [e1, e2]; simp

def dtOOφ (k v : Nat) : Nat :=
  if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 * k + 2 else if v < 7 then 2 * k + v
  else if v < 7 + 2 * k then 2 * k + 8 - v else 0
def dtOOψ (k e : Nat) : Nat :=
  if e = 0 then 4 else if e = 1 then 2 * k + 5 else if e < 6 then e - 2 else 2 * k + 10 - e

def dtOOEmb (k : Nat) : Emb (trkDooBase k) (patQ (dtilde (2 * k + 2)) (dtT true (2 * k + 2))
    (dtD true (2 * k + 2))) :=
  ade_dtEmb (7 + 2 * k) (dtOOφ k) (dtOOψ k)
    (fun e he => by
      rw [trkDooBase_ne] at he
      by_cases h6 : e < 6
      · obtain ⟨h1, h2⟩ := trkDoo_old k h6
        change (trkDooBase k).eso e = _ at h1; change (trkDooBase k).esp e = _ at h2
        rw [h1, h2]
        match e, h6 with
        | 0, _ => simp <;> omega | 1, _ => simp <;> split <;> omega | 2, _ => simp <;> omega
        | 3, _ => simp <;> omega | 4, _ => simp <;> omega | 5, _ => simp <;> omega
      · obtain ⟨j, rfl⟩ : ∃ j, e = 6 + j := ⟨e - 6, by omega⟩
        obtain ⟨h1, h2⟩ := trkDoo_new (k := k) (j := j) (by omega)
        change (trkDooBase k).eso _ = _ at h1; change (trkDooBase k).esp _ = _ at h2
        rw [h1, h2]; split <;> (try split) <;> omega)
    (fun v hv v' hv' h => by unfold dtOOφ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by rw [trkDooBase_ne] at he; unfold dtOOψ; (repeat' split) <;> omega)
    (fun e he e' he' h => by
      rw [trkDooBase_ne] at he he'; unfold dtOOψ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by
      rw [trkDooBase_ne] at he
      have hM : 1 ≤ 2 * k + 2 := by omega
      have hev : (2 * k + 2) % 2 = 0 := by omega
      by_cases h6 : e < 6
      · obtain ⟨h1, h2⟩ := trkDoo_old k h6
        change (trkDooBase k).eso e = _ at h1; change (trkDooBase k).esp e = _ at h2
        match e, h6 with
        | 0, _ =>
          exact dt_hE (i := 4) (x := 0) (y := 1) (Or.inl (dt_pE4 _ hM)) (dtT_0 _ _)
            (by rw [dtT_1 hM]; rfl) (by simp [dtOOψ]) (by rw [h1]; simp [dtOOφ])
            (by rw [h2]; simp [dtOOφ])
        | 1, _ =>
          have hp := dt_pElast (2 * k + 2) hM
          rw [show 2 * k + 2 + 3 = 2 * k + 5 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega] at hp
          exact dt_hE (i := 2 * k + 5) (x := 2 * k + 2) (y := 2 * k + 1) (Or.inr hp)
            (by rw [dtT_M, if_pos hev])
            (by have := dtT_Mm1 (b0 := true) hM
                rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, if_pos hev] at this
                rw [this]; rfl)
            (by simp [dtOOψ]) (by rw [h1]; simp [dtOOφ])
            (by rw [h2]; cases k <;> simp [dtOOφ] <;> omega)
        | 2, _ =>
          exact dt_hE (i := 0) (x := 0) (y := 2 * k + 3) (Or.inr (dt_pE0 _)) (dtT_0 _ _)
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (by simp [dtOOψ])
            (by rw [h1]; simp [dtOOφ]) (by rw [h2]; simp [dtOOφ] <;> omega)
        | 3, _ =>
          exact dt_hE (i := 1) (x := 0) (y := 2 * k + 4) (Or.inr (dt_pE1 _)) (dtT_0 _ _)
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (by simp [dtOOψ])
            (by rw [h1]; simp [dtOOφ]) (by rw [h2]; simp [dtOOφ] <;> omega)
        | 4, _ =>
          exact dt_hE (i := 2) (x := 2 * k + 2) (y := 2 * k + 5) (Or.inr (dt_pE2 _))
            (by rw [dtT_M, if_pos hev]) (by rw [dtT_lM (by omega), if_pos hev]; rfl)
            (by simp [dtOOψ]) (by rw [h1]; simp [dtOOφ]) (by rw [h2]; simp [dtOOφ] <;> omega)
        | 5, _ =>
          exact dt_hE (i := 3) (x := 2 * k + 2) (y := 2 * k + 6) (Or.inr (dt_pE3 _))
            (by rw [dtT_M, if_pos hev]) (by rw [dtT_lM (by omega), if_pos hev]; rfl)
            (by simp [dtOOψ]) (by rw [h1]; simp [dtOOφ]) (by rw [h2]; simp [dtOOφ] <;> omega)
      · obtain ⟨j, rfl⟩ : ∃ j, e = 6 + j := ⟨e - 6, by omega⟩
        obtain ⟨h1, h2⟩ := trkDoo_new (k := k) (j := j) (by omega)
        change (trkDooBase k).eso _ = _ at h1; change (trkDooBase k).esp _ = _ at h2
        have hψ : dtOOψ k (6 + j) = 4 + (2 * k - j) := by unfold dtOOψ; (repeat' split) <;> omega
        have hp := dt_pE_path (2 * k + 2) (i := 2 * k - j) (by omega)
        by_cases hj : j % 2 = 0
        · exact dt_hE (i := 4 + (2 * k - j)) (x := 2 * k - j) (y := 2 * k - j + 1) (Or.inl hp)
            (by rw [dtT_path (by omega), if_pos (by omega)])
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl) hψ
            (by rw [h1, if_pos hj]; unfold dtOOφ; (repeat' split) <;> omega)
            (by rw [h2, if_pos hj]; unfold dtOOφ; (repeat' split) <;> omega)
        · exact dt_hE (i := 4 + (2 * k - j)) (x := 2 * k - j + 1) (y := 2 * k - j) (Or.inr hp)
            (by rw [dtT_path (by omega), if_pos (by omega)])
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl) hψ
            (by rw [h1, if_neg hj]; unfold dtOOφ; (repeat' split) <;> omega)
            (by rw [h2, if_neg hj]; unfold dtOOφ; (repeat' split) <;> omega))
    (fun v => by
      have := dtOO_dimv k v
      rw [dtD_dd (Or.inl rfl)]
      revert this; unfold dtOOφ; (repeat' split) <;> omega)

def dtOOW (k : Nat) : Witness GI (patQ (dtilde (2 * k + 2)) (dtT true (2 * k + 2))
    (dtD true (2 * k + 2))) :=
  Witness.ofEmb (trkDooBase_wf k) (dt_wf _ _) (dtOOEmb k) (trkDooBaseW k)

/-! ## Mixed ends: `M = 2k + 1` -/

def dtUOBase : Nat → OSQ
  | 0 => wDtuo2Q
  | k + 1 => pm_DtuoQ (k + 1)

def dtUOBaseW : (k : Nat) → Witness GI (dtUOBase k)
  | 0 => wDtuo2
  | k + 1 => pm_Dtuo (k + 1) (by omega)

theorem dtUOBase_wf : ∀ k, (dtUOBase k).WF
  | 0 => wDtuo2_wf
  | k + 1 => pm_DtuoQ_wf (k + 1)

theorem dtUO_ne (k : Nat) : (dtUOBase k).ne = 5 + 2 * k := by
  cases k with
  | zero => rfl
  | succ k => rw [dtUOBase, pm_DtuoQ, insQ_ne]; rfl

theorem dtUO_old (k : Nat) {e : Nat} (he : e < 5) :
    (dtUOBase k).eso e = ([1, 2, 3, 1, 1] : List Nat).getD e 0 ∧
    (dtUOBase k).esp e = if e = 0 then (if k = 0 then 0 else 6) else
      ([0, 0, 0, 4, 5] : List Nat).getD e 0 := by
  cases k with
  | zero =>
    match e, he with
    | 0, _ => exact ⟨rfl, rfl⟩ | 1, _ => exact ⟨rfl, rfl⟩ | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩ | 4, _ => exact ⟨rfl, rfl⟩
  | succ k =>
    have h5 : e < wDtuo2Q.ne := he
    refine ⟨insQ_eso_old wDtuo2Q 0 6 (k + 1) h5 |>.trans ?_, ?_⟩
    · match e, he with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    · by_cases h0 : e = 0
      · subst h0; rw [if_pos rfl, if_neg (by omega)]
        exact insQ_esp_e0 wDtuo2Q 0 6 (k + 1) (by decide)
      · rw [if_neg h0]
        refine (insQ_esp_old wDtuo2Q 0 6 (k + 1) h5 h0).trans ?_
        match e, he with
        | 0, _ => exact absurd rfl h0 | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl

theorem dtUO_new {k j : Nat} (hj : j < 2 * k) :
    (dtUOBase k).eso (5 + j) = 6 + (if j % 2 = 0 then j + 1 else j) ∧
    (dtUOBase k).esp (5 + j) = if j % 2 = 0 then 6 + j else
      (if j + 1 = 2 * k then 0 else 6 + j + 1) := by
  cases k with
  | zero => omega
  | succ k =>
    have a := insQ_eso_new wDtuo2Q 0 6 (k + 1) hj
    have b := insQ_esp_new wDtuo2Q 0 6 (k + 1) hj
    refine ⟨a.trans ?_, b.trans ?_⟩
    · rw [ie_fst]
    · rw [ie_snd]; rfl

theorem dtUO_dimv (k v : Nat) : (dtUOBase k).dim v ≤ if v < 2 ∨ 6 ≤ v then 4 else 2 := by
  cases k with
  | zero =>
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | v + 6 => simp [dtUOBase, wDtuo2Q, mkQ]
  | succ k =>
    show (insQ wDtuo2Q 0 6 (k + 1)).dim v ≤ _
    simp only [insQ]
    match v with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
    | v + 6 =>
      simp only [show ¬ v + 6 < 6 by omega, if_false, Nat.add_sub_cancel]
      have e1 : wDtuo2Q.dim (wDtuo2Q.esp 0) = 4 := by decide
      have e2 : wDtuo2Q.dim (wDtuo2Q.eso 0) = 4 := by decide
      rw [e1, e2]; simp

theorem dtUO_bnd (k : Nat) : ∀ e < (dtUOBase k).ne, (dtUOBase k).eso e < 6 + 2 * k ∧
    (dtUOBase k).esp e < 6 + 2 * k := by
  intro e he
  rw [dtUO_ne] at he
  by_cases h5 : e < 5
  · obtain ⟨h1, h2⟩ := dtUO_old k h5
    rw [h1, h2]
    match e, h5 with
    | 0, _ => simp <;> split <;> omega | 1, _ => simp <;> omega | 2, _ => simp <;> omega
    | 3, _ => simp <;> omega | 4, _ => simp <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, e = 5 + j := ⟨e - 5, by omega⟩
    obtain ⟨h1, h2⟩ := dtUO_new (k := k) (j := j) (by omega)
    rw [h1, h2]; split <;> (try split) <;> omega

/-- Node map, `USp` end at vertex `0`. -/
def dtUOφ (k v : Nat) : Nat :=
  if v = 0 then 0 else if v = 1 then 2 * k + 1 else if v < 6 then 2 * k + v
  else if v < 6 + 2 * k then 2 * k + 6 - v else 0
def dtUOψ (k e : Nat) : Nat :=
  if e = 0 then 2 * k + 4 else if e < 5 then e - 1 else 2 * k + 8 - e

def dtUOEmb (k : Nat) : Emb (dtUOBase k) (patQ (dtilde (2 * k + 1)) (dtT false (2 * k + 1))
    (dtD false (2 * k + 1))) :=
  ade_dtEmb (6 + 2 * k) (dtUOφ k) (dtUOψ k) (dtUO_bnd k)
    (fun v hv v' hv' h => by unfold dtUOφ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by rw [dtUO_ne] at he; unfold dtUOψ; (repeat' split) <;> omega)
    (fun e he e' he' h => by
      rw [dtUO_ne] at he he'; unfold dtUOψ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by
      rw [dtUO_ne] at he
      have hM : 1 ≤ 2 * k + 1 := by omega
      have hne : ¬ (2 * k + 1) % 2 = 0 := by omega
      by_cases h5 : e < 5
      · obtain ⟨h1, h2⟩ := dtUO_old k h5
        match e, h5 with
        | 0, _ =>
          have hp := dt_pElast (2 * k + 1) hM
          rw [show 2 * k + 1 + 3 = 2 * k + 4 by omega, show 2 * k + 1 - 1 = 2 * k by omega] at hp
          exact dt_hE (i := 2 * k + 4) (x := 2 * k + 1) (y := 2 * k) (Or.inr hp)
            (by rw [dtT_M, if_neg hne]; rfl)
            (by have := dtT_Mm1 (b0 := false) hM
                rw [show 2 * k + 1 - 1 = 2 * k by omega, if_neg hne] at this
                exact this)
            (by simp [dtUOψ]) (by rw [h1]; simp [dtUOφ])
            (by rw [h2]; cases k <;> simp [dtUOφ] <;> omega)
        | 1, _ =>
          exact dt_hE (i := 0) (x := 2 * k + 2) (y := 0) (Or.inl (dt_pE0 _))
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (dtT_0 _ _) (by simp [dtUOψ])
            (by rw [h1]; simp [dtUOφ] <;> omega) (by rw [h2]; simp [dtUOφ])
        | 2, _ =>
          exact dt_hE (i := 1) (x := 2 * k + 3) (y := 0) (Or.inl (dt_pE1 _))
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (dtT_0 _ _) (by simp [dtUOψ])
            (by rw [h1]; simp [dtUOφ] <;> omega) (by rw [h2]; simp [dtUOφ])
        | 3, _ =>
          exact dt_hE (i := 2) (x := 2 * k + 1) (y := 2 * k + 4) (Or.inr (dt_pE2 _))
            (by rw [dtT_M, if_neg hne]; rfl) (by rw [dtT_lM (by omega), if_neg hne])
            (by simp [dtUOψ]) (by rw [h1]; simp [dtUOφ]) (by rw [h2]; simp [dtUOφ] <;> omega)
        | 4, _ =>
          exact dt_hE (i := 3) (x := 2 * k + 1) (y := 2 * k + 5) (Or.inr (dt_pE3 _))
            (by rw [dtT_M, if_neg hne]; rfl) (by rw [dtT_lM (by omega), if_neg hne])
            (by simp [dtUOψ]) (by rw [h1]; simp [dtUOφ]) (by rw [h2]; simp [dtUOφ] <;> omega)
      · obtain ⟨j, rfl⟩ : ∃ j, e = 5 + j := ⟨e - 5, by omega⟩
        obtain ⟨h1, h2⟩ := dtUO_new (k := k) (j := j) (by omega)
        have hψ : dtUOψ k (5 + j) = 4 + (2 * k - 1 - j) := by
          unfold dtUOψ; (repeat' split) <;> omega
        have hp := dt_pE_path (2 * k + 1) (i := 2 * k - 1 - j) (by omega)
        by_cases hj : j % 2 = 0
        · exact dt_hE (i := 4 + (2 * k - 1 - j)) (x := 2 * k - 1 - j) (y := 2 * k - 1 - j + 1)
            (Or.inl hp)
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl)
            (by rw [dtT_path (by omega), if_pos (by omega)]) hψ
            (by rw [h1, if_pos hj]; unfold dtUOφ; (repeat' split) <;> omega)
            (by rw [h2, if_pos hj]; unfold dtUOφ; (repeat' split) <;> omega)
        · exact dt_hE (i := 4 + (2 * k - 1 - j)) (x := 2 * k - 1 - j + 1) (y := 2 * k - 1 - j)
            (Or.inr hp)
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl)
            (by rw [dtT_path (by omega), if_pos (by omega)]) hψ
            (by rw [h1, if_neg hj]; unfold dtUOφ; (repeat' split) <;> omega)
            (by rw [h2, if_neg hj]; unfold dtUOφ; (repeat' split) <;> omega))
    (fun v => by
      have := dtUO_dimv k v
      rw [dtD_dd (Or.inr (by omega))]
      revert this; unfold dtUOφ; (repeat' split) <;> omega)

/-- Node map, `SO` end at vertex `0`. -/
def dtOUφ (k v : Nat) : Nat :=
  if v = 0 then 2 * k + 1 else if v = 1 then 0 else if v < 4 then 2 * k + v + 2
  else if v < 6 then 2 * k + v - 2 else if v < 6 + 2 * k then v - 5 else 0
def dtOUψ (e : Nat) : Nat :=
  if e = 0 then 4 else if e < 3 then e + 1 else if e < 5 then e - 3 else e

def dtOUEmb (k : Nat) : Emb (dtUOBase k) (patQ (dtilde (2 * k + 1)) (dtT true (2 * k + 1))
    (dtD true (2 * k + 1))) :=
  ade_dtEmb (6 + 2 * k) (dtOUφ k) dtOUψ (dtUO_bnd k)
    (fun v hv v' hv' h => by unfold dtOUφ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by rw [dtUO_ne] at he; unfold dtOUψ; (repeat' split) <;> omega)
    (fun e he e' he' h => by
      rw [dtUO_ne] at he he'; unfold dtOUψ at h; revert h; (repeat' split) <;> omega)
    (fun e he => by
      rw [dtUO_ne] at he
      have hM : 1 ≤ 2 * k + 1 := by omega
      have hne : ¬ (2 * k + 1) % 2 = 0 := by omega
      by_cases h5 : e < 5
      · obtain ⟨h1, h2⟩ := dtUO_old k h5
        match e, h5 with
        | 0, _ =>
          exact dt_hE (i := 4) (x := 0) (y := 1) (Or.inl (dt_pE4 _ hM)) (dtT_0 _ _)
            (by rw [dtT_1 hM]; rfl) (by simp [dtOUψ]) (by rw [h1]; simp [dtOUφ])
            (by rw [h2]; cases k <;> simp [dtOUφ] <;> omega)
        | 1, _ =>
          exact dt_hE (i := 2) (x := 2 * k + 4) (y := 2 * k + 1) (Or.inl (dt_pE2 _))
            (by rw [dtT_lM (by omega), if_neg hne]) (by rw [dtT_M, if_neg hne]; rfl)
            (by simp [dtOUψ]) (by rw [h1]; simp [dtOUφ] <;> omega) (by rw [h2]; simp [dtOUφ])
        | 2, _ =>
          exact dt_hE (i := 3) (x := 2 * k + 5) (y := 2 * k + 1) (Or.inl (dt_pE3 _))
            (by rw [dtT_lM (by omega), if_neg hne]) (by rw [dtT_M, if_neg hne]; rfl)
            (by simp [dtOUψ]) (by rw [h1]; simp [dtOUφ] <;> omega) (by rw [h2]; simp [dtOUφ])
        | 3, _ =>
          exact dt_hE (i := 0) (x := 0) (y := 2 * k + 2) (Or.inr (dt_pE0 _)) (dtT_0 _ _)
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (by simp [dtOUψ])
            (by rw [h1]; simp [dtOUφ]) (by rw [h2]; simp [dtOUφ] <;> omega)
        | 4, _ =>
          exact dt_hE (i := 1) (x := 0) (y := 2 * k + 3) (Or.inr (dt_pE1 _)) (dtT_0 _ _)
            (by rw [dtT_l0 (by omega) (by omega)]; rfl) (by simp [dtOUψ])
            (by rw [h1]; simp [dtOUφ]) (by rw [h2]; simp [dtOUφ] <;> omega)
      · obtain ⟨j, rfl⟩ : ∃ j, e = 5 + j := ⟨e - 5, by omega⟩
        obtain ⟨h1, h2⟩ := dtUO_new (k := k) (j := j) (by omega)
        have hψ : dtOUψ (5 + j) = 4 + (j + 1) := by unfold dtOUψ; (repeat' split) <;> omega
        have hp := dt_pE_path (2 * k + 1) (i := j + 1) (by omega)
        by_cases hj : j % 2 = 0
        · exact dt_hE (i := 4 + (j + 1)) (x := j + 1 + 1) (y := j + 1) (Or.inr hp)
            (by rw [dtT_path (by omega), if_pos (by omega)])
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl) hψ
            (by rw [h1, if_pos hj]; unfold dtOUφ; (repeat' split) <;> omega)
            (by rw [h2, if_pos hj]; unfold dtOUφ; (repeat' split) <;> omega)
        · exact dt_hE (i := 4 + (j + 1)) (x := j + 1) (y := j + 1 + 1) (Or.inl hp)
            (by rw [dtT_path (by omega), if_pos (by omega)])
            (by rw [dtT_path (by omega), if_neg (by omega)]; rfl) hψ
            (by rw [h1, if_neg hj]; unfold dtOUφ; (repeat' split) <;> omega)
            (by rw [h2, if_neg hj]; unfold dtOUφ; (repeat' split) <;> omega))
    (fun v => by
      have := dtUO_dimv k v
      rw [dtD_dd (Or.inl rfl)]
      revert this; unfold dtOUφ; (repeat' split) <;> omega)

/-- **All `D̃` chains on the canonical numbering.** -/
theorem ade_dtW : ade_DtW := by
  intro b0 M hM
  by_cases hp : M % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 2 := ⟨M / 2 - 1, by omega⟩
    cases b0
    · exact ⟨dtUUW k⟩
    · exact ⟨dtOOW k⟩
  · obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 1 := ⟨M / 2, by omega⟩
    cases b0
    · exact ⟨Witness.ofEmb (dtUOBase_wf k) (dt_wf _ _) (dtUOEmb k) (dtUOBaseW k)⟩
    · exact ⟨Witness.ofEmb (dtUOBase_wf k) (dt_wf _ _) (dtOUEmb k) (dtUOBaseW k)⟩

end N2.HU
