import N2Classification.Higgsless.Converse.E78Data
import N2Classification.Higgsless.Witness.Cert

/-!
# `E₇`, `E₈`: kernel-checked path vanishing

`cv_E7_paths`, `cv_E8_paths`: for **every** well-formed orthosymplectic quiver on the `E₇`
(resp. `E₈`) graph (any dimension vector) and every F-flat configuration over any commutative
ring, every walk with at least `h - 1 = 17` (resp. `29`) steps has zero path matrix.
-/

namespace N2.HW

namespace CvCert
theorem relVec_G (q : OSQ) (C : CvCert) :
    C.relVec q = C.relVec ⟨fun _ => true, fun _ => 0, q.edges⟩ := by
  funext m h n; induction n with
  | zero => rfl
  | succ n ih => simp only [CvCert.relVec, ih]; rfl
theorem terms_G (q : OSQ) (C : CvCert) :
    C.terms q = C.terms ⟨fun _ => true, fun _ => 0, q.edges⟩ := by
  funext k d; unfold terms; rw [relVec_G]; rfl
theorem derOK_G (q : OSQ) (C : CvCert) :
    C.derOK q = C.derOK ⟨fun _ => true, fun _ => 0, q.edges⟩ := by
  funext k d; unfold derOK; rw [terms_G]; rfl
/-- The checker only reads the edge list. -/
theorem check_G (q : OSQ) (C : CvCert) :
    C.check q = C.check ⟨fun _ => true, fun _ => 0, q.edges⟩ := by
  unfold check; rw [derOK_G]; rfl
end CvCert

/-- The bare graph. -/
def cvG (E : List (Nat × Nat)) : OSQ := ⟨fun _ => true, fun _ => 0, E⟩

def cvE7certs : List CvCert :=
  [certE7_0, certE7_1, certE7_2, certE7_3, certE7_4, certE7_5, certE7_6]
def cvE8certs : List CvCert :=
  [certE8_0, certE8_1, certE8_2, certE8_3, certE8_4, certE8_5, certE8_6, certE8_7]

theorem cv_E7_check0 : ∀ C ∈ cvE7certs, C.check (cvG cvE7edges) = true ∧ C.lv.length ≤ 17 := by
  intro C hC
  simp only [cvE7certs, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide⟩

theorem cv_E8_check0 : ∀ C ∈ cvE8certs, C.check (cvG cvE8edges) = true ∧ C.lv.length ≤ 29 := by
  intro C hC
  simp only [cvE8certs, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide⟩

theorem cv_E7_cov : ∀ e < cvE7edges.length,
    (∃ C ∈ cvE7certs, C.i = (cvE7edges.getD e (0, 0)).1) ∧
      (∃ C ∈ cvE7certs, C.i = (cvE7edges.getD e (0, 0)).2) := by decide

theorem cv_E8_cov : ∀ e < cvE8edges.length,
    (∃ C ∈ cvE8certs, C.i = (cvE8edges.getD e (0, 0)).1) ∧
      (∃ C ∈ cvE8certs, C.i = (cvE8edges.getD e (0, 0)).2) := by decide

/-- **`E₇` preprojective vanishing** (any dimension vector, any commutative ring). -/
theorem cv_E7_paths {R : Type} [Lean.Grind.CommRing R] (q : OSQ) (hq : q.WF)
    (hE : q.edges = cvE7edges) (Q : Config R) (hQ : FFlat q Q) :
    ∀ (p : List Step) (v : Nat), cvWalk q v p → 17 ≤ p.length →
      MEq (q.dim v) (q.dim (cvEnd q v p)) (cvP q Q p) zm :=
  cv_paths_vanish q hq Q hQ 17 (by decide) cvE7certs
    (fun C hC => by rw [CvCert.check_G, hE]; exact cv_E7_check0 C hC)
    (fun e he => by
      have he' : e < cvE7edges.length := by unfold OSQ.ne at he; rw [hE] at he; exact he
      unfold OSQ.eso OSQ.esp; rw [hE]; exact cv_E7_cov e he')

/-- **`E₈` preprojective vanishing** (any dimension vector, any commutative ring). -/
theorem cv_E8_paths {R : Type} [Lean.Grind.CommRing R] (q : OSQ) (hq : q.WF)
    (hE : q.edges = cvE8edges) (Q : Config R) (hQ : FFlat q Q) :
    ∀ (p : List Step) (v : Nat), cvWalk q v p → 29 ≤ p.length →
      MEq (q.dim v) (q.dim (cvEnd q v p)) (cvP q Q p) zm :=
  cv_paths_vanish q hq Q hQ 29 (by decide) cvE8certs
    (fun C hC => by rw [CvCert.check_G, hE]; exact cv_E8_check0 C hC)
    (fun e he => by
      have he' : e < cvE8edges.length := by unfold OSQ.ne at he; rw [hE] at he; exact he
      unfold OSQ.eso OSQ.esp; rw [hE]; exact cv_E8_cov e he')

/-- The paper's `E₇` quiver: `USp(16)` centre, arms `SO(10)`, `SO(12)–USp(4)`,
`SO(14)–USp(8)–SO(6)`. -/
def cvQE7 : OSQ := mkQ [false, true, true, true, false, true, false] [16, 14, 12, 10, 8, 6, 4] cvE7edges
/-- The paper's `E₈` quiver: `USp(28)` centre, arms `SO(16)`, `SO(20)–USp(8)`,
`SO(24)–USp(16)–SO(12)–USp(4)`. -/
def cvQE8 : OSQ :=
  mkQ [false, true, true, true, false, true, false, false] [28, 24, 20, 16, 16, 12, 4, 8] cvE8edges

theorem cvQE7_wf : cvQE7.WF := mkQ_wf _ _ _ (by decide) (by decide)
theorem cvQE8_wf : cvQE8.WF := mkQ_wf _ _ _ (by decide) (by decide)

end N2.HW
