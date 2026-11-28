import N2Classification.Catalogue.Roles

/-!
# Soundness of realisations: a realisation of a budget-balanced skeleton is conformal

**`realizes_conformal`**: if `budgetOK s` (every node: `load + residual = budget`) and the
content `(fs, c)` of admissible factors realises `s`, then `c` is conformal. Every hyper of an
edge contributes, at a factor of an end node, exactly its share of the skeleton `load` (in
units of `target / budget`, via `role_facts_any` and `roleOf_facts`), and the local hypers fill
the residual.
-/

namespace N2
namespace Catalogue

open Semisimple

/-! ## Sums -/

theorem lsum_eq_sum : ∀ l : List Nat, lsum l = l.sum
  | [] => rfl
  | x :: l => by simp [lsum, lsum_eq_sum l]

theorem lsum_app (l m : List Nat) : lsum (l ++ m) = lsum l + lsum m := by
  rw [lsum_eq_sum, lsum_eq_sum, lsum_eq_sum, List.sum_append]

theorem lsum_flatMap {α β : Type} (f : β → Nat) (g : α → List β) :
    ∀ R : List α, lsum ((R.flatMap g).map f) = lsum (R.map fun p => lsum ((g p).map f))
  | [] => rfl
  | p :: R => by
    rw [List.flatMap_cons, List.map_append, lsum_app, lsum_flatMap f g R]; rfl

theorem lsum_mul_right' {α : Type} (f : α → Nat) (k : Nat) :
    ∀ l : List α, lsum (l.map fun x => f x * k) = lsum (l.map f) * k
  | [] => by simp [lsum]
  | x :: l => by simp only [List.map_cons, lsum, lsum_mul_right' f k l, Nat.add_mul]

theorem lsum_mul_left' {α : Type} (f : α → Nat) (k : Nat) :
    ∀ l : List α, lsum (l.map fun x => k * f x) = k * lsum (l.map f)
  | [] => by simp [lsum]
  | x :: l => by simp only [List.map_cons, lsum, lsum_mul_left' f k l, Nat.mul_add]

theorem lsum_congr' {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → lsum (l.map f) = lsum (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, lsum]
    rw [h x (List.mem_cons_self ..), lsum_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem lsum_perm' {α : Type} (f : α → Nat) {l m : List α} (h : l.Perm m) :
    lsum (l.map f) = lsum (m.map f) := by
  exact Quiver.lsum_perm (h.map f)

/-! ## The node-to-factor map -/

section Facs
variable {s : Skeleton} {φ ψ : Nat → Nat} {N : Nat}

theorem facList_nodup (hp : (facList s φ ψ).Perm (List.range N)) : (facList s φ ψ).Nodup :=
  hp.nodup_iff.mpr List.nodup_range

theorem nodeFacs_disj (hp : (facList s φ ψ).Perm (List.range N)) {i j a : Nat}
    (hi : i < s.nodes.length) (hj : j < s.nodes.length)
    (ha : a ∈ nodeFacs s φ ψ i) (hb : a ∈ nodeFacs s φ ψ j) : i = j := by
  have hnd := facList_nodup hp
  unfold facList List.Nodup at hnd
  have H := (List.pairwise_flatMap.mp hnd).2
  rw [List.pairwise_iff_getElem] at H
  refine Classical.byContradiction fun hij => ?_
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := H i j (by simpa using hi) (by simpa using hj) h
    simp only [List.getElem_range] at this
    exact this a ha a hb rfl
  · have := H j i (by simpa using hj) (by simpa using hi) h
    simp only [List.getElem_range] at this
    exact this a hb a ha rfl

theorem so4_ne (hp : (facList s φ ψ).Perm (List.range N)) {i : Nat} (hi : i < s.nodes.length)
    (hk : kindAt s i = .so4) : φ i ≠ ψ i := by
  have hnd := facList_nodup hp
  unfold facList List.Nodup at hnd
  have H := (List.pairwise_flatMap.mp hnd).1 i (List.mem_range.mpr hi)
  unfold nodeFacs at H
  rw [if_pos hk] at H
  simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at H
  exact H.1

theorem mem_facs (hp : (facList s φ ψ).Perm (List.range N)) {a : Nat} (ha : a < N) :
    ∃ i < s.nodes.length, a ∈ nodeFacs s φ ψ i := by
  have := hp.symm.mem_iff.mp (List.mem_range.mpr ha)
  unfold facList at this
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp this
  exact ⟨i, List.mem_range.mp hi, h⟩

theorem facs_lt (hp : (facList s φ ψ).Perm (List.range N)) {i a : Nat}
    (hi : i < s.nodes.length) (ha : a ∈ nodeFacs s φ ψ i) : a < N := by
  have : a ∈ facList s φ ψ := List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ha⟩
  exact List.mem_range.mp (hp.mem_iff.mp this)

theorem nodeFacs_fac {i a : Nat} (hk : kindAt s i ≠ .so4) (ha : a ∈ nodeFacs s φ ψ i) :
    a = φ i := by
  unfold nodeFacs at ha; rw [if_neg hk] at ha; simpa using ha

theorem self_mem_nodeFacs (i : Nat) : φ i ∈ nodeFacs s φ ψ i := by
  unfold nodeFacs; split <;> simp

theorem psi_mem_nodeFacs {i : Nat} (hk : kindAt s i = .so4) : ψ i ∈ nodeFacs s φ ψ i := by
  unfold nodeFacs; rw [if_pos hk]; simp

end Facs

theorem budget_pos {k : Kind} {f : Factor} (h : KindOK k f) : 0 < budget k := by
  cases k with
  | fac g => exact h.1
  | so4 => decide

theorem fprod_two' {n i j : Nat} {f : Nat → Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (h : ∀ b < n, b ≠ i → b ≠ j → f b = 1) : fprod n f = f i * f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fprod_succ]
    by_cases hin : i = n
    · subst hin
      rw [fprod_single (show j < i by omega) (fun b hb hbj => h b (by omega) (by omega) hbj)]
      exact Nat.mul_comm _ _
    · by_cases hjn : j = n
      · subst hjn
        rw [fprod_single (show i < j by omega) (fun b hb hbi => h b (by omega) hbi (by omega))]
      · rw [ih (by omega) (by omega) (fun b hb h1 h2 => h b (by omega) h1 h2),
          h n (by omega) (Ne.symm hin) (Ne.symm hjn)]
        simp

theorem A1_facts : (Factor.A 1).data.ind [1] = 6 ∧ (Factor.A 1).data.dim [1] = 2 ∧
    (Factor.A 1).data.target = 48 := by decide

/-- `dimExcept` of a hyper charged at exactly three factors. -/
theorem dimExcept_three' {gs : List SimpleData} (hwf : ∀ b < gs.length, WF (fac gs b))
    {h : SHyper} {i q r : Nat} (g : Charged3 gs h i q r) :
    dimExcept gs h i = (fac gs q).dim (wAt h q) * (fac gs r).dim (wAt h r) := by
  obtain ⟨hiq, hir, hqr, -, hq, hr, -, -, -, ht⟩ := g
  unfold dimExcept
  rw [fprod_two' hq hr hqr, if_neg (Ne.symm hiq), if_neg (Ne.symm hir)]
  intro b hb h1 h2
  by_cases hbi : b = i
  · simp [hbi]
  · rw [if_neg hbi]
    have := ht b hb hbi h1 h2; unfold TrivAt at this
    rw [this]; exact dim_zeroW (hwf b hb)

theorem Charged3.perm {gs : List SimpleData} {h : SHyper} {a b d : Nat}
    (g : Charged3 gs h a b d) : Charged3 gs h b a d ∧ Charged3 gs h d a b ∧ Charged3 gs h b d a ∧
      Charged3 gs h a d b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := g
  exact ⟨⟨Ne.symm h1, h3, h2, h5, h4, h6, h8, h7, h9, fun e he x y z => h10 e he y x z⟩,
    ⟨Ne.symm h2, Ne.symm h3, h1, h6, h4, h5, h9, h7, h8, fun e he x y z => h10 e he y z x⟩,
    ⟨h3, Ne.symm h1, Ne.symm h2, h5, h6, h4, h8, h9, h7, fun e he x y z => h10 e he z x y⟩,
    ⟨h2, h1, Ne.symm h3, h4, h6, h5, h7, h9, h8, fun e he x y z => h10 e he x z y⟩⟩

/-! ## One hyper of an edge, at one node -/

/-- The load of the edge `e` at node `i`, per unit of `mulH`. -/
def termU (s : Skeleton) (i : Nat) (e : Edge) : Nat :=
  (if e.a = i then ell (kindAt s i) e.ra * dim (kindAt s e.b) e.rb else 0) +
  (if e.b = i then ell (kindAt s i) e.rb * dim (kindAt s e.a) e.ra else 0)

/-- The summand of `load`. -/
def term (s : Skeleton) (i : Nat) (e : Edge) : Nat :=
  let m := if e.half then 1 else 2
  (if e.a = i then m * ell (kindAt s i) e.ra * dim (kindAt s e.b) e.rb else 0) +
  (if e.b = i then m * ell (kindAt s i) e.rb * dim (kindAt s e.a) e.ra else 0)

theorem load_eq (s : Skeleton) (i : Nat) : load s i = (s.edges.map (term s i)).sum := rfl

theorem term_eq (s : Skeleton) (i : Nat) (e : Edge) :
    term s i e = (if e.half then 1 else 2) * termU s i e := by
  unfold term termU
  simp only
  split <;> split <;> simp [Nat.mul_add, Nat.mul_assoc] <;> split <;> simp [Nat.mul_assoc]

theorem roleOf_so4 (r : Rep) : roleOf .so4 r = none := by cases r <;> rfl

/-! ## Contributions of edge hypers -/

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm)
include hfs

theorem roleFacts_at {h : SHyper} (hF : Fmt (gaugeOf fs) h) {a : Nat} (ha : a < fs.length)
    {ρ : Role} (hρ : ρ ∈ roles (fs.getD a .G2) (wAt h a)) :
    RoleFacts (fs.getD a .G2) (wAt h a) ρ := by
  have hl := hF.2 a (by rw [len_gaugeOf]; exact ha)
  rw [fac_gaugeOf fs ha] at hl
  exact role_facts_any (hfs _ (getD_mem ha)) hρ hl

/-- A 2-gon with roles at both ends contributes its share of the load. -/
theorem gon2_contrib {h : SHyper} {a b : Nat} (g : Gon2 (gaugeOf fs) h a b)
    (hF : Fmt (gaugeOf fs) h) {ka kb : Kind} {ra rb : Rep} {ρa ρb : Role}
    (h1 : roleOf ka ra = some ρa) (h2 : ρa ∈ roles (fs.getD a .G2) (wAt h a))
    (h3 : roleOf kb rb = some ρb) (h4 : ρb ∈ roles (fs.getD b .G2) (wAt h b)) :
    budget ka * contribAt (gaugeOf fs) a h =
      mulH h * ell ka ra * dim kb rb * (fs.getD a .G2).data.target := by
  have hl := len_gaugeOf fs
  have ha : a < fs.length := hl ▸ g.2.1
  have hb : b < fs.length := hl ▸ g.2.2.1
  obtain ⟨Ta, -, -, -⟩ := roleFacts_at hfs hF ha h2
  obtain ⟨-, Db, -, -⟩ := roleFacts_at hfs hF hb h4
  obtain ⟨Ba, -⟩ := roleOf_facts h1
  obtain ⟨-, Dk⟩ := roleOf_facts h3
  unfold contribAt
  rw [dimExcept_gon2 (hwf_of hfs) g, fac_gaugeOf fs hb, Db, fac_gaugeOf fs ha, Ta, Ba, Dk]
  ac_rfl

/-- The 3-gon `½(4,2,2)` at its `USp(4)` end. -/
theorem tri_contrib_u {h : SHyper} {u x y : Nat} (g : Charged3 (gaugeOf fs) h u x y)
    (hF : Fmt (gaugeOf fs) h) (hh : h.half = true)
    (hu : Role.uspF 2 ∈ roles (fs.getD u .G2) (wAt h u)) (hx : wAt h x = [1])
    (hy : wAt h y = [1]) (hfx : fs.getD x .G2 = .A 1) (hfy : fs.getD y .G2 = .A 1) :
    budget (.fac (.C 2)) * contribAt (gaugeOf fs) u h =
      mulH h * (ell (.fac (.C 2)) .F * dim .so4 .V) * (fs.getD u .G2).data.target := by
  have hl := len_gaugeOf fs
  have hu' : u < fs.length := hl ▸ g.2.2.2.1
  have hx' : x < fs.length := hl ▸ g.2.2.2.2.1
  have hy' : y < fs.length := hl ▸ g.2.2.2.2.2.1
  obtain ⟨Ta, -, -, -⟩ := roleFacts_at hfs hF hu' hu
  unfold contribAt
  rw [dimExcept_three' (hwf_of hfs) g, fac_gaugeOf fs hx', fac_gaugeOf fs hy', hfx, hfy, hx, hy,
    A1_facts.2.1, fac_gaugeOf fs hu', Ta, mulH, hh]
  simp only [budget, ell, dim, Role.κ]
  ac_rfl

/-- The 3-gon `½(4,2,2)` at one of its `SU(2)` ends (virtual node `so4`). -/
theorem tri_contrib_x {h : SHyper} {u x y : Nat} (g : Charged3 (gaugeOf fs) h u x y)
    (hF : Fmt (gaugeOf fs) h) (hh : h.half = true)
    (hu : Role.uspF 2 ∈ roles (fs.getD u .G2) (wAt h u)) (hx : wAt h x = [1])
    (hy : wAt h y = [1]) (hfx : fs.getD x .G2 = .A 1) (hfy : fs.getD y .G2 = .A 1) :
    budget .so4 * contribAt (gaugeOf fs) x h =
      mulH h * (ell .so4 .V * dim (.fac (.C 2)) .F) * (fs.getD x .G2).data.target := by
  have hl := len_gaugeOf fs
  have hu' : u < fs.length := hl ▸ g.2.2.2.1
  have hx' : x < fs.length := hl ▸ g.2.2.2.2.1
  have hy' : y < fs.length := hl ▸ g.2.2.2.2.2.1
  obtain ⟨-, Du, -, -⟩ := roleFacts_at hfs hF hu' hu
  unfold contribAt
  rw [dimExcept_three' (hwf_of hfs) (Charged3.perm g).1, fac_gaugeOf fs hu', fac_gaugeOf fs hy', Du, hfy, hy,
    fac_gaugeOf fs hx', hfx, hx, A1_facts.1, A1_facts.2.1, A1_facts.2.2, mulH, hh]
  decide

variable {c : List SHyper} {s : Skeleton} {φ ψ : Nat → Nat}

theorem hyper_node (hp : (facList s φ ψ).Perm (List.range fs.length))
    (hK : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2))
    {e : Edge} (he : e.a < s.nodes.length ∧ e.b < s.nodes.length) {h : SHyper}
    (hE : EdgeHyp fs φ ψ s e h) {i a : Nat} (hi : i < s.nodes.length)
    (ha : a ∈ nodeFacs s φ ψ i) :
    budget (kindAt s i) * contribAt (gaugeOf fs) a h =
      mulH h * termU s i e * (fs.getD a .G2).data.target := by
  have hl := len_gaugeOf fs
  have haN : a < fs.length := facs_lt hp hi ha
  obtain ⟨hV, hE⟩ := hE
  have hF : Fmt (gaugeOf fs) h := ⟨hV.1, hV.2.1⟩
  -- a factor outside the support contributes nothing
  have zero_of : TrivAt (gaugeOf fs) h a → termU s i e = 0 →
      budget (kindAt s i) * contribAt (gaugeOf fs) a h =
        mulH h * termU s i e * (fs.getD a .G2).data.target := by
    intro ht h0; rw [contribAt_trivial _ _ _ ht, h0]; simp
  split at hE
  · -- the 3-gon into an `so4` node
    rename_i hb4
    obtain ⟨hka, hra, hrb, -, hh, g, hu, hx, hy⟩ := hE
    have hab : e.a ≠ e.b := fun h => by rw [h, hb4] at hka; cases hka
    have hfx : fs.getD (φ e.b) .G2 = .A 1 := by
      have := hK e.b he.2 (φ e.b) (self_mem_nodeFacs e.b); rw [hb4] at this; exact this
    have hfy : fs.getD (ψ e.b) .G2 = .A 1 := by
      have := hK e.b he.2 (ψ e.b) (psi_mem_nodeFacs hb4); rw [hb4] at this; exact this
    by_cases hia : i = e.a
    · subst hia
      have := nodeFacs_fac (by rw [hka]; exact fun h => by cases h) ha
      subst this
      have hU : termU s e.a e = ell (.fac (.C 2)) .F * dim .so4 .V := by
        unfold termU; rw [if_pos rfl, if_neg (Ne.symm hab), hka, hb4, hra, hrb]; simp
      rw [hU, hka]
      exact tri_contrib_u hfs g hF hh hu hx hy hfx hfy
    · by_cases hib : i = e.b
      · subst hib
        have hU : termU s e.b e = ell .so4 .V * dim (.fac (.C 2)) .F := by
          unfold termU; rw [if_neg hab, if_pos rfl, hka, hb4, hra, hrb]; simp
        rw [hU, hb4]
        unfold nodeFacs at ha; rw [if_pos hb4] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact tri_contrib_x hfs g hF hh hu hx hy hfx hfy
        · exact tri_contrib_x hfs (Charged3.perm g).2.2.2 hF hh hu hy hx hfy hfx
      · apply zero_of
        · refine g.2.2.2.2.2.2.2.2.2 a (hl ▸ haN) ?_ ?_ ?_
          · exact fun h => hia (nodeFacs_disj hp hi he.1 ha (h ▸ self_mem_nodeFacs e.a))
          · exact fun h => hib (nodeFacs_disj hp hi he.2 ha (h ▸ self_mem_nodeFacs e.b))
          · exact fun h => hib (nodeFacs_disj hp hi he.2 ha (h ▸ psi_mem_nodeFacs hb4))
        · unfold termU; rw [if_neg (Ne.symm hia), if_neg (Ne.symm hib)]
  · -- a 2-gon
    rename_i hb4
    obtain ⟨g, ⟨ρa, h1, h2⟩, ⟨ρb, h3, h4⟩⟩ := hE
    have hab : e.a ≠ e.b := fun h => g.1 (by rw [h])
    have hka : kindAt s e.a ≠ .so4 := fun h => by rw [h, roleOf_so4] at h1; cases h1
    by_cases hia : i = e.a
    · subst hia
      have := nodeFacs_fac hka ha
      subst this
      have hU : termU s e.a e = ell (kindAt s e.a) e.ra * dim (kindAt s e.b) e.rb := by
        unfold termU; rw [if_pos rfl, if_neg (Ne.symm hab)]; simp
      rw [hU, ← Nat.mul_assoc]
      exact gon2_contrib hfs g hF h1 h2 h3 h4
    · by_cases hib : i = e.b
      · subst hib
        have := nodeFacs_fac hb4 ha
        subst this
        have hU : termU s e.b e = ell (kindAt s e.b) e.rb * dim (kindAt s e.a) e.ra := by
          unfold termU; rw [if_neg hab, if_pos rfl]; simp
        rw [hU, ← Nat.mul_assoc]
        exact gon2_contrib hfs g.symm hF h3 h4 h1 h2
      · apply zero_of
        · refine g.2.2.2.2.2 a (hl ▸ haN) ?_ ?_
          · exact fun h => hia (nodeFacs_disj hp hi he.1 ha (h ▸ self_mem_nodeFacs e.a))
          · exact fun h => hib (nodeFacs_disj hp hi he.2 ha (h ▸ self_mem_nodeFacs e.b))
        · unfold termU; rw [if_neg (Ne.symm hia), if_neg (Ne.symm hib)]

/-- The hypers of one edge, at one node: exactly the summand of `load`. -/
theorem edge_node (hp : (facList s φ ψ).Perm (List.range fs.length))
    (hK : ∀ i < s.nodes.length, ∀ a ∈ nodeFacs s φ ψ i, KindOK (kindAt s i) (fs.getD a .G2))
    {e : Edge} (he : e.a < s.nodes.length ∧ e.b < s.nodes.length) {hs : List SHyper}
    (hE : EdgeReal fs φ ψ s e hs) {i a : Nat} (hi : i < s.nodes.length)
    (ha : a ∈ nodeFacs s φ ψ i) :
    budget (kindAt s i) * lsum (hs.map (contribAt (gaugeOf fs) a)) =
      term s i e * (fs.getD a .G2).data.target := by
  rw [term_eq]
  rcases hE with ⟨h, rfl, hh, hE⟩ | ⟨h₁, h₂, rfl, hf, h1, h2, hE₁, hE₂⟩
  · simp only [List.map_cons, List.map_nil, lsum, Nat.add_zero]
    rw [hyper_node hfs hp hK he hE hi ha, mulH, hh]
  · simp only [List.map_cons, List.map_nil, lsum, Nat.add_zero, Nat.mul_add]
    rw [hyper_node hfs hp hK he hE₁ hi ha, hyper_node hfs hp hK he hE₂ hi ha, mulH, mulH, h1, h2,
      hf]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_assoc 2]

/-- **Soundness of realisations.** A realisation of a budget-balanced skeleton by admissible
factors is a conformal content. -/
theorem realizes_conformal (hs : budgetOK s = true) (hR : Realizes s fs c) :
    Conformal (gaugeOf fs) c := by
  obtain ⟨φ, ψ, hp, hK, hE, R, Lc, hR1, hR2, hc, -, hloc⟩ := hR
  have hl := len_gaugeOf fs
  intro a ha
  rw [hl] at ha
  obtain ⟨i, hi, hai⟩ := mem_facs hp ha
  have hbud : load s i + (s.nodes.getD i dfltNode).residual = budget (kindAt s i) := by
    unfold budgetOK at hs
    have := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
    simpa [dfltNode] using this
  have hpos := budget_pos (hK i hi a hai)
  -- the node sum
  have key : budget (kindAt s i) * lsum (c.map (contribAt (gaugeOf fs) a)) =
      budget (kindAt s i) * (fs.getD a .G2).data.target := by
    rw [lsum_perm' _ hc, List.map_append, lsum_app, Nat.mul_add, lsum_flatMap, ← lsum_mul_left',
      hloc i hi a hai]
    have hR' : lsum (R.map fun p => budget (kindAt s i) * lsum (p.2.map
        (contribAt (gaugeOf fs) a))) =
        lsum (R.map fun p => term s i p.1 * (fs.getD a .G2).data.target) :=
      lsum_congr' fun p hpR => edge_node hfs hp hK (hE p.1 (hR1 ▸ List.mem_map_of_mem hpR))
        (hR2 p hpR) hi hai
    rw [hR', lsum_mul_right', ← Nat.add_mul, ← hbud, load_eq, ← hR1, List.map_map, lsum_eq_sum]
    rfl
  unfold targetAt
  rw [fac_gaugeOf fs ha]
  exact Nat.eq_of_mul_eq_mul_left hpos key

omit hfs in
/-- Every hyper of a realisation is valid. -/
theorem realizes_valid (hR : Realizes s fs c) : ∀ h ∈ c, Valid (gaugeOf fs) h := by
  obtain ⟨φ, ψ, -, -, -, R, Lc, -, hR2, hc, hL, -⟩ := hR
  intro h hh
  rcases List.mem_append.mp (hc.mem_iff.mp hh) with h1 | h1
  · obtain ⟨p, hp, hhp⟩ := List.mem_flatMap.mp h1
    rcases hR2 p hp with ⟨h', he, -, hE⟩ | ⟨h₁, h₂, he, -, -, -, hE₁, hE₂⟩
    · rw [he] at hhp; simp only [List.mem_singleton] at hhp; subst hhp; exact hE.1
    · rw [he] at hhp; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hhp
      rcases hhp with rfl | rfl
      · exact hE₁.1
      · exact hE₂.1
  · exact (hL h h1).1

/-- **Soundness of a realisation**: a valid conformal content. -/
theorem realizes_sound (hs : budgetOK s = true) (hR : Realizes s fs c) :
    (∀ h ∈ c, Valid (gaugeOf fs) h) ∧ Conformal (gaugeOf fs) c :=
  ⟨realizes_valid hR, realizes_conformal hfs hs hR⟩

end Model

end Catalogue
end N2
