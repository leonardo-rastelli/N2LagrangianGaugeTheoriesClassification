import N2Classification.Catalogue.TrunkEndCheck
import N2Classification.Semisimple.CatEff
import N2Classification.Quiver.CleanTrunkEnd

/-!
# Census C7: typed edges of the effective graph and the true per-edge costs

* `role_real`, `role_key`, `role_bud`: a role of an admissible factor occurs in the check's
  role list, determines the factor up to the low-rank identifications (`fkey`), and
  `κ(r) · ℓ(r) = budF f`.
* `EdgeT`: an edge of the effective graph `effW` between `a` and `b` carried by the hyper `h`,
  with typed ends `ea`, `eb` (`EEnd`) and half flag; it records the true cost at both ends,
  `budF · contribAt = T · ecost` (`contrib_role` for 2-gons, `t3_load`/`t3_sat` for virtual
  `SO(4)` edges). `eff_edgeT`: every effective edge is typed.
* `rel_inj`: a hyper carries at most one effective edge at a given end.
* `vsum`: the costs of distinct hypers at a factor add up to at most its budget.
-/

namespace N2
namespace Semisimple
namespace Trunk

open Quiver (fsum)

/-- The factor up to the low-rank identifications (see `rkey`). -/
def fkey : Factor → Nat × Nat
  | .A n => (0, n + 1)
  | .C n => (1, n)
  | .B n => if n = 2 then (1, 2) else (2, 2 * n + 1)
  | .D n => (2, 2 * n)
  | .G2 => (3, 0)
  | _ => (4, 0)

theorem role_real {f : Factor} (hf : f.Adm) {w : List Nat} {r : Role} (hr : r ∈ roles f w) :
    realR r := by
  cases r with
  | suF N =>
    obtain ⟨n, rfl, rfl, -⟩ := role_of_suF hr
    simp only [Factor.Adm] at hf; simp only [realR]; omega
  | uspF m =>
    rcases role_of_uspF hr with ⟨rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    · simp only [Factor.Adm] at hf; show 1 ≤ m; omega
    · show 1 ≤ 1; omega
    · show 1 ≤ 2; omega
  | soV N =>
    rcases role_of_soV hr with ⟨n, rfl, rfl, -⟩ | ⟨n, rfl, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨-, rfl, -⟩
    · simp only [Factor.Adm] at hf; show 2 * n + 1 = 3 ∨ 5 ≤ 2 * n + 1; omega
    · simp only [Factor.Adm] at hf; show 2 * n = 3 ∨ 5 ≤ 2 * n; omega
    · exact Or.inl rfl
    · show 6 = 3 ∨ 5 ≤ 6; omega
    · show 5 = 3 ∨ 5 ≤ 5; omega
  | _ => trivial

theorem role_key {f : Factor} (hf : f.Adm) {w : List Nat} {r : Role} (hr : r ∈ roles f w) :
    rkey r = fkey f := by
  have ho := role_of_other hr
  cases r with
  | suF N =>
    obtain ⟨n, rfl, rfl, -⟩ := role_of_suF hr; rfl
  | uspF m =>
    rcases role_of_uspF hr with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simp only [Factor.Adm] at hf
      simp only [rkey, fkey, if_neg (show m ≠ 1 by omega)]
    · rfl
    · rfl
  | soV N =>
    rcases role_of_soV hr with ⟨n, rfl, rfl, -⟩ | ⟨n, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simp only [Factor.Adm] at hf
      simp only [rkey, fkey]
      by_cases h2 : n = 2
      · subst h2; rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]
    · simp only [Factor.Adm] at hf
      simp only [rkey, fkey]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rfl
    · rfl
    · rfl
  | so7S => rw [ho.1 rfl]; rfl
  | so9S => rw [ho.2.1 rfl]; rfl
  | g2F => rw [ho.2.2.1 rfl]; rfl
  | su3Adj => rw [ho.2.2.2 rfl]; rfl

theorem role_bud {f : Factor} (hf : f.Adm) {w : List Nat} {r : Role} (hr : r ∈ roles f w) :
    r.κ * r.ell = budF f := by
  have ho := role_of_other hr
  cases r with
  | suF N =>
    obtain ⟨n, rfl, rfl, -⟩ := role_of_suF hr; simp only [Role.κ, Role.ell, budF]; omega
  | uspF m =>
    rcases role_of_uspF hr with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      simp only [Role.κ, Role.ell, budF] <;> omega
  | soV N =>
    rcases role_of_soV hr with ⟨n, rfl, rfl, -⟩ | ⟨n, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · simp only [Factor.Adm] at hf
      simp only [Role.κ, Role.ell, budF, if_neg (show 2 * n + 1 ≠ 3 by omega)]; omega
    · simp only [Factor.Adm] at hf
      simp only [Role.κ, Role.ell, budF, if_neg (show 2 * n ≠ 3 by omega)]; omega
    · rfl
    · rfl
    · rfl
  | so7S => rw [ho.1 rfl]; rfl
  | so9S => rw [ho.2.1 rfl]; rfl
  | g2F => rw [ho.2.2.1 rfl]; rfl
  | su3Adj => rw [ho.2.2.2 rfl]; rfl

theorem U4_key {f : Factor} (h : isU4 f) : fkey f = (1, 2) ∧ budF f = 12 := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ## Typed effective edges -/

/-- The hyper `h` carries the effective edge `a – b`. -/
def Rel (fs : List Factor) (h : SHyper) (a b : Nat) : Prop :=
  Gon2 (gaugeOf fs) h a b ∨ V3 fs h a b ∨ V3 fs h b a

theorem Rel.symm {fs : List Factor} {h : SHyper} {a b : Nat} (r : Rel fs h a b) : Rel fs h b a := by
  rcases r with g | t | t
  · exact Or.inl g.symm
  · exact Or.inr (Or.inr t)
  · exact Or.inr (Or.inl t)

/-- A typed effective edge. -/
structure EdgeT (fs : List Factor) (c : List SHyper) (a b : Nat) (h : SHyper) (ea eb : EEnd)
    (hf : Bool) : Prop where
  rel : Rel fs h a b
  ok : edgeOK ea eb hf = true
  oka : ea.ok (Yc fs c a) (cmc fs c a) = true
  okb : eb.ok (Yc fs c b) (cmc fs c b) = true
  reala : ∀ x, ea = .r x → realR x
  realb : ∀ x, eb = .r x → realR x
  keya : ea.key = fkey (fs.getD a .G2)
  keyb : eb.key = fkey (fs.getD b .G2)
  buda : ea.bud = budF (fs.getD a .G2)
  budb : eb.bud = budF (fs.getD b .G2)
  costa : budF (fs.getD a .G2) * contribAt (gaugeOf fs) a h =
    (fs.getD a .G2).data.target * ecost ea eb hf
  costb : budF (fs.getD b .G2) * contribAt (gaugeOf fs) b h =
    (fs.getD b .G2).data.target * ecost eb ea hf
  rola : ∀ x, ea = .r x → x ∈ roles (fs.getD a .G2) (wAt h a)
  rolb : ∀ x, eb = .r x → x ∈ roles (fs.getD b .G2) (wAt h b)
  vU : ea = .vU → isU4 (fs.getD a .G2)
  vS : ea = .vS → fs.getD a .G2 = .A 1

theorem lsum_erase' {α : Type} [DecidableEq α] {c : List α} {h₀ : α} (hh : h₀ ∈ c)
    (f : α → Nat) : lsum (c.map f) = f h₀ + lsum ((c.erase h₀).map f) := by
  rw [Quiver.lsum_perm ((List.perm_cons_erase hh).map f)]; rfl

theorem edgeOK_symm (a b : EEnd) (h : Bool) : edgeOK a b h = edgeOK b a h := by
  cases a <;> cases b <;> simp only [edgeOK] <;> (try rfl)
  rename_i x y
  cases btHalf x y <;> cases btHalf y x <;> cases btFull x y <;> cases btFull y x <;> rfl

theorem lsum_sub_le {α : Type} [DecidableEq α] : ∀ {l c : List α}, l.Nodup → (∀ x ∈ l, x ∈ c) →
    ∀ f : α → Nat, lsum (l.map f) ≤ lsum (c.map f)
  | [], _, _, _, _ => by simp [lsum]
  | x :: xs, c, hnd, hl, f => by
    have hx := hl x List.mem_cons_self
    have e := lsum_erase' hx f
    simp only [List.map_cons, Quiver.lsum_cons]
    have hnd' := List.nodup_cons.mp hnd
    have := lsum_sub_le (c := c.erase x) hnd'.2 (fun h hm => (List.mem_erase_of_ne
      (fun e => hnd'.1 (by rw [← e]; exact hm))).mpr (hl h (List.mem_cons_of_mem _ hm))) f
    omega

section Model
variable {fs : List Factor} (hfs : ∀ f ∈ fs, f.Adm) {c : List SHyper}
  (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c)
include hfs hv hc

theorem t3_cost {h : SHyper} (hh : h ∈ c) {p u : Nat} (t : V3 fs h p u) :
    budF (fs.getD p .G2) * contribAt (gaugeOf fs) p h = (fs.getD p .G2).data.target * 8 ∧
    budF (fs.getD u .G2) * contribAt (gaugeOf fs) u h = (fs.getD u .G2).data.target * 4 := by
  obtain ⟨q, t⟩ := t
  have hs := (t3_sat hfs hv hc hh t).1
  have hl := t3_load hfs hv hc hh t
  have hA := t.2.2.2.2.2.1
  have hU := (U4_key t.2.2.2.2.2.2.2.1).2
  rw [hA, hs, hU]
  rw [hA] at hs ⊢
  refine ⟨by simp only [budF]; omega, by omega⟩

/-- **Every effective edge is typed.** -/
theorem eff_edgeT {a b : Nat} (hp : 0 < effW fs c a b) :
    ∃ h ∈ c, ∃ ea eb hf, EdgeT fs c a b h ea eb hf := by
  have hl := len_gaugeOf fs
  unfold effW at hp
  by_cases he : 0 < edgeW fs c a b
  · rw [edgeW_eq] at he
    obtain ⟨h, hh, hpos⟩ := lsum_pos_exists he
    have g : Gon2 (gaugeOf fs) h a b := Classical.byContradiction fun hn => by
      rw [if_neg hn] at hpos; omega
    have ha : a < fs.length := hl ▸ g.2.1
    have hb : b < fs.length := hl ▸ g.2.2.1
    have hfa := fac_adm hfs hv hc ha
    have hfb := fac_adm hfs hv hc hb
    obtain ⟨ra, hra, rb, hrb, hcond⟩ := gon2_roles hfs hv hc hh g
    obtain ⟨hoa, -⟩ := own_ok hfs hv hc hh g hra hrb
    obtain ⟨hob, -⟩ := own_ok hfs hv hc hh g.symm hrb hra
    have ca := contrib_role hfs hv hc hh g hra hrb
    have cb := contrib_role hfs hv hc hh g.symm hrb hra
    have ba := role_bud hfa hra
    have bb := role_bud hfb hrb
    have hm : mulH h = if h.half then 1 else 2 := rfl
    refine ⟨h, hh, .r ra, .r rb, h.half, ⟨Or.inl g, hcond, ownB_of hoa, ownB_of hob,
      (fun x e => EEnd.r.inj e ▸ role_real hfa hra), (fun x e => EEnd.r.inj e ▸ role_real hfb hrb),
      role_key hfa hra, role_key hfb hrb, ba, bb, ?_, ?_, (fun x e => EEnd.r.inj e ▸ hra),
      (fun x e => EEnd.r.inj e ▸ hrb), (fun e => nomatch e), (fun e => nomatch e)⟩⟩
    · simp only [ecost]; rw [← ba, ← hm]
      calc ra.κ * ra.ell * contribAt (gaugeOf fs) a h
          = ra.ell * (ra.κ * contribAt (gaugeOf fs) a h) := by ac_rfl
        _ = _ := by rw [ca]; ac_rfl
    · simp only [ecost]; rw [← bb, ← hm]
      calc rb.κ * rb.ell * contribAt (gaugeOf fs) b h
          = rb.ell * (rb.κ * contribAt (gaugeOf fs) b h) := by ac_rfl
        _ = _ := by rw [cb]; ac_rfl
  · obtain ⟨h, hh, e⟩ := triW_pos (fs := fs) (c := c) (i := a) (j := b) (by omega)
    rcases e with t | t
    · -- `a` is the `SU(2)` leg, `b` the `USp(4)`
      obtain ⟨c8, c4⟩ := t3_cost hfs hv hc hh t
      have hY := t3_Yc hfs hv hc hh t.choose_spec
      have hU := U4_key t.U4
      have hA := t.A1
      have hYb := Yc_U4 fs c b t.U4
      refine ⟨h, hh, .vS, .vU, true, ⟨Or.inr (Or.inl t), rfl, ?_, ?_, (fun x e => nomatch e),
        (fun x e => nomatch e), by rw [hA]; rfl, by rw [hU.1]; rfl, by rw [hA]; rfl,
        by rw [hU.2]; rfl, c8, c4, (fun x e => nomatch e), (fun x e => nomatch e),
        (fun e => nomatch e), fun _ => hA⟩⟩
      · simp only [EEnd.ok, hY.1, hY.2]; rfl
      · simp only [EEnd.ok]; rw [hYb.1]; split <;> rfl
    · obtain ⟨c8, c4⟩ := t3_cost hfs hv hc hh t
      have hY := t3_Yc hfs hv hc hh t.choose_spec
      have hU := U4_key t.U4
      have hA := t.A1
      have hYa := Yc_U4 fs c a t.U4
      refine ⟨h, hh, .vU, .vS, true, ⟨Or.inr (Or.inr t), rfl, ?_, ?_, (fun x e => nomatch e),
        (fun x e => nomatch e), by rw [hU.1]; rfl, by rw [hA]; rfl, by rw [hU.2]; rfl,
        by rw [hA]; rfl, c4, c8, (fun x e => nomatch e), (fun x e => nomatch e),
        fun _ => t.U4, (fun e => nomatch e)⟩⟩
      · simp only [EEnd.ok]; rw [hYa.1]; split <;> rfl
      · simp only [EEnd.ok, hY.1, hY.2]; rfl

/-- A hyper carries at most one effective edge at a given end. -/
theorem rel_inj {h : SHyper} (hh : h ∈ c) {a b b' : Nat} (r : Rel fs h a b) (r' : Rel fs h a b') :
    b = b' := by
  have g3 : ∀ {i j p u}, Gon2 (gaugeOf fs) h i j → V3 fs h p u → False := by
    intro i j p u g t
    obtain ⟨q, t⟩ := t
    obtain ⟨hpq, hq, hu, hpu, hqu, -, -, -, hntp, hntq, hntu⟩ := t
    have hl := len_gaugeOf fs
    have m : ∀ e, e < fs.length → ¬ TrivAt (gaugeOf fs) h e → e = i ∨ e = j := by
      intro e he hnt
      by_cases e1 : e = i
      · exact Or.inl e1
      by_cases e2 : e = j
      · exact Or.inr e2
      exact absurd (g.2.2.2.2.2 e (hl ▸ he) e1 e2) hnt
    have := m p (by omega) hntp; have := m q hq hntq; have := m u hu hntu
    omega
  have u3 := fun {p u p' u'} (t : V3 fs h p u) (t' : V3 fs h p' u') =>
    v3_unique hfs hv hc hh t t'
  rcases r with g | t | t <;> rcases r' with g' | t' | t'
  · exact (Gon2.unique g g').symm
  · exact (g3 g t').elim
  · exact (g3 g t').elim
  · exact (g3 g' t).elim
  · exact (u3 t t').2
  · obtain ⟨e1, e2⟩ := u3 t t'; omega
  · exact (g3 g' t).elim
  · obtain ⟨e1, e2⟩ := u3 t t'; omega
  · exact (u3 t t').1

omit hfs hv in
/-- The sum of the `contribAt` of distinct hypers is at most the target. -/
theorem contrib_sub {a : Nat} (ha : a < fs.length) {l : List SHyper} (hnd : l.Nodup)
    (hl : ∀ h ∈ l, h ∈ c) :
    lsum (l.map (contribAt (gaugeOf fs) a)) ≤ (fs.getD a .G2).data.target := by
  have hconf := hc a (by rw [len_gaugeOf]; exact ha)
  rw [targetAt, fac_gaugeOf fs ha] at hconf
  rw [← hconf]
  exact lsum_sub_le hnd hl _

/-- **The true balance**: the typed costs of distinct hypers at `a` add up to at most the
budget. -/
theorem vsum {a : Nat} (ha : a < fs.length) {l : List (SHyper × Nat)} (hnd : (l.map Prod.fst).Nodup)
    (hl : ∀ p ∈ l, p.1 ∈ c ∧
      budF (fs.getD a .G2) * contribAt (gaugeOf fs) a p.1 = (fs.getD a .G2).data.target * p.2) :
    lsum (l.map Prod.snd) ≤ budF (fs.getD a .G2) := by
  have hT := target_pos (fac_adm hfs hv hc ha)
  have hs := contrib_sub hc ha hnd (fun h hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact (hl p hp).1)
  rw [List.map_map] at hs
  have key : (fs.getD a .G2).data.target * lsum (l.map Prod.snd) =
      budF (fs.getD a .G2) * lsum (l.map (contribAt (gaugeOf fs) a ∘ Prod.fst)) := by
    rw [lsum_map_mul_left', lsum_map_mul_left']
    congr 1; apply List.map_congr_left; intro p hp
    simp only [Function.comp]; rw [(hl p hp).2]
  have : (fs.getD a .G2).data.target * lsum (l.map Prod.snd) ≤
      (fs.getD a .G2).data.target * budF (fs.getD a .G2) := by
    rw [key, Nat.mul_comm (fs.getD a .G2).data.target]; exact Nat.mul_le_mul_left _ hs
  exact Nat.le_of_mul_le_mul_left this hT

end Model

end Trunk
end Semisimple
end N2
