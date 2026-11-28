import N2Classification.Higgsless.Cover.Trunk
import N2Classification.Higgsless.Witness.Spin6Ends

/-!
# End-local witnesses at the `USp(6)` end of a trunk (`trk_`)

`TrkPat.shiftR`: a pattern placed on the end skeleton `eb` alone is placed on `trunk ea eb L`
(nodes and edges shifted), for every `ea` and every `L`.  Patterns with no `SO(8)` node are
uniform (`TrkPat.uni_of_noD4`), so they cover the uniform and the mixed members alike.

* `USp(6) –½(8_s,6)– SO(7) –½(8_s,4)– USp(4)` (ends `#8`, `#16`): `wU6P3`;
* `USp(6) –½(8_s,6)– SO(7)[SU(2)_S, SU(2)_S]` (end `#5`): `s6_wE5` (branch `hl-spin6`).
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

namespace TrkPat
variable {s : Skeleton} {Γ : OSQ} {fs : List Factor} {c : List SHyper} (P : TrkPat s Γ)
  (D : RealData s fs c)

/-- **A pattern without `SO(8)` nodes is uniform.** -/
theorem uni_of_noD4 (h : ∀ v < P.nV, kindAt s (P.τ v) ≠ .fac (.D 4)) : P.Uni D := by
  rcases P.uni_or_mixed D with hu | ⟨v, hv, hm⟩
  · exact hu
  · exact absurd (trk_mixed_kind (P.nlt v hv) hm) (h v hv)

end TrkPat

/-- **Shift a pattern on the end `eb` into the trunk.** -/
def TrkPat.shiftR {eb : Skeleton} {Γ : OSQ} (P : TrkPat eb Γ) (ea : Skeleton) (L : Nat) :
    TrkPat (trunk ea eb L) Γ where
  nV := P.nV
  τ v := ea.nodes.length + L + P.τ v
  σ e := ea.edges.length + (L + 1) + P.σ e
  fwd := P.fwd
  ρ := P.ρ
  rep := P.rep
  wf := P.wf
  bnd := P.bnd
  nlt v hv := by rw [trk_nodes_len]; have := P.nlt v hv; omega
  kind v hv := by rw [trk_kind_right]; exact P.kind v hv
  sd := P.sd
  elt e he := by rw [trk_edges_len]; have := P.elt e he; omega
  eh e he := by rw [trk_edge_right _ _ _ (P.elt e he)]; exact P.eh e he
  ea e he := by
    rw [trk_edge_right _ _ _ (P.elt e he)]
    show (eb.edges.getD (P.σ e) dE).a + (ea.nodes.length + L) = _
    rw [P.ea e he]; omega
  eb e he := by
    rw [trk_edge_right _ _ _ (P.elt e he)]
    show (eb.edges.getD (P.σ e) dE).b + (ea.nodes.length + L) = _
    rw [P.eb e he]; omega
  ra e he := by
    rw [trk_edge_right _ _ _ (P.elt e he)]
    show ∃ ρ', roleOf (kindAt _ ((eb.edges.getD (P.σ e) dE).a + (ea.nodes.length + L)))
      (eb.edges.getD (P.σ e) dE).ra = some ρ' ∧ _
    rw [Nat.add_comm, trk_kind_right]; exact P.ra e he
  rb e he := by
    rw [trk_edge_right _ _ _ (P.elt e he)]
    show ∃ ρ', roleOf (kindAt _ ((eb.edges.getD (P.σ e) dE).b + (ea.nodes.length + L)))
      (eb.edges.getD (P.σ e) dE).rb = some ρ' ∧ _
    rw [Nat.add_comm, trk_kind_right]; exact P.rb e he
  inj e he e' he' h := P.inj e he e' he' (by omega)
  rep_lt := P.rep_lt

/-- A local pattern on an end, with a `Spin(7)` witness. -/
structure TrkLocalSpin (eb : Skeleton) where
  Γ : OSQ
  P : TrkPat eb Γ
  spin : Nat → Bool
  W : SpinWitness Γ spin
  hin : W.s.e < Γ.ne ∧ ∀ t ∈ W.ss, t.e < Γ.ne
  hspin : ∀ v < P.nV, spin v = true → P.ρ v = .so7S
  noD4 : ∀ v < P.nV, kindAt eb (P.τ v) ≠ .fac (.D 4)

/-- **An end with a local `Spin(7)` witness: every trunk with that end has a Higgs witness.** -/
theorem TrkLocalSpin.witness {eb : Skeleton} (T : TrkLocalSpin eb) {ea : Skeleton} {L : Nat}
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  have hu := (T.P.shiftR ea L).uni_of_noD4 D (fun v hv => by
    show kindAt _ (ea.nodes.length + L + T.P.τ v) ≠ _
    rw [trk_kind_right]; exact T.noD4 v hv)
  exact (T.P.shiftR ea L).spinWitness D hfs hff hu T.W T.hin T.hspin

/-! ## The ends -/

/-- End `#16`: `USp(6)[SO(7)_S[USp(4)_S[SO(4)]]]`. -/
def trkU16 : Skeleton := usp6Ends.getD 15 ⟨[], []⟩
/-- End `#8`: `USp(6)[SO(7)_S[USp(4)_S[SU(2)[SO(3)]]]]`. -/
def trkU8 : Skeleton := usp6Ends.getD 7 ⟨[], []⟩
/-- End `#5`: `USp(6)[SO(7)_S[SU(2)_S, SU(2)_S]]`. -/
def trkU5 : Skeleton := usp6Ends.getD 4 ⟨[], []⟩

def trkU16Pat : TrkPat trkU16 wU6P3Q where
  nV := 3
  τ := id
  σ e := e
  fwd e := e == 1
  ρ v := ([.uspF 3, .so7S, .uspF 2] : List Role).getD v .so7S
  rep v := if v = 2 then 1 else 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  nlt v hv := by change v < 3 at hv; show v < trkU16.nodes.length; have : 3 ≤ trkU16.nodes.length := by decide
                 omega
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj _ _ _ _ h := h
  rep_lt := by decide

def trkU16Local : TrkLocalSpin trkU16 where
  Γ := wU6P3Q
  P := trkU16Pat
  spin := wU6P3S
  W := wU6P3
  hin := by decide
  hspin := by decide
  noD4 := by decide

def trkU8Pat : TrkPat trkU8 wU6P3Q where
  nV := 3
  τ := id
  σ e := e
  fwd e := e == 1
  ρ v := ([.uspF 3, .so7S, .uspF 2] : List Role).getD v .so7S
  rep v := if v = 2 then 1 else 0
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  nlt v hv := by change v < 3 at hv; show v < trkU8.nodes.length; have : 3 ≤ trkU8.nodes.length := by decide
                 omega
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj _ _ _ _ h := h
  rep_lt := by decide

def trkU8Local : TrkLocalSpin trkU8 where
  Γ := wU6P3Q
  P := trkU8Pat
  spin := wU6P3S
  W := wU6P3
  hin := by decide
  hspin := by decide
  noD4 := by decide

/-- `s6_wE5` on `USp(6) –(F,S)– SO(7) –(S,F)– SU(2)`, `–(S,F)– SU(2)`. -/
def trkU5Pat : TrkPat trkU5 s6_wE5Q where
  nV := 4
  τ := id
  σ e := e
  fwd e := !(e == 0)
  ρ v := ([.uspF 3, .so7S, .uspF 1, .uspF 1] : List Role).getD v .so7S
  rep v := if v = 0 then 0 else v - 1
  wf := mkQ_wf _ _ _ (by decide) (by decide)
  bnd := by decide
  nlt v hv := by change v < 4 at hv; show v < 4; exact hv
  kind := by decide
  sd := by decide
  elt := by decide
  eh := by decide
  ea := by decide
  eb := by decide
  ra := by decide
  rb := by decide
  inj _ _ _ _ h := h
  rep_lt := by decide

def trkU5Local : TrkLocalSpin trkU5 where
  Γ := s6_wE5Q
  P := trkU5Pat
  spin := s6_wE5S
  W := s6_wE5
  hin := by decide
  hspin := by decide
  noD4 := by decide

/-- The ends with a local witness here. -/
def trkU6Local : List Skeleton := [trkU5, trkU8, trkU16]

/-- The `USp(6)` ends not covered here (with partner `trkE1` or `trkE4`). -/
def trkU6Open : List Skeleton := ffUSp6.filter fun e => !(trkU6Local.contains e)

theorem trkU6Open_length : trkU6Open.length = 16 := by decide +kernel

theorem trk_U6_split {eb : Skeleton} (h : eb ∈ ffUSp6) : eb ∈ trkU6Open ∨ eb ∈ trkU6Local := by
  by_cases hc : trkU6Local.contains eb = true
  · right; simpa using hc
  · left; exact List.mem_filter.mpr ⟨h, by simpa using hc⟩

/-- **Every trunk with a locally covered `USp(6)` end has a Higgs witness.** -/
theorem trk_U6_local {eb : Skeleton} (h : eb ∈ trkU6Local) {ea : Skeleton} {L : Nat}
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes (trunk ea eb L) fs c) : HasHiggsWitness fs c := by
  simp only [trkU6Local, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact trkU5Local.witness hfs hff hR
  · exact trkU8Local.witness hfs hff hR
  · exact trkU16Local.witness hfs hff hR

end N2.HU
