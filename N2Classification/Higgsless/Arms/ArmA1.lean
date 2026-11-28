import N2Classification.Higgsless.Upper.Paper
import N2Classification.Catalogue.Complete
import N2Classification.Higgsless.Single

/-!
# The single-node shape `A_1` (`arm_single`)

A content realising a skeleton whose effective graph is `path 1` (one node, no edge) has one
factor, or two `SU(2)` factors of a virtual `so4` node with node-local hypers only.  The second
case is not charge-connected; the first is `InSingle`, hence `FFSingle` when flavor-free
(`ff_single`).  Used for `arm_hA1` (`Targets/HiggslessArms.lean`).
-/

namespace N2.HU
open Semisimple Catalogue Higgsless Quiver

theorem arm_single {fs : List Factor} {c : List SHyper} {s : Skeleton}
    (hfs : ∀ f ∈ fs, f.Adm) (hconn : ChargeConnected fs c)
    (hv : ∀ h ∈ c, Valid (gaugeOf fs) h) (hc : Conformal (gaugeOf fs) c) (hff : FlavorFree fs c)
    (hS : EffShape s (path 1)) (hR : Realizes s fs c) : InPaperList fs c := by
  obtain ⟨vs, hlen, -, hlt, hall, hadj⟩ := hS
  have hm : (path 1).m = 1 := rfl
  rw [hm] at hlen hadj
  obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
    match vs, hlen with
    | [v], _ => exact ⟨v, rfl⟩
  have hn : s.nodes.length = 1 := by
    have h1 := hlt v (List.mem_singleton_self _)
    have h2 : ∀ j < s.nodes.length, j = v := fun j hj => by simpa using hall j hj
    have := h2 0 (by omega)
    by_cases h : 1 < s.nodes.length
    · have := h2 1 h; omega
    · omega
  have hv0 : v = 0 := by have := hlt v (List.mem_singleton_self _); omega
  subst hv0
  have hA : effAdj s 0 0 = 0 := by
    have := hadj 0 0 (by omega) (by omega)
    simpa [path, Pattern.adj, chainEdges, lsum] using this
  obtain ⟨φ, ψ, hperm, -, hedge, R, Lc, hRe, -, hcp, hLc, -⟩ := hR
  have hfl : facList s φ ψ = nodeFacs s φ ψ 0 := by
    unfold facList; rw [hn]; simp [List.range_succ]
  rw [hfl] at hperm
  by_cases hk : kindAt s 0 = .so4
  · exfalso
    have hl2 : fs.length = 2 := by
      have := hperm.length_eq; simp [nodeFacs, hk] at this; omega
    have hE : s.edges = [] := by
      match hs : s.edges with
      | [] => rfl
      | e :: es =>
        exfalso
        have he := hedge e (by rw [hs]; exact List.mem_cons_self ..)
        have ha : e.a = 0 := by omega
        have hb : e.b = 0 := by omega
        have hw : 0 < skEffW s e := by
          unfold skEffW; split
          · omega
          · split <;> omega
        unfold effAdj at hA; rw [hs] at hA
        simp [lsum, ha, hb] at hA; omega
    have hR0 : R = [] := by rw [hE] at hRe; simpa using hRe
    subst hR0
    simp at hcp
    have key : (1 : Nat) = 0 := by
      refine reach_closed (S := fun x => x = 0) (fun h hh x y hx hy hx0 => ?_)
        (hconn 0 (by omega) 1 (by omega)) rfl
      subst hx0
      obtain ⟨-, a, -, -, hloc⟩ := hLc h (hcp.mem_iff.mp hh)
      have hl := len_gaugeOf fs
      have hylt := charged_lt_len hfs hv hc hh hy
      have h0lt := charged_lt_len hfs hv hc hh hx
      have ya : y = a := Classical.byContradiction fun hne => hy (hloc y (by omega) hne)
      have xa : 0 = a := Classical.byContradiction fun hne => hx (hloc 0 (by omega) hne)
      omega
    omega
  · have hl1 : fs.length = 1 := by
      have := hperm.length_eq; simp [nodeFacs, hk] at this; omega
    exact Or.inl (ff_single hfs (single_of ⟨hfs, hv, hc, hconn⟩ hl1) hff)

end N2.HU
