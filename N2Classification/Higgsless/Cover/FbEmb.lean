import N2Classification.Higgsless.Cover.TrunkEnds
import N2Classification.Higgsless.Cover.TrunkLocal

/-!
# Weak skeleton embeddings (`fb_`)

`FbEmb s t`: an injective map of the nodes and edges of `s` into `t` preserving **kinds and
residuals** (not the labels, which play no role in `Realizes`), edges possibly reversed (`fl`).
Residuals need to agree only where the source residual is positive (only there can a pattern
put a virtual leaf).  `SkMap` (`Cover/TrunkLeaf.lean`) needs the full node, labels included; the skeleta of `ub-finA`
(`Cover/FinIrrFam.lean`) use other labels than the catalogue ends (`usp6Ends`), hence this version.

* `LPat.fbmap`, `TrkPat.fbmap`: transport of placed patterns;
* `TkEnd.fbWitness`, `TrkLocalSpin.fbWitness`: an end witness on `tkX eb` (resp. `eb`) gives a
  witness for every skeleton into which `tkX eb` (resp. `eb`) embeds.
-/

namespace N2.HU
open N2.HW Semisimple Catalogue Higgsless

/-- The image of an edge (reversed if `f`). -/
def fbImgE (ι : Nat → Nat) (f : Bool) (E : Edge) : Edge :=
  if f then ⟨ι E.b, ι E.a, E.rb, E.ra, E.half⟩ else ⟨ι E.a, ι E.b, E.ra, E.rb, E.half⟩

/-- **Weak skeleton embedding.** -/
structure FbEmb (s t : Skeleton) where
  ι : Nat → Nat
  κ : Nat → Nat
  fl : Nat → Bool
  nlt : ∀ i < s.nodes.length, ι i < t.nodes.length
  kind : ∀ i < s.nodes.length, kindAt t (ι i) = kindAt s i
  res : ∀ i < s.nodes.length, (s.nodes.getD i dfltNode).residual ≠ 0 →
    (t.nodes.getD (ι i) dfltNode).residual = (s.nodes.getD i dfltNode).residual
  ιinj : ∀ i < s.nodes.length, ∀ j < s.nodes.length, ι i = ι j → i = j
  elt : ∀ k < s.edges.length, κ k < t.edges.length
  edge : ∀ k < s.edges.length, t.edges.getD (κ k) dE = fbImgE ι (fl k) (s.edges.getD k dE)
  κinj : ∀ k < s.edges.length, ∀ k' < s.edges.length, κ k = κ k' → k = k'

namespace LPat
variable {s t : Skeleton} {Γ : OSQ} (P : LPat s Γ) (M : FbEmb s t)

/-- **Transport along a weak embedding.** -/
def fbmap : LPat t Γ where
  nV := P.nV
  τ v := M.ι (P.τ v)
  virt := P.virt
  σ e := M.κ (P.σ e)
  fwd e := xor (P.fwd e) (M.fl (P.σ e))
  ρ := P.ρ
  rep := P.rep
  wf := P.wf
  bnd := P.bnd
  vdim := P.vdim
  nlt v hv hr := M.nlt _ (P.nlt v hv hr)
  kind v hv hr := by rw [M.kind _ (P.nlt v hv hr)]; exact P.kind v hv hr
  sd := P.sd
  elt e he hr := M.elt _ (P.elt e he hr)
  eh e he hr := by
    rw [M.edge _ (P.elt e he hr)]; unfold fbImgE; split <;> exact P.eh e he hr
  ea e he hr := by
    rw [M.edge _ (P.elt e he hr)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]; rw [P.ea e he hr]
    · simp only [if_true, Bool.xor_true]; rw [P.eb e he hr]; cases P.fwd e <;> rfl
  eb e he hr := by
    rw [M.edge _ (P.elt e he hr)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]; rw [P.eb e he hr]
    · simp only [if_true, Bool.xor_true]; rw [P.ea e he hr]; cases P.fwd e <;> rfl
  ra e he hr := by
    rw [M.edge _ (P.elt e he hr)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]
      rw [M.kind _ (P.ea_lt he hr)]; exact P.ra e he hr
    · simp only [if_true, Bool.xor_true]
      rw [M.kind _ (P.eb_lt he hr)]
      obtain ⟨ρ', h1, h2⟩ := P.rb e he hr
      exact ⟨ρ', h1, by rw [h2]; cases P.fwd e <;> rfl⟩
  rb e he hr := by
    rw [M.edge _ (P.elt e he hr)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]
      rw [M.kind _ (P.eb_lt he hr)]; exact P.rb e he hr
    · simp only [if_true, Bool.xor_true]
      rw [M.kind _ (P.ea_lt he hr)]
      obtain ⟨ρ', h1, h2⟩ := P.ra e he hr
      exact ⟨ρ', h1, by rw [h2]; cases P.fwd e <;> rfl⟩
  inj e he e' he' hr hr' h := P.inj e he e' he' hr hr' (M.κinj _ (P.elt e he hr) _ (P.elt e' he' hr') h)
  leaf e he hv := by
    have hn := P.nlt _ (P.bnd e he).2 (P.esp_real he)
    show leafRole (kindAt t (M.ι _)) = _ ∧ tk_leafOK (kindAt t (M.ι _))
      (t.nodes.getD (M.ι _) dfltNode).residual = true
    have hl := P.leaf e he hv
    have hpos : (s.nodes.getD (P.τ (Γ.esp e)) dfltNode).residual ≠ 0 := by
      have := hl.2
      unfold tk_leafOK at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega
    rw [M.kind _ hn, M.res _ hn hpos]; exact hl
  leaf_inj e he e' he' hv hv' h :=
    P.leaf_inj e he e' he' hv hv' (M.ιinj _ (P.nlt _ (P.bnd e he).2 (P.esp_real he)) _
      (P.nlt _ (P.bnd e' he').2 (P.esp_real he')) h)
  rep_lt := P.rep_lt

theorem fbmap_single4 (h : P.Single4) : (P.fbmap M).Single4 := by
  intro v hv e he e' he' hc
  apply h v hv e he e' he'
  have hvr : P.virt v = false := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.1.1.1.1
  have hk : kindAt t (M.ι (P.τ v)) = kindAt s (P.τ v) := M.kind _ (P.nlt v hv hvr)
  have hc' : (!(P.fbmap M).virt v && kindAt t (M.ι (P.τ v)) == .fac (.D 4) &&
      !P.virt (Γ.eso e) && !P.virt (Γ.eso e') &&
      (Γ.eso e == v || Γ.esp e == v) && (Γ.eso e' == v || Γ.esp e' == v)) = true := hc
  rw [hk] at hc'
  exact hc'

theorem fbmap_snOK {std : Nat → Bool} {sn : SNode} (h : P.SnOK std sn) : (P.fbmap M).SnOK std sn := by
  obtain ⟨hne, hnd, hlt, hiff, hng, hgen⟩ := h
  have hc0 := c0_mem sn hne
  have hc0r := (hiff _ (hlt _ hc0)).mp hc0
  refine ⟨hne, hnd, hlt, fun v hv => ?_, ?_, hgen⟩
  · rw [hiff v hv]
    show _ ↔ (P.virt v = false ∧ std v = false ∧ M.ι (P.τ v) = M.ι (P.τ (sn.c 0)))
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, M.ιinj _ (P.nlt v hv h1) _ (P.nlt _ (hlt _ hc0) hc0r.1) h3⟩
  · show ∀ f ∈ kindFacs (kindAt t (M.ι (P.τ (sn.c 0)))), ng f ≤ sn.ng
    rw [M.kind _ (P.nlt _ (hlt _ hc0) hc0r.1)]; exact hng

end LPat

/-- **A `TkEnd` transported along a weak embedding of `tkX eb`.** -/
theorem TkEnd.fbWitness {eb t : Skeleton} (T : TkEnd eb) (M : FbEmb (tkX eb) t)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D, hD⟩ := tk_realData hR
  exact (T.P.fbmap M).exWitness D hfs hff hD ((T.P.fbmap M).uni_of_single D (T.P.fbmap_single4 M T.single))
    T.W (fun sn h => T.P.fbmap_snOK M (T.hsn sn h)) T.hcov

namespace TrkPat
variable {s t : Skeleton} {Γ : OSQ} (P : TrkPat s Γ) (M : FbEmb s t)

theorem ea_lt' {e : Nat} (he : e < Γ.ne) : (s.edges.getD (P.σ e) dE).a < s.nodes.length := by
  rw [P.ea e he]; split
  · exact P.nlt _ (P.bnd e he).1
  · exact P.nlt _ (P.bnd e he).2

theorem eb_lt' {e : Nat} (he : e < Γ.ne) : (s.edges.getD (P.σ e) dE).b < s.nodes.length := by
  rw [P.eb e he]; split
  · exact P.nlt _ (P.bnd e he).2
  · exact P.nlt _ (P.bnd e he).1

/-- **Transport of a `TrkPat` along a weak embedding.** -/
def fbmap : TrkPat t Γ where
  nV := P.nV
  τ v := M.ι (P.τ v)
  σ e := M.κ (P.σ e)
  fwd e := xor (P.fwd e) (M.fl (P.σ e))
  ρ := P.ρ
  rep := P.rep
  wf := P.wf
  bnd := P.bnd
  nlt v hv := M.nlt _ (P.nlt v hv)
  kind v hv := by rw [M.kind _ (P.nlt v hv)]; exact P.kind v hv
  sd := P.sd
  elt e he := M.elt _ (P.elt e he)
  eh e he := by rw [M.edge _ (P.elt e he)]; unfold fbImgE; split <;> exact P.eh e he
  ea e he := by
    rw [M.edge _ (P.elt e he)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]; rw [P.ea e he]
    · simp only [if_true, Bool.xor_true]; rw [P.eb e he]; cases P.fwd e <;> rfl
  eb e he := by
    rw [M.edge _ (P.elt e he)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]; rw [P.eb e he]
    · simp only [if_true, Bool.xor_true]; rw [P.ea e he]; cases P.fwd e <;> rfl
  ra e he := by
    rw [M.edge _ (P.elt e he)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]
      rw [M.kind _ (P.ea_lt' he)]; exact P.ra e he
    · simp only [if_true, Bool.xor_true]
      rw [M.kind _ (P.eb_lt' he)]
      obtain ⟨ρ', h1, h2⟩ := P.rb e he
      exact ⟨ρ', h1, by rw [h2]; cases P.fwd e <;> rfl⟩
  rb e he := by
    rw [M.edge _ (P.elt e he)]; unfold fbImgE
    cases hf : M.fl (P.σ e)
    · simp only [Bool.false_eq_true, if_false, Bool.xor_false]
      rw [M.kind _ (P.eb_lt' he)]; exact P.rb e he
    · simp only [if_true, Bool.xor_true]
      rw [M.kind _ (P.ea_lt' he)]
      obtain ⟨ρ', h1, h2⟩ := P.ra e he
      exact ⟨ρ', h1, by rw [h2]; cases P.fwd e <;> rfl⟩
  inj e he e' he' h := P.inj e he e' he' (M.κinj _ (P.elt e he) _ (P.elt e' he') h)
  rep_lt := P.rep_lt

end TrkPat

/-- **A `TrkLocalSpin` end transported along a weak embedding of `eb`.** -/
theorem TrkLocalSpin.fbWitness {eb t : Skeleton} (T : TrkLocalSpin eb) (M : FbEmb eb t)
    {fs : List Factor} {c : List SHyper} (hfs : ∀ f ∈ fs, f.Adm) (hff : FlavorFree fs c)
    (hR : Realizes t fs c) : HasHiggsWitness fs c := by
  obtain ⟨D⟩ := realData_of hR
  have hu := (T.P.fbmap M).uni_of_noD4 D (fun v hv => by
    show kindAt t (M.ι (T.P.τ v)) ≠ _
    rw [M.kind _ (T.P.nlt v hv)]; exact T.noD4 v hv)
  exact (T.P.fbmap M).spinWitness D hfs hff hu T.W T.hin T.hspin

end N2.HU
