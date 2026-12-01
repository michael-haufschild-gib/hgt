import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtalePrimitiveRootNeighborhoods
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleTateTwistFreeModule

/-! Sections of a Tate twist are locally multiples of primitive-root
generators. On a nonempty scheme each such generator has exact order q. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace GlobalTheory.EtC

private abbrev twPresheaf (q : ℕ) (i : ℤ) := Scheme.Γ ⋙ twF q i

private def freeSection (q : ℕ) (i : ℤ) (U : Scheme.{0}) :
    (Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) →ₗ[ULift.{1} (ZMod q)] Sec (tw q i) U :=
  ((toSheafify Scheme.etaleTopology (twPresheaf q i)).app (op U)).hom ∘ₗ (twRel q i Γ(U, ⊤)).mkQ

theorem res_twGen {q : ℕ} (i : ℤ) {V U : Scheme.{0}} (g : V ⟶ U)
    (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen i ζ) = twGen i (ζ.map g.appTop.hom) := by
  have h := congrArg (fun f => f.hom (Submodule.Quotient.mk (p := twRel q i Γ(U, ⊤))
    (Finsupp.single ζ 1))) ((toSheafify Scheme.etaleTopology (twPresheaf q i)).naturality g.op)
  change freeSection q i V (Finsupp.mapDomain (Prim.map g.appTop.hom) (Finsupp.single ζ 1)) =
    Sec.res g (twGen i ζ) at h
  rw [Finsupp.mapDomain_single] at h
  exact h.symm

private theorem freeSection_single {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    (ζ : Prim q Γ(U, ⊤)) (c : ULift.{1} (ZMod q)) :
    freeSection q i U (Finsupp.single ζ c) = c.down.val • twGen i ζ := by
  have hc : c = ((c.down.val : ℕ) : ULift.{1} (ZMod q)) := by
    apply ULift.ext
    exact (ZMod.natCast_zmod_val _).symm
  rw [← Finsupp.smul_single_one, map_smul]
  conv_lhs => rw [hc, Nat.cast_smul_eq_nsmul]
  rfl

theorem twGen_pow {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ) (h : ξ.val = ζ.val ^ (a : ZMod q).val) :
    twGen i ξ = ((a ^ i : (ZMod q)ˣ) : ZMod q).val • twGen i ζ := by
  have hq : (Submodule.Quotient.mk (Finsupp.single ξ 1) :
      (Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) ⧸ twRel q i Γ(U, ⊤)) =
      Submodule.Quotient.mk (Finsupp.single ζ (ULift.up ((a ^ i : (ZMod q)ˣ) : ZMod q))) :=
    (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨ζ, ξ, a, h, rfl⟩)
  change ofRings.sec (twF q i) U _ = _
  rw [hq]
  exact freeSection_single i ζ _

private theorem locally_freeSection_mul {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    (ζ : Prim q Γ(U, ⊤)) (f : Prim q Γ(U, ⊤) →₀ ULift.{1} (ZMod q)) :
    Loc U fun V g => ∃ c : ℕ, Sec.res g (freeSection q i U f) = c • Sec.res g (twGen i ζ) := by
  induction f using Finsupp.induction_linear with
  | zero => exact Loc.of_forall fun V g => ⟨0, by rw [(freeSection q i U).map_zero, Sec.res_zero, zero_smul]⟩
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁, hh₁⟩ := h₁
    obtain ⟨S₂, hS₂, hh₂⟩ := h₂
    refine ⟨S₁ ⊓ S₂, Scheme.etaleTopology.intersection_covering hS₁ hS₂, ?_⟩
    intro V g hg
    obtain ⟨c₁, e₁⟩ := hh₁ V g hg.1
    obtain ⟨c₂, e₂⟩ := hh₂ V g hg.2
    exact ⟨c₁ + c₂, by rw [(freeSection q i U).map_add, Sec.res_add, e₁, e₂, add_smul]⟩
  | single ξ b =>
    apply (PrimLoc.locally_pow ζ ξ).imp
    rintro V g ⟨a, ha⟩
    refine ⟨b.down.val * ((a ^ i : (ZMod q)ˣ) : ZMod q).val, ?_⟩
    rw [freeSection_single, Sec.res_nsmul, res_twGen i g ξ, res_twGen i g ζ,
      twGen_pow i (ζ.map g.appTop.hom) (ξ.map g.appTop.hom) a ha, smul_smul]

theorem twSection_locally_mul {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    (ζ : Prim q Γ(U, ⊤)) (y : Sec (tw q i) U) :
    Loc U fun V g => ∃ c : ℕ, Sec.res g y = c • Sec.res g (twGen i ζ) := by
  apply (toSheafify_locally_lifts (twPresheaf q i) U y).bind
  rintro V g ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : freeSection q i V f = Sec.res g y := hx
  apply (locally_freeSection_mul i (ζ.map g.appTop.hom) f).imp
  rintro W k ⟨c, hc⟩
  exact ⟨c, by rw [Sec.res_comp, Sec.res_comp, ← h, res_twGen i g ζ]; exact hc⟩

theorem twSection_locally_generated {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}}
    (y : Sec (tw q i) U) :
    Loc U fun V g => Sec.res g y = 0 ∨ ∃ (ζ : Prim q Γ(V, ⊤)) (c : ℕ), Sec.res g y = c • twGen i ζ := by
  apply (toSheafify_locally_lifts (twPresheaf q i) U y).bind
  rintro V g ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : freeSection q i V f = Sec.res g y := hx
  rcases isEmpty_or_nonempty (Prim q Γ(V, ⊤)) with hP | hP
  · have hf : f = 0 := Finsupp.ext fun ζ => (hP.false ζ).elim
    have hz : (0 : Sec (tw q i) V) = Sec.res g y :=
      ((freeSection q i V).map_zero.symm).trans ((congrArg (freeSection q i V) hf).symm.trans h)
    exact Loc.of_forall fun W k => Or.inl (by rw [Sec.res_comp, ← hz, Sec.res_zero])
  · obtain ⟨ζ⟩ := hP
    apply (locally_freeSection_mul i ζ f).imp
    rintro W k ⟨c, hc⟩
    exact Or.inr ⟨ζ.map k.appTop.hom, c, by rw [Sec.res_comp, ← h, ← res_twGen]; exact hc⟩

theorem dvd_of_twGen_nsmul_eq_zero {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}} [Nonempty U]
    (ζ : Prim q Γ(U, ⊤)) (c : ℕ) (h : c • twGen i ζ = 0) : q ∣ c := by
  let P := twPresheaf q i
  let z : P.obj (op U) := Submodule.Quotient.mk (Finsupp.single ζ 1)
  let x : P.obj (op U) := c • z
  have hzero : ((toSheafify Scheme.etaleTopology P).app (op U)).hom x = 0 :=
    (map_nsmul ((toSheafify Scheme.etaleTopology P).app (op U)).hom c z).trans h
  have hloc := toSheafify_locally_zero P U x hzero
  rw [loc_iff_etale_affine_points U _ (fun V W g k hg => by
    rw [op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hg, map_zero])] at hloc
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨V, g, _, _, ⟨v, _⟩, hg⟩ := hloc u
  haveI : Nontrivial Γ(V, ⊤) := @Scheme.component_nontrivial V ⊤ ⟨⟨v, trivial⟩⟩
  let ξ := ζ.map g.appTop.hom
  have hg' : c • (Submodule.Quotient.mk (Finsupp.single ξ 1) :
      (Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) ⧸ twRel q i Γ(V, ⊤)) = 0 := by
    have hgz := (map_nsmul (P.map g.op).hom c z).symm.trans hg
    have hm : (P.map g.op).hom z = Submodule.Quotient.mk
        (Finsupp.mapDomain (Prim.map g.appTop.hom) (Finsupp.single ζ 1)) := rfl
    rw [hm, Finsupp.mapDomain_single] at hgz
    exact hgz
  let e := TwFree.coordQ q Γ(V, ⊤) i
  have he := congrArg (fun u => e u (TwFree.orb q Γ(V, ⊤) ξ)) hg'
  change (e (c • Submodule.Quotient.mk (Finsupp.single ξ 1))) (TwFree.orb q Γ(V, ⊤) ξ) =
    (e 0) (TwFree.orb q Γ(V, ⊤) ξ) at he
  rw [map_nsmul, map_zero, TwFree.coordQ_mk_single, Finsupp.zero_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, ← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod q)), smul_eq_mul] at he
  have hd := congrArg ULift.down he
  change (c : ZMod q) * ((TwFree.coef q Γ(V, ⊤) ξ ^ i : (ZMod q)ˣ) : ZMod q) = 0 at hd
  exact (ZMod.natCast_eq_zero_iff c q).mp ((Units.isUnit _).mul_left_eq_zero.mp hd)

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.twSection_locally_generated
#print axioms GlobalTheory.EtC.dvd_of_twGen_nsmul_eq_zero
