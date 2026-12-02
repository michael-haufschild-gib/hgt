import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IntegralSemilocalUnitActions
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionValuativeExtension
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.InfiniteCompletionHerbrandQuotient
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicTateMultiplicativeOrbits
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicTateChangeOfGroup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedIntegralTateGroups

/-! Each full semilocal unit group has Herbrand quotient equal to the
degree of a completion. Integral units over an unramified finite
place have trivial cyclic Tate groups. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain IdeleGroup GroundTheory.Global GroundTheory.LocalField
open scoped Pointwise NumberField.LiesOver ValuativeRel
open scoped GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver
open scoped GlobalTheory.CompanionTheory.LocalField

private abbrev pullbackMulDistribAction {D G U V : Type*} [Group D] [Group G] [Monoid U]
    [Monoid V] [MulDistribMulAction G V] (e : D →* G) (f : U ≃* V) : MulDistribMulAction D U := by
  letI : MulDistribMulAction D V := MulDistribMulAction.compHom V e
  letI : SMul D U := ⟨fun d x => f.symm (e d • f x)⟩
  exact f.injective.mulDistribMulAction f.toMonoidHom fun d x => f.apply_symm_apply (e d • f x)

private theorem pullbackMulDistribAction_compat {D G U V : Type*} [Group D] [Group G]
    [Monoid U] [Monoid V] [MulDistribMulAction G V] (e : D →* G) (f : U ≃* V) (d : D) (x : U) :
    letI := pullbackMulDistribAction e f
    f (d • x) = e d • f x := by
  exact f.apply_symm_apply (e d • f x)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

private theorem finiteUnitsAbove_smul_one_at (v : HeightOneSpectrum (𝓞 K)) (g : Gal(L/K))
    (x : FiniteUnitsAbove L v) (w : finitePlacesAbove L v) (hw : x w = 1) :
    (g • x) (g • w) = 1 := by
  have hw' : finiteConjugatePlace v g (g • w) = w := by
    simpa only [inv_inv] using (show finiteConjugatePlace v (g⁻¹)⁻¹ (g • w) = w
      from inv_smul_smul g w)
  have hx : x (finiteConjugatePlace v g (g • w)) = 1 := hw'.symm ▸ hw
  apply Units.ext
  rw [coe_finiteUnitsAbove_smul, hx, Units.val_one, map_one, Units.val_one]

private theorem infiniteUnitsAbove_smul_one_at (v : InfinitePlace K) (g : Gal(L/K))
    (x : InfiniteUnitsAbove L v) (w : infinitePlacesAbove L v) (hw : x w = 1) :
    (g • x) (g • w) = 1 := by
  have hw' : infiniteConjugatePlace v g (g • w) = w := by
    simpa only [inv_inv] using (show infiniteConjugatePlace v (g⁻¹)⁻¹ (g • w) = w
      from inv_smul_smul g w)
  have hx : x (infiniteConjugatePlace v g (g • w)) = 1 := hw'.symm ▸ hw
  apply Units.ext
  rw [coe_infiniteUnitsAbove_smul, hx, Units.val_one, map_one, Units.val_one]

theorem cycHerbrand_finiteUnitsAbove_eq_degree (v : HeightOneSpectrum (𝓞 K))
    (w : finitePlacesAbove L v) {σ : Gal(L/K)} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    cycHerbrand (Representation.ofMulDistribMulAction Gal(L/K) (FiniteUnitsAbove L v)) σ =
      Module.finrank (v.adicCompletion K) (w.val.adicCompletion L) := by
  let D := MulAction.stabilizer Gal(L/K) w.val.asIdeal
  let e := decompositionMulEquiv v w.val
  letI : Fintype D := Fintype.ofFinite _
  letI := MulDistribMulAction.compHom (w.val.adicCompletion L)ˣ e.toMonoidHom
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := D)
  have hcompat (d : D) (x : FiniteUnitsAbove L v) : ((d.val : Gal(L/K)) • x) w = d • x w :=
    Units.ext (coe_finiteUnitsAbove_stabilizer v w d x)
  rw [cycHerbrand_mulOrbit (finiteUnitsAbove_smul_one_at v) w D (mem_finiteStabilizer_iff v w)
    hcompat σ hσ τ hτ]
  let W := w.val.adicCompletion L
  let H := Gal(W/v.adicCompletion K)
  let ρD := Representation.ofMulDistribMulAction D Wˣ
  let ρH := Representation.ofMulDistribMulAction H Wˣ
  have hcomm (d : D) (x : Additive Wˣ) : ρD d x = ρH (e d) x := rfl
  rw [(cycHerbrand_eq_of_mulEquiv (ρ' := ρD) (ρ := ρH) e
    (AddEquiv.refl _) hcomm τ).2]
  exact (cycHerbrand_units_eq_finrank (mem_zpowers_mulEquiv e hτ)).2

theorem cycHerbrand_infiniteUnitsAbove_eq_degree (v : InfinitePlace K)
    (w : infinitePlacesAbove L v) {σ : Gal(L/K)} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    cycHerbrand (Representation.ofMulDistribMulAction Gal(L/K) (InfiniteUnitsAbove L v)) σ =
      Module.finrank v.Completion w.val.Completion := by
  let D := MulAction.stabilizer Gal(L/K) w.val
  let e := infiniteDecompositionMulEquiv v w.val
  letI : Fintype D := Fintype.ofFinite _
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := D)
  have hcompat (d : D) (x : InfiniteUnitsAbove L v) : ((d.val : Gal(L/K)) • x) w = d • x w :=
    Units.ext (coe_infiniteUnitsAbove_stabilizer v w d x)
  rw [cycHerbrand_mulOrbit (infiniteUnitsAbove_smul_one_at v) w D (mem_infiniteStabilizer_iff v w)
    hcompat σ hσ τ hτ]
  let W := w.val.Completion
  let H := Gal(W/v.Completion)
  let ρD := Representation.ofMulDistribMulAction D Wˣ
  let ρH := Representation.ofMulDistribMulAction H Wˣ
  have hcomm (d : D) (x : Additive Wˣ) : ρD d x = ρH (e d) x := rfl
  rw [(cycHerbrand_eq_of_mulEquiv (ρ' := ρD) (ρ := ρH) e
    (AddEquiv.refl _) hcomm τ).2]
  exact cycHerbrand_infiniteUnits_eq_finrank v w (mem_zpowers_mulEquiv e hτ)

theorem subsingleton_cycTate_integralUnitsAbove (v : HeightOneSpectrum (𝓞 K))
    (w : finitePlacesAbove L v) (he : w.val.asIdeal.ramificationIdx (𝓞 K) = 1)
    {σ : Gal(L/K)} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    Subsingleton (CycTateZero (Representation.ofMulDistribMulAction Gal(L/K) (IntegralUnitsAbove L v)) σ) ∧
    Subsingleton (CycTateNegOne (Representation.ofMulDistribMulAction Gal(L/K) (IntegralUnitsAbove L v)) σ) := by
  let D := MulAction.stabilizer Gal(L/K) w.val.asIdeal
  let e := decompositionMulEquiv v w.val
  let f := integralLocalUnitsEquiv w.val
  letI : Fintype D := Fintype.ofFinite _
  letI := pullbackMulDistribAction e.toMonoidHom f
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := D)
  have hgen := mem_zpowers_mulEquiv e hτ
  letI : IsCyclic Gal(w.val.adicCompletion L/v.adicCompletion K) :=
    isCyclic_of_surjective e.toMonoidHom e.surjective
  have hf (g : Gal(L/K)) (x : IntegralUnitsAbove L v) (u : finitePlacesAbove L v) (hu : x u = 1) :
      (g • x) (g • u) = 1 := by
    apply Subtype.ext
    change integralUnitsAboveIncl v (g • x) (g • u) = _
    rw [integralUnitsAboveIncl_smul]
    exact finiteUnitsAbove_smul_one_at v g (integralUnitsAboveIncl v x) u (congrArg Subtype.val hu)
  have hcompat (d : D) (x : IntegralUnitsAbove L v) : ((d.val : Gal(L/K)) • x) w = d • x w := by
    apply Subtype.ext
    apply Units.ext
    change (integralUnitsAboveIncl v (d.val • x) w : w.val.adicCompletion L) = _
    rw [integralUnitsAboveIncl_smul, coe_finiteUnitsAbove_stabilizer]
    have h := congrArg (fun z : 𝒪[w.val.adicCompletion L]ˣ =>
      ((z : 𝒪[w.val.adicCompletion L]) : w.val.adicCompletion L))
      (pullbackMulDistribAction_compat e.toMonoidHom f d (x w))
    rw [coe_integralLocalUnitsEquiv, coe_smul_integerUnits, coe_integralLocalUnitsEquiv] at h
    exact h.symm
  have hcomm (d : D) (x : Additive (integralLocalUnits w.val)) :
      f.toAdditive (Representation.ofMulDistribMulAction D (integralLocalUnits w.val) d x) =
        Representation.ofMulDistribMulAction Gal(w.val.adicCompletion L/v.adicCompletion K)
          𝒪[w.val.adicCompletion L]ˣ (e d) (f.toAdditive x) :=
    congrArg Additive.ofMul (pullbackMulDistribAction_compat e.toMonoidHom f d x.toMul)
  have he' : ramificationIndex (v.adicCompletion K) (w.val.adicCompletion L) = 1 :=
    (ramificationIndex_adicCompletion v w.val).trans he
  letI := subsingleton_tateZero_integerUnits_of_ramificationIndex_eq_one he'
  letI := subsingleton_tateNegOne_integerUnits_of_ramificationIndex_eq_one he'
  have hc0 : Nat.card (TateZero Gal(w.val.adicCompletion L/v.adicCompletion K)
      𝒪[w.val.adicCompletion L]ˣ) = 1 := Nat.card_unique
  have hc1 : Nat.card (TateNegOne Gal(w.val.adicCompletion L/v.adicCompletion K)
      𝒪[w.val.adicCompletion L]ˣ) = 1 := Nat.card_unique
  have E0 := (cycTateZeroMulOrbitEquiv hf w D (mem_finiteStabilizer_iff v w) hcompat σ hσ τ hτ).trans
    (cycTateZeroEquivOfMulEquiv e f.toAdditive hcomm τ)
  have E1 := (cycTateNegOneMulOrbitEquiv hf w D (mem_finiteStabilizer_iff v w) hcompat σ hσ τ hτ).trans
    (cycTateNegOneEquivOfMulEquiv e f.toAdditive hcomm τ)
  rw [natCard_tateZero_eq hgen, ← Nat.card_congr E0.toEquiv] at hc0
  rw [natCard_tateNegOne_eq hgen, ← Nat.card_congr E1.toEquiv] at hc1
  exact ⟨(Nat.card_eq_one_iff_unique.mp hc0).1, (Nat.card_eq_one_iff_unique.mp hc1).1⟩

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.cycHerbrand_finiteUnitsAbove_eq_degree
#print axioms GlobalTheory.Reciprocity.cycHerbrand_infiniteUnitsAbove_eq_degree
#print axioms GlobalTheory.Reciprocity.subsingleton_cycTate_integralUnitsAbove
