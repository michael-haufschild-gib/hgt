import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OrbitCohomologyGroupTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.SemilocalDecompositionActions

/-! The finite semilocal cohomology comparison is restriction to the
decomposition group followed by evaluation on its fixed place. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField IsDedekindDomain GlobalTheory.Reciprocity GroundTheory.Global
open scoped Pointwise GlobalTheory.Reciprocity GlobalTheory.Reciprocity.AdicLiesOver

noncomputable section

section Comparison

variable {k G H : Type} [CommRing k] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  {A : Rep k G} {B : Rep k H} [IsDiscreteRep A] [IsDiscreteRep B]

theorem isIso_cohomologyMapAlong_of_isIso_groupCohomology
    [DiscreteTopology G] [DiscreteTopology H] (r : H →* G) (hr : Continuous r)
    (f : Rep.res r A ⟶ B) (n : ℕ) [IsIso (groupCohomology.map r f n)] :
    IsIso (cohomologyMapAlong r hr f n) := by
  let eA := cohomologyIsoGroupCohomology A n
  let eB := cohomologyIsoGroupCohomology B n
  have h : cohomologyMapAlong r hr f n ≫ eB.hom = eA.hom ≫ groupCohomology.map r f n :=
    cohomologyMapAlong_comp_homologyMap_cochainsComplexι r hr f n
  haveI : IsIso (cohomologyMapAlong r hr f n ≫ eB.hom) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _ eB.hom

end Comparison

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : finitePlacesAbove L v)

private abbrev finitePlaceRepresentation :=
  Representation.ofMulDistribMulAction Gal(L/K) (FiniteUnitsAbove L v)

private theorem finiteUnitsAbove_permutes :
    PermutesFactors (M := fun w : finitePlacesAbove L v => Additive (w.val.adicCompletion L)ˣ)
      (finitePlaceRepresentation (L := L) v) := by
  intro g f u hf
  change (g • (show FiniteUnitsAbove L v from f)) (g • u) = 1
  apply Units.ext
  have he : finiteConjugatePlace v g (g • u) = u := by
    simpa only [inv_inv] using (show finiteConjugatePlace v (g⁻¹)⁻¹ (g • u) = u
      from inv_smul_smul g u)
  change (f u).toMul = 1 at hf
  let j := finiteConjugatePlace v g (g • u)
  have hu : (f (finiteConjugatePlace v g (g • u))).toMul = 1 := he.symm ▸ hf
  rw [coe_finiteUnitsAbove_smul]
  exact (congrArg (fun a : (j.val.adicCompletion L)ˣ => finiteConjugateMap g (g • u).val a) hu).trans
    (map_one _)

abbrev finitePlaceGroupHom : Gal(w.val.adicCompletion L/v.adicCompletion K) →* Gal(L/K) :=
  (MulAction.stabilizer Gal(L/K) w.val.asIdeal).subtype.comp
    (decompositionMulEquiv v w.val).symm.toMonoidHom

def finitePlaceEval :
    Rep.res (finitePlaceGroupHom v w) (Rep.of (finitePlaceRepresentation (L := L) v)) ⟶
      galUnitsZ (v.adicCompletion K) (w.val.adicCompletion L) :=
  Rep.ofHom ⟨{ toFun := fun a => Additive.ofMul ((Additive.toMul (α := FiniteUnitsAbove L v) a) w)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }, fun σ => LinearMap.ext fun a => by
    change Additive (FiniteUnitsAbove L v) at a
    apply Additive.toMul.injective
    apply Units.ext
    let δ := (decompositionMulEquiv v w.val).symm σ
    have h := coe_finiteUnitsAbove_stabilizer v w δ a
    exact h.trans (congrArg (fun τ : Gal(w.val.adicCompletion L/v.adicCompletion K) =>
      τ (a w)) ((decompositionMulEquiv v w.val).apply_symm_apply σ))⟩

theorem isIso_finitePlaceGroupCohomologyEval (n : ℕ) :
    IsIso (groupCohomology.map (finitePlaceGroupHom v w) (finitePlaceEval v w) n) := by
  classical
  let ρ : Representation ℤ Gal(L/K) (∀ u : finitePlacesAbove L v, Additive (u.val.adicCompletion L)ˣ) :=
    finitePlaceRepresentation (L := L) v
  let D := MulAction.stabilizer Gal(L/K) w.val.asIdeal
  let e := decompositionMulEquiv v w.val
  let hρ := finiteUnitsAbove_permutes (L := L) v
  let hD := mem_finiteStabilizer_iff v w
  let B := galUnitsZ (v.adicCompletion K) (w.val.adicCompletion L)
  have he (d : D) (a : Additive (w.val.adicCompletion L)ˣ) :
      stabRep ρ hρ w D hD d a = B.ρ (e d) a := by
    let x := (Pi.single w a : ∀ u : finitePlacesAbove L v, Additive (u.val.adicCompletion L)ˣ)
    have hx : x w = a := by simp only [x, Pi.single_eq_same]
    have hρd := apply_base_eq_stabRep hρ hD d x
    rw [hx] at hρd
    rw [← hρd]
    apply Additive.toMul.injective
    apply Units.ext
    have h := coe_finiteUnitsAbove_stabilizer v w d (show FiniteUnitsAbove L v from x)
    change ((((d.val • (show FiniteUnitsAbove L v from x)) w) : (w.val.adicCompletion L)ˣ) : (w.val.adicCompletion L)) =
      e d ((a.toMul : (w.val.adicCompletion L)ˣ) : (w.val.adicCompletion L))
    exact h.trans (congrArg (fun b : Additive (w.val.adicCompletion L)ˣ =>
      e d (b.toMul : w.val.adicCompletion L)) hx)
  exact isIso_orbitCohomologyEval_of_mulEquiv hρ hD e _ he (finitePlaceEval v w) (fun _ => rfl) n

local instance : IsDiscreteRep (Rep.of (finitePlaceRepresentation (L := L) v)) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  exact ⟨fun _ => isOpen_discrete _⟩

theorem continuous_finitePlaceGroupHom : Continuous (finitePlaceGroupHom v w) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional (v.adicCompletion K)
    (w.val.adicCompletion L)
  exact continuous_of_discreteTopology

theorem isIso_finitePlaceCohomologyEval (n : ℕ) :
    IsIso (cohomologyMapAlong (finitePlaceGroupHom v w) (continuous_finitePlaceGroupHom v w)
      (finitePlaceEval v w) n) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  letI := krullTopology_discreteTopology_of_finiteDimensional (v.adicCompletion K)
    (w.val.adicCompletion L)
  letI := isIso_finitePlaceGroupCohomologyEval v w n
  exact isIso_cohomologyMapAlong_of_isIso_groupCohomology _ _ _ n

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isIso_finitePlaceGroupCohomologyEval

#print axioms GroundTheory.ProfCoh.isIso_finitePlaceCohomologyEval
