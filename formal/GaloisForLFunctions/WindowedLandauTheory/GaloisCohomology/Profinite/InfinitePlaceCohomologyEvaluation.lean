import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FinitePlaceCohomologyEvaluation

/-! Restricting to the decomposition group and evaluating at the fixed
infinite place computes the cohomology of the semilocal product. -/

namespace GroundTheory.ProfCoh

open CategoryTheory NumberField InfinitePlace GlobalTheory.Reciprocity GroundTheory.Global
open scoped GlobalTheory.Reciprocity NumberField.LiesOver

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] (v : InfinitePlace K) (w : infinitePlacesAbove L v)

private abbrev infinitePlaceRepresentation :=
  Representation.ofMulDistribMulAction Gal(L/K) (InfiniteUnitsAbove L v)

private theorem infiniteUnitsAbove_permutes :
    PermutesFactors (M := fun w : infinitePlacesAbove L v => Additive w.val.Completionˣ)
      (infinitePlaceRepresentation (L := L) v) := by
  intro g f u hf
  change (g • (show InfiniteUnitsAbove L v from f)) (g • u) = 1
  apply Units.ext
  have he : infiniteConjugatePlace v g (g • u) = u := by
    simpa only [inv_inv] using (show infiniteConjugatePlace v (g⁻¹)⁻¹ (g • u) = u
      from inv_smul_smul g u)
  change (f u).toMul = 1 at hf
  let j := infiniteConjugatePlace v g (g • u)
  have hu : (f (infiniteConjugatePlace v g (g • u))).toMul = 1 := he.symm ▸ hf
  rw [coe_infiniteUnitsAbove_smul]
  exact (congrArg (fun a : j.val.Completionˣ => infiniteConjugateMap g (g • u).val a) hu).trans
    (map_one _)

abbrev infinitePlaceGroupHom : Gal(w.val.Completion/v.Completion) →* Gal(L/K) :=
  (MulAction.stabilizer Gal(L/K) w.val).subtype.comp
    (infiniteDecompositionMulEquiv v w.val).symm.toMonoidHom

def infinitePlaceEval :
    Rep.res (infinitePlaceGroupHom v w) (Rep.of (infinitePlaceRepresentation (L := L) v)) ⟶
      galUnitsZ v.Completion w.val.Completion :=
  Rep.ofHom ⟨{ toFun := fun a => Additive.ofMul ((Additive.toMul (α := InfiniteUnitsAbove L v) a) w)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }, fun σ => LinearMap.ext fun a => by
    change Additive (InfiniteUnitsAbove L v) at a
    apply Additive.toMul.injective
    apply Units.ext
    let d := (infiniteDecompositionMulEquiv v w.val).symm σ
    have h := coe_infiniteUnitsAbove_stabilizer v w d a
    exact h.trans (congrArg (fun τ : Gal(w.val.Completion/v.Completion) =>
      τ (a w)) ((infiniteDecompositionMulEquiv v w.val).apply_symm_apply σ))⟩

theorem isIso_infinitePlaceGroupCohomologyEval (n : ℕ) :
    IsIso (groupCohomology.map (infinitePlaceGroupHom v w) (infinitePlaceEval v w) n) := by
  classical
  let ρ : Representation ℤ Gal(L/K) (∀ u : infinitePlacesAbove L v, Additive u.val.Completionˣ) :=
    infinitePlaceRepresentation (L := L) v
  let e := infiniteDecompositionMulEquiv v w.val
  let hρ := infiniteUnitsAbove_permutes (L := L) v
  let hD := mem_infiniteStabilizer_iff v w
  let D := MulAction.stabilizer Gal(L/K) w.val
  have he (d : D) (a : Additive w.val.Completionˣ) : stabRep ρ hρ w D hD d a =
      (galUnitsZ v.Completion w.val.Completion).ρ (e d) a := by
    let x := (Pi.single w a : ∀ u : infinitePlacesAbove L v, Additive u.val.Completionˣ)
    have hx : x w = a := by simp only [x, Pi.single_eq_same]
    have hρd := apply_base_eq_stabRep hρ hD d x
    rw [hx] at hρd
    rw [← hρd]
    apply Additive.toMul.injective
    apply Units.ext
    have h := coe_infiniteUnitsAbove_stabilizer v w d (show InfiniteUnitsAbove L v from x)
    change ((((d.val • (show InfiniteUnitsAbove L v from x)) w) : w.val.Completionˣ) : w.val.Completion) =
      e d ((a.toMul : w.val.Completionˣ) : w.val.Completion)
    exact h.trans (congrArg (fun b : Additive (w.val.Completion)ˣ =>
      e d (b.toMul : w.val.Completion)) hx)
  exact isIso_orbitCohomologyEval_of_mulEquiv hρ hD e _ he (infinitePlaceEval v w) (fun _ => rfl) n

local instance : IsGalois v.Completion w.val.Completion := isGalois_infiniteCompletion v w.val

local instance : IsDiscreteRep (Rep.of (infinitePlaceRepresentation (L := L) v)) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  exact ⟨fun _ => isOpen_discrete _⟩

theorem continuous_infinitePlaceGroupHom : Continuous (infinitePlaceGroupHom v w) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional v.Completion w.val.Completion
  exact continuous_of_discreteTopology

theorem isIso_infinitePlaceCohomologyEval (n : ℕ) :
    IsIso (cohomologyMapAlong (infinitePlaceGroupHom v w) (continuous_infinitePlaceGroupHom v w)
      (infinitePlaceEval v w) n) := by
  letI := krullTopology_discreteTopology_of_finiteDimensional K L
  letI := krullTopology_discreteTopology_of_finiteDimensional v.Completion w.val.Completion
  letI := isIso_infinitePlaceGroupCohomologyEval v w n
  exact isIso_cohomologyMapAlong_of_isIso_groupCohomology _ _ _ n

end

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isIso_infinitePlaceCohomologyEval
