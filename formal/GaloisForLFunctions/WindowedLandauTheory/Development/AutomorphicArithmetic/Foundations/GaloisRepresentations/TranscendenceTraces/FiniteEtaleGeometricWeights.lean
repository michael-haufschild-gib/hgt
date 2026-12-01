import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.FiniteFlatGeometricWeights
import Mathlib.AlgebraicGeometry.FunctionField

/-! Every point of an étale geometric fibre has multiplicity one. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

private theorem section_isOpenImmersion_of_etale {X Y : Scheme.{0}} (f : X ⟶ Y)
    (s : Y ⟶ X) [Etale f] (h : s ≫ f = 𝟙 Y) : IsOpenImmersion s := by
  have hpb := pullback_lift_diagonal_isPullback s f
  haveI : IsOpenImmersion (pullback.lift (𝟙 Y) s (by simp) : Y ⟶ pullback (s ≫ f) f) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb inferInstance
  haveI : IsIso (s ≫ f) := h.symm ▸ inferInstanceAs (IsIso (𝟙 Y))
  have hs : s = pullback.lift (𝟙 Y) s (by simp) ≫ pullback.snd (s ≫ f) f :=
    (pullback.lift_snd _ _ _).symm
  rw [hs]
  infer_instance

private theorem length_geometricPoint (Ω : Type) [Field Ω] :
    Module.length ((gp Ω).presheaf.stalk (IsLocalRing.closedPoint Ω))
      ((gp Ω).presheaf.stalk (IsLocalRing.closedPoint Ω)) = 1 := by
  have h : (IsLocalRing.closedPoint Ω : gp Ω) = genericPoint (gp Ω) := Subsingleton.elim _ _
  rw [h]
  change Module.length (gp Ω).functionField (gp Ω).functionField = 1
  exact Module.length_eq_one _ _

/-- An étale morphism has reduced geometric fibres. At each geometric point of a
fibre, its section identifies the local ring with the geometric residue field. -/
theorem geometricFibreMultiplicity_etale {Z S : Scheme.{0}} (p : Z ⟶ S) [Etale p] :
    geometricFibreMultiplicity p = Wt.const Z 1 := by
  funext Ω _ _ z
  let r : pullback p (z ≫ p) ⟶ gp Ω := pullback.snd p (z ≫ p)
  let s : gp Ω ⟶ pullback p (z ≫ p) := pullback.lift z (𝟙 _) (Category.id_comp _).symm
  letI : Etale r := inferInstanceAs (Etale (pullback.snd p (z ≫ p)))
  letI : IsOpenImmersion s := section_isOpenImmersion_of_etale r s (pullback.lift_snd _ _ _)
  letI := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion s›).2 (IsLocalRing.closedPoint Ω)
  have h := ringLength_equiv (asIso (s.stalkMap (IsLocalRing.closedPoint Ω))).commRingCatIsoToRingEquiv
  change ((Module.length ((pullback p (z ≫ p)).presheaf.stalk (pt s))
    ((pullback p (z ≫ p)).presheaf.stalk (pt s))).toNat : ℤ) = 1
  exact congrArg (fun i : ℕ∞ => (i.toNat : ℤ)) (h.trans (length_geometricPoint Ω))

theorem isWt_const_one_of_finite_etale {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p] [Etale p] :
    IsWt p (Wt.const Z 1) := by
  rw [← geometricFibreMultiplicity_etale p]
  exact isWt_geometricFibreMultiplicity p

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.isWt_const_one_of_finite_etale
