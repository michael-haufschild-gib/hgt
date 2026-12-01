import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelQuotientVolumeCharacter
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothRepresentationScalarTwist
import Mathlib.Algebra.Group.Units.Hom

/-! The projected inducing group acts on the fibre coinvariants, with
the scalar correction from conjugating the quotient volume. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V) (f : G →* M)

abbrev SplitFibreCoinvariants := Coinvariants (ρ.comp (cellIntersectionToLeft P f.ker 1))

def splitFibreCoinvariantAction : Representation ℂ P (SplitFibreCoinvariants P ρ f) where
  toFun g := coinvariantsNormalizerTransform (cellIntersection P f.ker 1)
    (ρ.comp (cellIntersectionToLeft P f.ker 1)) (kernelConjugation f g.val)
    (map_kernelFibreGroup_conjugation P f g) (ρ g)
    (kernelFibreRep_coefficients_conjugation P ρ f g)
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ z
    simp only [coinvariantsNormalizerTransform, Coinvariants.lift_mk, LinearMap.comp_apply,
      map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ z
    simp only [Module.End.mul_apply, coinvariantsNormalizerTransform, Coinvariants.lift_mk,
      LinearMap.comp_apply, map_mul]

@[simp]
theorem splitFibreCoinvariantAction_mk (g : P) (v : V) :
    splitFibreCoinvariantAction P ρ f g (Coinvariants.mk _ v) = Coinvariants.mk _ (ρ g v) :=
  rfl

theorem splitFibreCoinvariantAction_smooth
    (hρ : ∀ v : V, IsOpen {g : P | ρ g v = v}) (z : SplitFibreCoinvariants P ρ f) :
    IsOpen {g : P | splitFibreCoinvariantAction P ρ f g z = z} := by
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ z
  apply (splitFibreCoinvariantAction P ρ f).isOpen_vectorStabilizer_of_open_subgroup
    (H := ρ.vectorStabilizer v) (hρ v)
  intro g hg
  rw [splitFibreCoinvariantAction_mk, show ρ g v = v from hg]

theorem isOpen_kernelQuotientVolumeCharacter_ker (K : CompactOpenSubgroup f.ker) :
    IsOpen ((kernelQuotientVolumeCharacter P f K).toHomUnits.ker : Set P) := by
  let H := (Subgroup.normalizer (K.val.toSubgroup.map f.ker.subtype : Set G)).comap P.subtype
  have hH : IsOpen (H : Set P) :=
    (isOpen_normalizer_kernelCompactOpen f K).preimage continuous_subtype_val
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset (hH.mem_nhds (show (1 : P) ∈ H from one_mem H)) ?_
  intro g hg
  change (kernelQuotientVolumeCharacter P f K).toHomUnits g = 1
  apply Units.ext
  rw [Units.val_one]
  change (quotientRelativeVolume _ _ (conjugateKernelCompactOpen f g.val K).val.toSubgroup : ℂ) = 1
  have hg' : g.val ∈ Subgroup.normalizer (K.val.toSubgroup.map f.ker.subtype : Set G) := hg
  have he : conjugateKernelCompactOpen f g.val K = K :=
    conjugateKernelCompactOpen_eq_of_mem_normalizer f K hg'
  rw [he, quotientRelativeVolume_self, Complex.ofReal_one]

variable [TopologicalSpace M] (s : M →* G)

def splitInductionFibreCoefficients (K : CompactOpenSubgroup f.ker) :
    Representation ℂ (P.comap s) (SplitFibreCoinvariants P ρ f) :=
  ((splitFibreCoinvariantAction P ρ f).scalarTwist
    (kernelQuotientVolumeCharacter P f K).toHomUnits).comp (MonoidHom.subgroupComap s P)

theorem splitInductionFibreCoefficients_smooth
    (K : CompactOpenSubgroup f.ker) (hρ : ∀ v : V, IsOpen {g : P | ρ g v = v})
    (hsec : Continuous s) (z : SplitFibreCoinvariants P ρ f) :
    IsOpen {m : P.comap s | splitInductionFibreCoefficients P ρ f s K m z = z} :=
  (scalarTwist_smooth _ (splitFibreCoinvariantAction_smooth P ρ f hρ)
    _ (isOpen_kernelQuotientVolumeCharacter_ker P f K) z).preimage
      ((hsec.comp continuous_subtype_val).subtype_mk _)

end Representation

#print axioms Representation.splitInductionFibreCoefficients_smooth
