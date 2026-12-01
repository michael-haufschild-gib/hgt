import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.ComponentGenericPoints
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.FiniteNormalAffineSplittingCover
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.IntegralBranchCountWeights
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.FinitePointMultiplicity

/-! A finite morphism to a normal affine scheme admits a weight
that agrees with geometric fibre multiplicity at the generic point.
Each branch is counted with the multiplicity of its generic image. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

def IsGenericMultiplicityWeight {Z S : Scheme.{0}} (p : Z ⟶ S) (w : Wt Z) : Prop :=
  IsWt p w ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : gp Ω ⟶ Z),
    IsComponentGeneric (pt (z ≫ p)) → w Ω z = geometricFibreMultiplicity p Ω z

theorem exists_genericMultiplicityWeight_of_affine_normal
    (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] [Module.Finite A B] :
    ∃ w, IsGenericMultiplicityWeight (Spec.map (CommRingCat.ofHom (algebraMap A B))) w := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap A B))
  haveI : IsFinite p := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  obtain ⟨T, π, ι, σ, c, hπi, hπs, hι, hσ, hsym, hgen⟩ := exists_integralCover_finiteAlgebra_branches A B
  haveI := hπi
  haveI := hπs
  haveI := hι
  have hk : ∀ s : ↥(Spec (CommRingCat.of B)), ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (y : gp Ω ⟶ Spec (CommRingCat.of B)), pt y = s := fun s => exists_geometricPoint _ s
  choose Ωk fk ak yk hyk using hk
  let key : ↥(Spec (CommRingCat.of B)) → ℤ := fun s => letI := fk s; letI := ak s; geometricFibreMultiplicity p (Ωk s) (yk s)
  let m : ι → ℤ := fun j => key (c j)
  have hm : ∀ j (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : gp Ω ⟶ Spec (CommRingCat.of B)),
      c j = pt z → m j = geometricFibreMultiplicity p Ω z := by
    intro j Ω _ _ z hz
    letI := fk (c j)
    letI := ak (c j)
    exact geometricFibreMultiplicity_pointInvariant p ((hyk (c j)).trans hz)
  have hSy : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x x' : gp Ω ⟶ T), x ≫ π = x' ≫ π →
    ∃ e : ι ≃ ι, ∀ j, x ≫ σ j = x' ≫ σ (e j) ∧ m (e j) = m j := by
    intro Ω _ _ x x' hxx'
    obtain ⟨e, he⟩ := hsym Ω x x' hxx'
    exact ⟨e, fun j => ⟨(he j).1, congrArg key (he j).2⟩⟩
  obtain ⟨w, hw⟩ := exists_weight_of_branch_permutations p π σ m hSy
  refine ⟨w, isWt_of_branch_counts σ m w hσ hw, ?_⟩
  intro Ω _ _ z hz
  obtain ⟨v, hv⟩ := π.surjective (pt (z ≫ p))
  obtain ⟨x, hx, -⟩ := exists_geometric_fibre_lift_of_integral π (z ≫ p) v hv
  have hcount := hw Ω x z hx.symm
  have hbot : (pt (x ≫ π)).asIdeal = ⊥ := by
    rw [hx]
    unfold IsComponentGeneric at hz
    have h0 := hz (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum A) ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le)
    rw [← h0]
  obtain ⟨⟨j0, hj0, huniq⟩, hcj⟩ := hgen Ω x z hx.symm hbot
  have hset : {j | x ≫ σ j = z} = {j0} := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · exact huniq j
    · rintro rfl
      exact hj0
  rw [hcount, hset, finsum_mem_singleton]
  exact hm j0 Ω z (hcj j0 hj0)

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.exists_genericMultiplicityWeight_of_affine_normal
