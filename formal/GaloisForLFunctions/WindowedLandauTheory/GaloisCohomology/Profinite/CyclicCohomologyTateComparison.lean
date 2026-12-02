import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.PeriodicCohomologyProducts
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-! The cyclic resolution identifies positive-degree cohomology with
the two periodic kernel-mod-image groups used in Herbrand quotients. -/

noncomputable section

namespace GroundTheory.GroupCoh

open CategoryTheory GroundTheory.Global Rep.FiniteCyclicGroup

variable {k G : Type} [CommRing k] [CommGroup G] [Fintype G]

private def linearKernelEquiv {V : Type} [AddCommGroup V] [Module k V]
    (d : V →ₗ[k] V) (f : V →+ V) (h : d.toAddMonoidHom = f) :
    f.ker ≃+ LinearMap.ker d where
  toFun x := ⟨x.val, by
    change d.toAddMonoidHom x.val = 0
    rw [h]
    exact AddMonoidHom.mem_ker.mp x.2⟩
  invFun y := ⟨y.val, by
    change f y.val = 0
    rw [← h]
    exact LinearMap.mem_ker.mp y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

variable (A : Rep k G) (σ : G) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)

private theorem coe_subHom :
    (Rep.applyAsHom A σ - 𝟙 A).hom.toLinearMap.toAddMonoidHom = cycSubOne A.ρ σ := by
  exact AddMonoidHom.ext fun x => by rw [cycSubOne_apply]; rfl

private theorem coe_normHom :
    A.norm.hom.toLinearMap.toAddMonoidHom = cycNorm A.ρ :=
  rfl

def cycTateZeroEquivGroupCohomologyEven (n : ℕ) [NeZero n] (hn : Even n) :
    CycTateZero A.ρ σ ≃+ groupCohomology A n := by
  let e := linearKernelEquiv _ _ (coe_subHom A σ)
  let π := groupCohomologyπEven A σ hσ n hn
  have hπ : Function.Surjective π := (ModuleCat.epi_iff_surjective π).mp inferInstance
  let f := π.hom.toAddMonoidHom.comp e.toAddMonoidHom
  apply kerModRangeEquivOfSurjective f (hπ.comp e.surjective)
  intro x
  change groupCohomologyπEven A σ hσ n hn (e x) = 0 ↔ (x : A) ∈ (cycNorm A.ρ).range
  rw [groupCohomologyπEven_eq_zero_iff]
  change (x : A) ∈ LinearMap.range A.norm.hom.toLinearMap ↔ (x : A) ∈ (cycNorm A.ρ).range
  rw [← coe_normHom]
  rfl

def cycTateNegOneEquivGroupCohomologyOdd (n : ℕ) (hn : Odd n) :
    CycTateNegOne A.ρ σ ≃+ groupCohomology A n := by
  let e := linearKernelEquiv _ _ (coe_normHom A)
  let π := groupCohomologyπOdd A σ hσ n hn
  have hπ : Function.Surjective π := (ModuleCat.epi_iff_surjective π).mp inferInstance
  let f := π.hom.toAddMonoidHom.comp e.toAddMonoidHom
  apply kerModRangeEquivOfSurjective f (hπ.comp e.surjective)
  intro x
  change groupCohomologyπOdd A σ hσ n hn (e x) = 0 ↔ (x : A) ∈ (cycSubOne A.ρ σ).range
  rw [groupCohomologyπOdd_eq_zero_iff]
  change (x : A) ∈ LinearMap.range (Rep.applyAsHom A σ - 𝟙 A).hom.toLinearMap ↔
    (x : A) ∈ (cycSubOne A.ρ σ).range
  rw [← coe_subHom]
  rfl

abbrev cycTateZeroEquivGroupCohomologyTwo :
    CycTateZero A.ρ σ ≃+ groupCohomology A 2 :=
  cycTateZeroEquivGroupCohomologyEven A σ hσ 2 even_two

abbrev cycTateNegOneEquivGroupCohomologyOne :
    CycTateNegOne A.ρ σ ≃+ groupCohomology A 1 :=
  cycTateNegOneEquivGroupCohomologyOdd A σ hσ 1 odd_one

include hσ in
theorem isZero_groupCohomology_of_cyclicTate
    [Subsingleton (CycTateZero A.ρ σ)] [Subsingleton (CycTateNegOne A.ρ σ)]
    (n : ℕ) [NeZero n] : Limits.IsZero (groupCohomology A n) := by
  rcases Nat.even_or_odd n with h | h
  · letI := (cycTateZeroEquivGroupCohomologyEven A σ hσ n h).symm.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  · letI := (cycTateNegOneEquivGroupCohomologyOdd A σ hσ n h).symm.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

end GroundTheory.GroupCoh

#print axioms GroundTheory.GroupCoh.cycTateZeroEquivGroupCohomologyTwo
#print axioms GroundTheory.GroupCoh.cycTateNegOneEquivGroupCohomologyOne
#print axioms GroundTheory.GroupCoh.isZero_groupCohomology_of_cyclicTate
