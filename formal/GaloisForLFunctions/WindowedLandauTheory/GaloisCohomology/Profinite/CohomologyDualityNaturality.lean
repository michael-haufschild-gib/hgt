import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyDualExactness
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCupConnecting
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AdditiveCohomologyMaps

/-! Cohomological evaluation is natural in the coefficients, pairs the
connecting homomorphisms with the opposite sign, and respects finite sums. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory

universe u

attribute [local instance 2000] Rep.hV2

section Additive

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem cohomologyMap_finsetSum {B C : Rep.{u} k G} [IsDiscreteRep B] [IsDiscreteRep C] {ι : Type*}
    (s : Finset ι) (f : ι → (B ⟶ C)) (m : ℕ) :
    cohomologyMap (∑ i ∈ s, f i) m = ∑ i ∈ s, cohomologyMap (f i) m := by
  classical
  induction s using Finset.induction with
  | empty => simp [cohomologyMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cohomologyMap_add, ih]

omit [TopologicalSpace G] [IsTopologicalGroup G] in

theorem dualMap_add (D : Rep.{u} k G) {A B : Rep.{u} k G} (f₁ f₂ : A ⟶ B) :
    dualMap D (f₁ + f₂) = dualMap D f₁ + dualMap D f₂ := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro g
  apply LinearMap.ext
  intro a
  show g ((f₁ + f₂).hom a) = g (f₁.hom a) + g (f₂.hom a)
  rw [Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply, map_add]

omit [TopologicalSpace G] [IsTopologicalGroup G] in

theorem dualMap_finsetSum (D : Rep.{u} k G) {A B : Rep.{u} k G} {ι : Type*} (s : Finset ι)
    (f : ι → (A ⟶ B)) : dualMap D (∑ i ∈ s, f i) = ∑ i ∈ s, dualMap D (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dualMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dualMap_add, ih]

end Additive

section Natural

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m) (t : cohomology D m →+ ZMod n)

theorem cupPairing_evalPairing_cohomologyMap {A B : Rep.{u} k G} [IsDiscreteRep A]
    [IsDiscreteRep B] [IsDiscreteRep (dualRep D A)] [IsDiscreteRep (dualRep D B)] (f : A ⟶ B)
    (x : cohomology A r) (y : cohomology (dualRep D B) s) :
    cupPairing (evalPairing D B) h (cohomologyMap f r x) y =
      cupPairing (evalPairing D A) h x (cohomologyMap (dualMap D f) s y) := by
  have hy : y = cohomologyMap (𝟙 (dualRep D B)) s y := by rw [cohomologyMap_id]; rfl
  have hx : x = cohomologyMap (𝟙 A) r x := by rw [cohomologyMap_id]; rfl
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  rw [cupPairing_cohomologyMap, cupPairing_cohomologyMap, tensorHom_evalPairing]

theorem dualityMap_cohomologyMap {A B : Rep.{u} k G} [IsDiscreteRep A]
    [IsDiscreteRep B] [IsDiscreteRep (dualRep D A)] [IsDiscreteRep (dualRep D B)] (f : A ⟶ B)
    (x : cohomology A r) (y : cohomology (dualRep D B) s) :
    dualityMap D h t B (cohomologyMap f r x) y =
      dualityMap D h t A x (cohomologyMap (dualMap D f) s y) := by
  rw [dualityMap_apply, dualityMap_apply, cupPairing_evalPairing_cohomologyMap]

theorem injective_dualityMap_of_sum {J : Type*} [Fintype J] (X : J → Rep.{u} k G)
    [∀ j, IsDiscreteRep (X j)] [∀ j, IsDiscreteRep (dualRep D (X j))] (P : Rep.{u} k G)
    [IsDiscreteRep P] [IsDiscreteRep (dualRep D P)] (i : ∀ j, X j ⟶ P) (p : ∀ j, P ⟶ X j)
    (hsum : ∑ j, p j ≫ i j = 𝟙 P) (hX : ∀ j, Function.Injective (dualityMap D h t (X j))) :
    Function.Injective (dualityMap D h t P) := by

  have hdecomp : ∀ x : cohomology P r,
      x = ∑ j, cohomologyMap (i j) r (cohomologyMap (p j) r x) := by
    intro x
    have e := congrArg (fun φ => (cohomologyMap φ r).hom x) hsum
    simp only [cohomologyMap_finsetSum, cohomologyMap_id, cohomologyMap_comp, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] at e
    exact e.symm
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hj : ∀ j, cohomologyMap (p j) r x = 0 := by
    intro j
    apply hX j
    rw [map_zero]
    ext y
    rw [AddMonoidHom.zero_apply, dualityMap_cohomologyMap, hx, AddMonoidHom.zero_apply]
  rw [hdecomp x]
  simp [hj]

theorem bijective_dualityMap_of_sum {J : Type*} [Fintype J] (X : J → Rep.{u} k G)
    [∀ j, IsDiscreteRep (X j)] [∀ j, IsDiscreteRep (dualRep D (X j))] (P : Rep.{u} k G)
    [IsDiscreteRep P] [IsDiscreteRep (dualRep D P)] (i : ∀ j, X j ⟶ P) (p : ∀ j, P ⟶ X j)
    (hsum : ∑ j, p j ≫ i j = 𝟙 P) (hX : ∀ j, Function.Bijective (dualityMap D h t (X j))) :
    Function.Bijective (dualityMap D h t P) := by

  have hdual : ∀ y : cohomology (dualRep D P) s,
      ∑ j, cohomologyMap (dualMap D (p j)) s (cohomologyMap (dualMap D (i j)) s y) = y := by
    intro y
    have e := congrArg (fun φ => (cohomologyMap (dualMap D φ) s).hom y) hsum
    simp only [dualMap_finsetSum, dualMap_comp, cohomologyMap_finsetSum, dualMap_id,
      cohomologyMap_id, cohomologyMap_comp, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at e
    exact e
  refine ⟨injective_dualityMap_of_sum D h t X P i p hsum (fun j => (hX j).1), ?_⟩
  intro χ
  choose a ha using fun j => (hX j).2 (χ.comp (cohomologyMap (dualMap D (p j)) s).hom.toAddMonoidHom)
  refine ⟨∑ j, cohomologyMap (i j) r (a j), ?_⟩
  ext y
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  conv_rhs => rw [← hdual y, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dualityMap_cohomologyMap, ha j]
  rfl

end Natural

section Naturality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D] {n : ℕ} {t : cohomology D 2 →+ ZMod n}

theorem dualityMap_δ {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]
    (hS : S.ShortExact) (hT : (dualShortComplex D S).ShortExact) (x : cohomology S.X₃ 0)
    (y : cohomology (dualRep D S.X₁) 1) :
    dualityMap D (rfl : 1 + 1 = 2) t S.X₁ ((δ hS 0 1 rfl).hom x) y =
      -dualityMap D (rfl : 0 + 2 = 2) t S.X₃ x ((δ hT 1 2 rfl).hom y) := by
  rw [dualityMap_apply, dualityMap_apply, ← map_neg]
  congr 1
  have := cupPairing_δ_eq (S := S) (T := dualShortComplex D S) (p := 0) (p' := 1) (q := 1)
    (q' := 2) (n := 2) (evalPairing D S.X₁) (evalPairing D S.X₂) (evalPairing D S.X₃)
    (tensorHom_evalPairing D S.f) (tensorHom_evalPairing D S.g).symm hS hT rfl rfl rfl rfl x y
  simpa only [Nat.zero_add, pow_one, neg_one_smul] using this

end Naturality

end GroundTheory.ProfCoh
