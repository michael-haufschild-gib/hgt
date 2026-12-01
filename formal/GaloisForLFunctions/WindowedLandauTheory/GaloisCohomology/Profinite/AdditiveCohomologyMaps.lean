import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyExactSequence

/-! Cohomology is additive on coefficient maps and takes power maps on units to multiplication. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem cochainsMap_add {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] (f g : A ⟶ B) :
    cochainsMap (f + g) = cochainsMap f + cochainsMap g := by
  ext n c : 3
  apply Subtype.ext
  funext x
  rfl

theorem cohomologyMap_add {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] (f g : A ⟶ B)
    (n : ℕ) : cohomologyMap (f + g) n = cohomologyMap f n + cohomologyMap g n := by
  rw [cohomologyMap, cochainsMap_add]
  exact HomologicalComplex.homologyMap_add _ _ _

theorem cohomologyMap_nsmul {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] (m : ℕ)
    (f : A ⟶ B) (n : ℕ) : cohomologyMap (m • f) n = m • cohomologyMap f n := by
  induction m with
  | zero => simp [cohomologyMap_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, cohomologyMap_add, ih]

theorem cohomologyMap_nsmul_id_apply (A : Rep.{u} k G) [IsDiscreteRep A] (m : ℕ) (n : ℕ)
    (x : cohomology A n) : (cohomologyMap (m • 𝟙 A) n).hom x = m • x := by
  rw [cohomologyMap_nsmul, cohomologyMap_id]
  rfl

theorem nsmul_cohomology_eq_zero (A : Rep.{u} k G) [IsDiscreteRep A] {m : ℕ}
    (hm : ∀ a : A, m • a = 0) (n : ℕ) (x : cohomology A n) : m • x = 0 := by
  have h0 : m • 𝟙 A = 0 := by
    ext a
    exact hm a
  rw [← cohomologyMap_nsmul_id_apply, h0, cohomologyMap_zero]
  rfl


end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyMap_nsmul_id_apply
