import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.QuasicoherentCohomology.HodgePullbackComposition
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.QuasicoherentCohomology.HodgeTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.EtaleClopenDescent.AffineTraceTower

/-! Pullback along the identity is idempotent by composition
and injective by the degree-one trace identity. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace GlobalTheory.SchemeCohomology

variable {k : Type} [CommRing k] {X : Scheme.{0}}
  {s : X ⟶ Spec (CommRingCat.of k)}

theorem hodgePullback_id (h : (𝟙 X) ≫ s = s) (p q : ℕ) (x : HodgeCohomology s p q) :
    hodgePullback h p q x = x := by
  have hleft : Function.LeftInverse (hodgeTrace h p q) (hodgePullback h p q) := by
    intro z
    have hh := hodgeTrace_hodgePullback_of_trace_one h p q 1
      (fun U hU => by simpa only [Nat.cast_one] using affineSectionTrace_id_one s hU) z
    simpa only [one_nsmul] using hh
  apply hleft.injective
  have hcomp : ((𝟙 X) ≫ (𝟙 X)) ≫ s = s := by simp only [Category.id_comp]
  refine (hodgePullback_comp h h hcomp p q x).trans ?_
  have hc (f g : X ⟶ X) (e : f = g) (hf : f ≫ s = s) (hg : g ≫ s = s) :
      hodgePullback hf p q x = hodgePullback hg p q x := by
    subst g
    rfl
  exact hc _ _ (Category.id_comp (𝟙 X)) hcomp h

end GlobalTheory.SchemeCohomology

#print axioms GlobalTheory.SchemeCohomology.hodgePullback_id
