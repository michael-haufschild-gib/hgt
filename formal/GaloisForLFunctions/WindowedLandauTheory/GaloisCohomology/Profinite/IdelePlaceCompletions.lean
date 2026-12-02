import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.IdelePlaceProjections
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteNormalIdeleLevels
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisFiniteUnitInflation

/-! The completion and a local algebraic-closure embedding at each place
of a number field inside the algebraic closure of the rationals. -/

noncomputable section

namespace GroundTheory.ProfCoh

open NumberField IsDedekindDomain GroundTheory.Global

variable {K : FiniteSubfield}

abbrev idelePlaceCompletion : IdelePlace K.1 → Type
  | .inl v => v.Completion
  | .inr v => v.adicCompletion K.1

instance (v : IdelePlace K.1) : Field (idelePlaceCompletion v) := by
  rcases v with v | v
  · exact inferInstanceAs (Field v.Completion)
  · exact inferInstanceAs (Field (v.adicCompletion K.1))

instance (v : IdelePlace K.1) : Algebra K.1 (idelePlaceCompletion v) := by
  rcases v with v | v
  · exact inferInstanceAs (Algebra K.1 v.Completion)
  · exact inferInstanceAs (Algebra K.1 (v.adicCompletion K.1))

instance (v : IdelePlace K.1) : CharZero (idelePlaceCompletion v) :=
  charZero_of_injective_algebraMap (algebraMap K.1 (idelePlaceCompletion v)).injective

private def algClosureEmbedding {B L F : Type} [Field B] [Field L] [Field F]
    [Algebra B L] [Algebra B F] [Algebra.IsAlgebraic B L] :
    L →ₐ[B] AlgebraicClosure F := by
  letI : Module.IsTorsionFree B (AlgebraicClosure F) := DivisionSemiring.to_moduleIsTorsionFree
  exact IsAlgClosed.lift

def idelePlaceLocalEmbedding (v : IdelePlace K.1) :
    AlgebraicClosure ℚ →ₐ[K.1] AlgebraicClosure (idelePlaceCompletion v) := by
  letI : Algebra.IsAlgebraic K.1 (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) K.1
  exact algClosureEmbedding (B := K.1) (L := AlgebraicClosure ℚ) (F := idelePlaceCompletion v)

abbrev idelePlaceBrauerGroup (v : IdelePlace K.1) :=
  galoisBrauerGroup (idelePlaceCompletion v) (AlgebraicClosure (idelePlaceCompletion v))

end GroundTheory.ProfCoh
