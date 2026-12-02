import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicProductNorm

/-! The idelic norm sends principal ideles to principal ideles and
therefore descends to idele classes. -/

namespace GlobalTheory.Reciprocity

open NumberField IdeleGroup

noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def ideleClassNorm : IdeleClassGroup L →* IdeleClassGroup K :=
  QuotientGroup.lift (diagonal L).range ((IdeleClassGroup.mk K).comp (ideleNorm (K := K))) <| by
    rintro _ ⟨a, rfl⟩
    change IdeleClassGroup.mk K (ideleNorm (diagonal L a)) = 1
    rw [ideleNorm_diagonal, IdeleClassGroup.mk_diagonal]

@[simp]
theorem ideleClassNorm_mk (x : IdeleGroup L) :
    ideleClassNorm K L (IdeleClassGroup.mk L x) = IdeleClassGroup.mk K (ideleNorm x) :=
  rfl

end

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.ideleClassNorm
