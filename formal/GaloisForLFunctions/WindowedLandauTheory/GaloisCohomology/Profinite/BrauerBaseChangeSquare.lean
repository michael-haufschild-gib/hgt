import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerSameBaseEmbedding

/-! Localizing a Brauer class commutes with restriction to a larger
base when the embeddings into the two closures agree. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {K E F F' L M : Type} [Field K] [Field E] [Field F] [Field F'] [Field L] [Field M]
  [Algebra K E] [Algebra K F] [Algebra K F'] [Algebra E F'] [Algebra F F']
  [Algebra K L] [Algebra E L] [Algebra K M] [Algebra E M] [Algebra F M] [Algebra F' M]
  [IsScalarTower K E L] [IsScalarTower K E M] [IsScalarTower K F M] [IsScalarTower K F' M]
  [IsScalarTower E F' M] [IsScalarTower F F' M]
  [IsGalois K L] [IsGalois E L] [IsGalois F M] [IsGalois F' M]

theorem brauerRes_comp_brauerMapAlong (q : L →ₐ[E] M) :
    brauerRes K E L ≫ brauerMapAlong E F' L M q =
      brauerMapAlong K F L M (q.restrictScalars K) ≫ brauerRes F F' M := by
  have left := brauerMapAlong_comp (J := F') (AlgHom.id K L) q
  have right := brauerMapAlong_comp (J := F') (q.restrictScalars K) (AlgHom.id F M)
  change brauerMapAlong K F' L M (q.restrictScalars K) =
    brauerMapAlong K E L L (AlgHom.id K L) ≫ brauerMapAlong E F' L M q at left
  change brauerMapAlong K F' L M (q.restrictScalars K) =
    brauerMapAlong K F L M (q.restrictScalars K) ≫ brauerMapAlong F F' M M (AlgHom.id F M) at right
  rw [brauerMapAlong_id_eq_res] at left right
  exact left.symm.trans right

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerRes_comp_brauerMapAlong
