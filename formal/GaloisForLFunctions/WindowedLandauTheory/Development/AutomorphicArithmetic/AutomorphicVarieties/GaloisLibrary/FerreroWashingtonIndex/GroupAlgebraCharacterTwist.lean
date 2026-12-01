import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Weight each group element by a character before projecting it. -/

noncomputable section

namespace UpperTheory.V.FW

def tw {k G Q : Type} [CommRing k] [CommGroup G] [CommGroup Q] (χ : G →* kˣ) (π : G →* Q) :
    MonoidAlgebra k G →ₐ[k] MonoidAlgebra k Q :=
  MonoidAlgebra.lift k (MonoidAlgebra k Q) G
    { toFun g := MonoidAlgebra.single (π g) (χ g : k)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' a b := by simp [MonoidAlgebra.single_mul_single] }

theorem tw_single {k G Q : Type} [CommRing k] [CommGroup G] [CommGroup Q] (χ : G →* kˣ) (π : G →* Q) (g : G) (a : k) :
    tw χ π (MonoidAlgebra.single g a) = MonoidAlgebra.single (π g) (a * χ g) := by
  simp [tw]

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.tw_single
