import Mathlib

/-! The rational finite adeles with one prime omitted,
with the restriction and place evaluation maps. -/

noncomputable section

open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct

namespace GlobalTheory.LKTrip

section Adeles

def AwayP (p : ℕ) : Type := {v : HeightOneSpectrum ℤ // v.asIdeal ≠ Ideal.span {(p : ℤ)}}

variable (p : ℕ)

def AfP : Type := Πʳ v : AwayP p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

instance : CommRing (AfP p) := inferInstanceAs <|
  CommRing <| Πʳ v : AwayP p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

instance : TopologicalSpace (AfP p) := inferInstanceAs <|
  TopologicalSpace <| Πʳ v : AwayP p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

instance : IsTopologicalRing (AfP p) :=
  haveI : Fact (∀ v : AwayP p,
      IsOpen (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  RestrictedProduct.isTopologicalRing (fun (v : AwayP p) ↦ v.1.adicCompletion ℚ)

def AfP.restr : FiniteAdeleRing ℤ ℚ →+* AfP p :=
  RestrictedProduct.mapAlongRingHom (fun v : HeightOneSpectrum ℤ ↦ v.adicCompletion ℚ)
    (fun v : AwayP p ↦ v.1.adicCompletion ℚ) Subtype.val Subtype.val_injective.tendsto_cofinite
    (fun _ ↦ RingHom.id _) (Filter.Eventually.of_forall fun _ ↦ Set.mapsTo_id _)

def AfP.diag : ℚ →+* AfP p := (AfP.restr p).comp (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))

instance : Algebra ℚ (AfP p) := (AfP.diag p).toAlgebra

def AfP.eval {p : ℕ} (v : AwayP p) : AfP p →ₐ[ℚ] v.1.adicCompletion ℚ :=
  { RestrictedProduct.evalRingHom (fun v : AwayP p ↦ v.1.adicCompletion ℚ) v with
    commutes' := fun k ↦ DFunLike.congr_fun (RingHom.ext_rat
      ((RestrictedProduct.evalRingHom (fun v : AwayP p ↦ v.1.adicCompletion ℚ) v).comp (algebraMap ℚ (AfP p)))
      (algebraMap ℚ (v.1.adicCompletion ℚ))) k }

end Adeles

end GlobalTheory.LKTrip

#print axioms GlobalTheory.LKTrip.AfP.eval
