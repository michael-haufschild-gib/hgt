import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicClassGroupAction

/-! Cyclotomic conjugation on integers and prime ideals. -/

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace UpperTheory.V.Stick

variable (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]

def sgO (b : (ZMod M)ˣ) : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (sg M K b).toRingEquiv

theorem sgO_apply (b : (ZMod M)ˣ) {x : 𝓞 K} (hx : x ^ M = 1) : sgO M K b x = x ^ (b : ZMod M).val := by
  apply Subtype.ext
  exact sg_apply M K b (x := x.1) (congrArg Subtype.val hx)

def conjI (P : Ideal (𝓞 K)) (b : (ZMod M)ˣ) : Ideal (𝓞 K) := P.comap (sgO M K b)

theorem mem_conjI (P : Ideal (𝓞 K)) (b : (ZMod M)ˣ) (x : 𝓞 K) : x ∈ conjI M K P b ↔ sgO M K b x ∈ P := Iff.rfl

theorem idMap_inv (I : nonZeroDivisors (Ideal (𝓞 K))) (b : (ZMod M)ˣ) :
    (ClassGroup.mapNonzeroIdeal (RingOfIntegers.mapRingEquiv (sg M K b)⁻¹.toRingEquiv) I).1 = conjI M K I.1 b :=
  Ideal.map_symm (sgO M K b)

omit [NeZero M] in

def carry (a b : ZMod M) : ℕ := if M ≤ a.val + b.val then 1 else 0

end UpperTheory.V.Stick

#print axioms UpperTheory.V.Stick.sgO_apply
#print axioms UpperTheory.V.Stick.idMap_inv
