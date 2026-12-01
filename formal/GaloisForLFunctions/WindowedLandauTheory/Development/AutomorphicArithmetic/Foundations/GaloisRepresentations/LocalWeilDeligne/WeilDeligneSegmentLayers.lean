import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneMonodromyLayers
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSegment
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! For a special tensor of length `n + 1`, the monodromy
endpoint layer at depth `k ≤ n` is the last unramified twist.
At greater depths the layer is zero. -/

noncomputable section

open NumberField IsDedekindDomain Matrix Module Representation TensorProduct
open WindowedLandauTheory.ConjugateSelfDual
open scoped TensorProduct Classical

namespace GlobalTheory.WeilDeligne.WDRep

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private abbrev coordinates (n : ℕ) : V ⊗[ℂ] (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → V) :=
  piScalarRight ℂ ℂ V (Fin n)

private theorem coordinates_monodromy (a : WDRep h V) (ha : a.N = 0) (n : ℕ)
    (x : V ⊗[ℂ] (Fin n → ℂ)) (i : Fin n) :
    coordinates n ((a.tensor (WDRep.sp h n)).N x) i =
      if hi : 1 ≤ i.val then coordinates n x ⟨i.val - 1, by omega⟩ else 0 := by
  rw [WDRep.tensor_N, ha, WDRep.sp_N, LinearMap.rTensor_zero, zero_add]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    split_ifs <;> simp
  | tmul u z =>
    simp only [LinearMap.lTensor_tmul, piScalarRight_apply, piScalarRightHom_tmul, specialShift_apply]
    split_ifs <;> simp

private theorem coordinates_monodromy_pow (a : WDRep h V) (ha : a.N = 0) (n k : ℕ)
    (x : V ⊗[ℂ] (Fin n → ℂ)) (i : Fin n) :
    coordinates n (((a.tensor (WDRep.sp h n)).N ^ k) x) i =
      if hi : k ≤ i.val then coordinates n x ⟨i.val - k, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', End.mul_apply, coordinates_monodromy a ha]
    by_cases h1 : 1 ≤ i.val
    · rw [dif_pos h1, ih]
      by_cases h2 : k + 1 ≤ i.val
      · rw [dif_pos h2, dif_pos (by simp only; omega)]
        apply congrArg (coordinates n x)
        apply Fin.ext
        change i.val - 1 - k = i.val - (k + 1)
        omega
      · rw [dif_neg h2, dif_neg (by simp only; omega)]
    · rw [dif_neg h1, dif_neg (by omega)]

private theorem coordinates_weil (a : WDRep h V) (n : ℕ) (σ : Weil h)
    (x : V ⊗[ℂ] (Fin n → ℂ)) (i : Fin n) :
    coordinates n ((a.tensor (WDRep.sp h n)).ρ σ x) i =
      ((specialEigenvalue w n i : ℂ) ^ deg σ) • a.ρ σ (coordinates n x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]
  | tmul u z =>
    simp only [WDRep.tensor_ρ, TensorProduct.map_tmul, piScalarRight_apply,
      piScalarRightHom_tmul, WDRep.sp_ρ_apply, map_smul, mul_smul]

private theorem coordinate_eq_zero_of_mem_kernel (a : WDRep h V) (ha : a.N = 0) (n : ℕ)
    {x : V ⊗[ℂ] (Fin (n + 1) → ℂ)}
    (hx : (a.tensor (WDRep.sp h (n + 1))).N x = 0) (i : Fin (n + 1)) (hi : i.val < n) :
    coordinates (n + 1) x i = 0 := by
  have he := coordinates_monodromy a ha (n + 1) x ⟨i.val + 1, by omega⟩
  have hpos : 1 ≤ i.val + 1 := by omega
  rw [hx, map_zero, Pi.zero_apply, dif_pos hpos] at he
  have hh : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (Nat.add_sub_cancel _ _)
  rw [hh] at he
  exact he.symm

private def endpointEvaluation (a : WDRep h V) (n k : ℕ) :
    ((a.tensor (WDRep.sp h (n + 1))).monodromyLayer k).toSubmodule →ₗ[ℂ] V :=
  (LinearMap.proj (Fin.last n)).comp
    ((coordinates (n + 1)).toLinearMap.comp ((a.tensor (WDRep.sp h (n + 1))).monodromyLayer k).toSubmodule.subtype)

theorem monodromyLayer_special_equiv (a : WDRep h V) (ha : a.N = 0) {n k : ℕ} (hk : k ≤ n) :
    Nonempty (((a.tensor (WDRep.sp h (n + 1))).monodromyLayer k).toRepresentation.Equiv
      (a.twist (unrChar h (specialEigenvalue w (n + 1) (Fin.last n))) (isSmooth_unrChar h _)).ρ) := by
  let b := a.tensor (WDRep.sp h (n + 1))
  let e := endpointEvaluation a n k
  have hbij : Function.Bijective e := by
    constructor
    · intro v u hvu
      apply Subtype.ext
      apply (coordinates (n + 1)).injective
      funext i
      by_cases hi : i.val < n
      · exact (coordinate_eq_zero_of_mem_kernel a ha n v.prop.1 i hi).trans
          (coordinate_eq_zero_of_mem_kernel a ha n u.prop.1 i hi).symm
      · have he : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        subst i
        exact hvu
    · intro v
      let z := (coordinates (V := V) (n + 1)).symm (Pi.single (⟨n - k, by omega⟩ : Fin (n + 1)) v)
      let x := (b.N ^ k) z
      have hlast : ∀ j : Fin (n + 1), coordinates (n + 1) x j =
          (Pi.single (Fin.last n) v : Fin (n + 1) → V) j := by
        intro j
        change coordinates (n + 1) ((b.N ^ k) z) j = _
        rw [coordinates_monodromy_pow a ha]
        by_cases hj : k ≤ j.val
        · rw [dif_pos hj, LinearEquiv.apply_symm_apply]
          by_cases hEnd : j = Fin.last n
          · subst j
            simp only [Fin.val_last, Pi.single_eq_same]
          · have hdiff : (⟨j.val - k, by omega⟩ : Fin (n + 1)) ≠ ⟨n - k, by omega⟩ := by
              intro he
              apply hEnd
              have hj' := congrArg Fin.val he
              apply Fin.ext
              simp only [Fin.val_last]
              simp only at hj'
              omega
            rw [Pi.single_eq_of_ne hdiff, Pi.single_eq_of_ne hEnd]
        · have hEnd : j ≠ Fin.last n := by
            intro he
            subst j
            exact hj hk
          rw [dif_neg hj, Pi.single_eq_of_ne hEnd]
      have hN : b.N x = 0 := by
        apply (coordinates (n + 1)).injective
        funext i
        rw [coordinates_monodromy a ha, map_zero, Pi.zero_apply]
        split_ifs with h₀
        · rw [hlast, Pi.single_eq_of_ne]
          intro he
          have hi := congrArg Fin.val he
          simp only [Fin.val_last] at hi
          omega
        · rfl
      refine ⟨⟨x, hN, ⟨z, rfl⟩⟩, ?_⟩
      change coordinates (n + 1) x (Fin.last n) = v
      rw [hlast, Pi.single_eq_same]
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective e hbij) fun σ => LinearMap.ext fun x => ?_⟩
  change coordinates (n + 1) (b.ρ σ x.val) (Fin.last n) =
    (unrChar h (specialEigenvalue w (n + 1) (Fin.last n)) σ : ℂ) • a.ρ σ (e x)
  rw [coordinates_weil a, unrChar_apply, Units.val_zpow_eq_zpow_val]
  rfl

theorem subsingleton_monodromyLayer_special (a : WDRep h V) (ha : a.N = 0) {n k : ℕ} (hk : n < k) :
    Subsingleton ((a.tensor (WDRep.sp h (n + 1))).monodromyLayer k).toSubmodule := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, hz⟩ := x.prop.2
  obtain ⟨u, hu⟩ := y.prop.2
  apply Subtype.ext
  apply (coordinates (n + 1)).injective
  funext i
  have hki : ¬ k ≤ i.val := by have := i.isLt; omega
  simp only [← hz, ← hu, coordinates_monodromy_pow a ha, dif_neg hki]

end GlobalTheory.WeilDeligne.WDRep

#print axioms GlobalTheory.WeilDeligne.WDRep.monodromyLayer_special_equiv
