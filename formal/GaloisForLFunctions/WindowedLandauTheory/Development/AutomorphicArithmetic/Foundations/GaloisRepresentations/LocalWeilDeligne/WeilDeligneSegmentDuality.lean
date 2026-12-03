import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneDualCompatibility
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSegment
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSums
import Mathlib.LinearAlgebra.Contraction

/-! Duality reverses a Weil–Deligne segment. Its centered special
parameter is self-dual via reversal of the monodromy string with
alternating signs. -/

noncomputable section

open NumberField IsDedekindDomain Module TensorProduct
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

private theorem qPow_neg_eq_inv (s : ℝ) : qPow v (-s) = (qPow v s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← qPow_add, neg_add_cancel, qPow_zero])

theorem WD.lpDual_lpTw (x : WD h) (s : ℝ) : (x.lpTw s).lpDual = x.lpDual.lpTw (-s) := by
  have he : unrChar h (qPow v (-s)) = (unrChar h (qPow v s))⁻¹ := by
    apply MonoidHom.ext
    intro σ
    simp only [MonoidHom.inv_apply, unrChar_apply, qPow_neg_eq_inv, inv_zpow', zpow_neg]
  have hs : IsSmooth ((unrChar h (qPow v s))⁻¹) := he ▸ isSmooth_unrChar h _
  exact (x.lpDual_twist _ (isSmooth_unrChar h _) hs).trans
    (x.lpDual.lpTwist_congr he.symm hs (isSmooth_unrChar h _))

private theorem iso_dual_sum {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (a : WDRep h V) (b : WDRep h W) :
    (a.dual.sum b.dual).Iso (a.sum b).dual := by
  refine ⟨Module.dualProdDualEquivDual ℂ V W, fun σ x => ?_, fun x => ?_⟩
  · apply LinearMap.ext
    intro y
    simp [WDRep.sum]
  · apply LinearMap.ext
    intro y
    simp [WDRep.sum, add_comm]

private theorem lpDual_zero : (WD.lpZero (h := h)).lpDual = WD.lpZero := by
  rw [WD.lpZero, WD.lpUnr, WD.lpDual_mk]
  exact WD.sound ⟨LinearEquiv.ofFinrankEq _ _ (by simp [Subspace.dual_finrank_eq]),
    fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

theorem WD.lpDual_lpSum (x y : WD h) : (x.lpSum y).lpDual = x.lpDual.lpSum y.lpDual := by
  refine WD.ind (fun n a => ?_) x
  refine WD.ind (fun m b => ?_) y
  simp only [WD.lpSum_mk, WD.lpDual_mk]
  exact WD.sound (iso_dual_sum a b).symm

theorem WD.lpDual_sumList (l : List (WD h)) : (sumList l).lpDual = sumList (l.map lpDual) := by
  induction l with
  | nil => exact lpDual_zero
  | cons x l ih =>
    change (x.lpSum (sumList l)).lpDual = x.lpDual.lpSum (sumList (l.map lpDual))
    rw [lpDual_lpSum, ih]

private theorem iso_dual_tensor {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (a : WDRep h V) (b : WDRep h W) :
    (a.dual.tensor b.dual).Iso (a.tensor b).dual := by
  refine ⟨dualDistribEquiv ℂ V W, fun σ x => ?_, fun x => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      exact TensorProduct.ext' fun y z => by simp
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      refine TensorProduct.ext' fun y z => ?_
      simp [dualDistrib_apply]
      ring
    | add x y hx hy => simp only [map_add, hx, hy]

theorem WD.lpDual_lpTensor (x y : WD h) :
    (x.lpTensor y).lpDual = x.lpDual.lpTensor y.lpDual := by
  refine WD.ind (fun n a => ?_) x
  refine WD.ind (fun m b => ?_) y
  simp only [WD.lpTensor_mk, WD.lpDual_mk]
  exact WD.sound (iso_dual_tensor a b).symm

private theorem specialShift_single {n : ℕ} (j : Fin n) :
    specialShift n (Pi.single j 1) =
      if hj : (j : ℕ) + 1 < n then Pi.single ⟨j + 1, hj⟩ 1 else 0 := by
  funext i
  rw [specialShift_apply]
  split_ifs <;> simp only [Pi.single_apply, Fin.ext_iff, Pi.zero_apply] <;>
    split_ifs <;> first | rfl | (exfalso; have := i.2; have := j.2; omega)

private theorem specialEigenvalue_rev {n : ℕ} (i : Fin n) :
    specialEigenvalue v n i.rev = (specialEigenvalue v n i)⁻¹ := by
  rw [specialEigenvalue, specialEigenvalue, ← qPow_neg_eq_inv, Fin.val_rev]
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem sp_ρ_single (n : ℕ) (σ : Weil h) (j : Fin n) :
    (WDRep.sp h n).ρ σ (Pi.single j 1) =
      ((specialEigenvalue v n j : ℂ) ^ deg σ) • Pi.single j 1 := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [hi]

private def spDualMap (n : ℕ) : Dual ℂ (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := (-1 : ℂ) ^ (i : ℕ) * f (Pi.single i.rev 1)
  map_add' f g := funext fun i => mul_add _ _ _
  map_smul' c f := funext fun i => by
    change _ * (c * _) = c * (_ * _)
    ring

private theorem spDualMap_apply {n : ℕ} (f : Dual ℂ (Fin n → ℂ)) (i : Fin n) :
    spDualMap n f i = (-1 : ℂ) ^ (i : ℕ) * f (Pi.single i.rev 1) := rfl

private theorem spDualMap_injective (n : ℕ) : Function.Injective (spDualMap n) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine LinearMap.pi_ext fun j c => ?_
  have hj := congrFun hf j.rev
  rw [spDualMap_apply, Fin.rev_rev, Pi.zero_apply, mul_eq_zero] at hj
  have hzero : f (Pi.single j 1) = 0 := hj.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hc : (Pi.single j c : Fin n → ℂ) = c • Pi.single j (1 : ℂ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul, hzero, smul_zero, LinearMap.zero_apply]

private theorem iso_sp_dual (n : ℕ) : (WDRep.sp h n).dual.Iso (WDRep.sp h n) := by
  refine ⟨LinearMap.linearEquivOfInjective (spDualMap n) (spDualMap_injective n)
    (by simp [Subspace.dual_finrank_eq]), fun σ f => ?_, fun f => ?_⟩
  · funext i
    simp only [LinearMap.linearEquivOfInjective_apply, spDualMap_apply, WDRep.dual_ρ,
      LinearMap.dualMap_apply, sp_ρ_single, map_smul, smul_eq_mul, WDRep.sp_ρ_apply,
      specialEigenvalue_rev]
    simp
    ring
  · funext i
    simp only [LinearMap.linearEquivOfInjective_apply, spDualMap_apply, WDRep.dual_N, WDRep.sp_N,
      LinearMap.neg_apply, LinearMap.dualMap_apply, specialShift_single, specialShift_apply]
    by_cases hi : 1 ≤ (i : ℕ)
    · have hr : (i.rev : ℕ) + 1 < n := by rw [Fin.val_rev]; omega
      rw [dif_pos hr, dif_pos hi]
      have he : (⟨(i.rev : ℕ) + 1, hr⟩ : Fin n) = (⟨(i : ℕ) - 1, by omega⟩ : Fin n).rev := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      rw [he]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      simp only [hk, Nat.add_sub_cancel, pow_succ]
      ring
    · have hr : ¬ (i.rev : ℕ) + 1 < n := by rw [Fin.val_rev]; omega
      rw [dif_neg hr, dif_neg hi]
      simp

theorem WD.lpDual_sp (n : ℕ) : (lpSp (h := h) n).lpDual = lpSp n := by
  rw [lpSp, lpDual_mk]
  exact sound (iso_sp_dual n)

theorem WD.lpDual_segment (x : WD h) (n : ℕ) :
    (x.lpSegment n).lpDual = (x.lpDual.lpTw (1 - (n : ℝ))).lpSegment n := by
  rw [lpSegment, lpDual_lpTensor, lpDual_lpTw, lpDual_sp, lpSegment, lpTw_add]
  congr 2
  ring

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.WD.lpDual_sumList
#print axioms GlobalTheory.WeilDeligne.WD.lpDual_segment
