import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Integral

/-! # Uniform choice of the longitudinal fields to hide

Every subset of d onsite longitudinal fields is admissible.
An onsite pencil witnesses nonvanishing by the same lower
triangular matrix, restricted to its first d rows and columns. -/

open Matrix hiding row
open MvPolynomial hiding coeff
open Finset ProbabilityTheory MeasureTheory
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
open Exponential
open private onsite response_onsite from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Witness
open private triangular row from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Factorization
variable {K d n : ℕ}

private theorem cut (j : Fin d ↪ Fin K) (hd : d ≤ K)
    (z : Fin K → ℝ) (hz : ∀ i, z i ≠ 0) (hs : Function.Injective fun i => z i ^ 2) :
    ((oddBlock z).submatrix (Fin.castLE hd) j).det ≠ 0 := by
  let e := Fin.castLE hd
  let A := (triangular z).submatrix e e
  let v (k) := z (j k)
  have ha : A.BlockTriangular OrderDual.toDual := by
    intro i k h
    change i.val < k.val at h
    change (Nat.choose (2*i.val+1) (2*k.val+1) : ℝ) * _ * _ = 0
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul]
  have hn : A.det ≠ 0 := by
    rw [det_of_lowerTriangular _ ha]
    apply prod_ne_zero_iff.mpr
    intro i _
    change (Nat.choose (2*i.val+1) (2*i.val+1) : ℝ) * iteratedDeriv (2*i.val+1) Real.tanh 0 *
      iteratedDeriv ((2*i.val+1)-(2*i.val+1)) (partition z) 0 ≠ 0
    rw [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero]
    exact mul_ne_zero (odd_ne _) (partition_ne z)
  have hf : (oddBlock z).submatrix e j = A * ((vandermonde (fun k => v k^2))ᵀ * diagonal v) := by
    ext i k
    rw [submatrix_apply,row,Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective e (Fin.castLE_injective hd)
    · intro l hl
      have h : d ≤ l.val := by
        by_contra! h
        exact hl ⟨⟨l.val,h⟩,rfl⟩
      change (Nat.choose (2*i.val+1) (2*l.val+1) : ℝ) * _ * _ * _ = 0
      rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    intro l
    rw [Matrix.mul_diagonal,transpose_apply,vandermonde_apply,←pow_mul,pow_succ]
    rfl
  rw [hf,det_mul,det_mul,det_transpose,det_diagonal]
  exact mul_ne_zero hn (mul_ne_zero
    (det_vandermonde_ne_zero_iff.mpr (hs.comp j.injective))
    (prod_ne_zero_iff.mpr fun k _ => hz (j k)))

theorem signed_ne (j : Fin d ↪ Fin (n+2)) :
    MvPolynomial.map GaussianInt.toComplex (signedMinor n j).det ≠ 0 := by
  let z (i : Fin (n+2)) := (i.val:ℝ)+1
  let e := Fin.castLE (show d ≤ n+2 by simpa using Fintype.card_le_of_injective j j.injective)
  have hv : ((oddBlock z).submatrix e j).det ≠ 0 := by
    apply cut _ _ _ (fun i => by unfold z; positivity)
    intro i k h
    have he := (sq_eq_sq₀ (show 0 ≤ z i by unfold z; positivity)
      (show 0 ≤ z k by unfold z; positivity)).mp h
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (add_right_cancel he))
  let x := onsite (n:=n) z ∘ pathCoeffEquiv n
  have he : short n j x = Complex.ofRealHom.mapMatrix ((oddBlock z).submatrix e j) := by
    change (response n x).submatrix e j = _
    unfold x
    rw [response_onsite]
    rfl
  intro h
  have hh := congrArg (eval (realEmbed x)) h
  rw [eval_map,map_zero] at hh
  change eval₂Hom GaussianInt.toComplex (realEmbed x) (signedMinor n j).det = 0 at hh
  have hm := signed_eval x j
  rw [he,←RingHom.map_det,hh,mul_zero] at hm
  exact hv (Complex.ofReal_injective (hm.trans (map_zero Complex.ofRealHom).symm))

def floorDet (K d : ℕ) := ((2:ℝ)^K)^d * (1/(K:ℝ)^6)^(d^2)

def ample (j : Fin d ↪ Fin (n+2)) (x : Coordinates (n+2) → ℝ) : Prop :=
  floorDet (n+2) d ≤ ‖(short n j x).det‖

/-- The dimension of the spin register cancels from the small-ball price. -/
theorem tail (j : Fin d ↪ Fin (n+2)) :
    (Measure.pi fun _ : Coordinates (n+2) => gaussianReal 0 1)
      {x | ¬ample j x} ≤ ENNReal.ofReal (2*(1/((n+2:ℕ):ℝ)^4)) := by
  let K : ℝ := (n+2:ℕ)
  have hK : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ n+2 by omega)
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hr : 1/K^6 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hK)
  apply le_trans _ ((gaussianInt_sublevel_of_degree_le _ (d^2) (signed_degree (n:=n) j)
    (signed_ne j) (by positivity) hr).trans ?_)
  · apply measure_mono
    intro x hx
    have hl := lt_of_not_ge (show ¬floorDet (n+2) d ≤ ‖(short n j x).det‖ from hx)
    rw [signed_eval,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat,floorDet] at hl
    exact lt_of_mul_lt_mul_left hl (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_pow]
    calc
      _ ≤ 2*K^2*(1/K^6) := by
        have hd : d ≤ n+2 := by simpa using Fintype.card_le_of_injective j j.injective
        have : (d:ℝ) ≤ K := by unfold K; exact_mod_cast hd
        gcongr
      _ = 2*(1/K^4) := by field_simp

#print axioms tail

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
