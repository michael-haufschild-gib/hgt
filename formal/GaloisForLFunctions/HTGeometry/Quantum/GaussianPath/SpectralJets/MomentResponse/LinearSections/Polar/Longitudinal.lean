import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Pencil
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Polar.Coefficients

/-! # Complexifying the longitudinal witness

Polynomial uniqueness on a real line gives the factorization
on its complexification, without any analytic continuation of
individual eigenvalues. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open Polynomial Growth Matrix PathMonodromy
open private onsite response_onsite from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Witness
variable {K n : ℕ}

def selected (n : ℕ) (l : Coordinates (n+2)) : Prop := ∃ i, axis n i = l

instance (n : ℕ) (l : Coordinates (n+2)) : Decidable (selected n l) := by
  unfold selected
  infer_instance

theorem axis_injective (n : ℕ) : Function.Injective (axis n) :=
  fun _ _ h => Sum.inl.inj (field_injective n h)

def restrict (n : ℕ) (x : Coordinates (n+2) → ℂ) := fun i =>
  if selected n i then x i else 0

private theorem real_restrict (x : Coordinates (n+2) → ℝ) :
    restrict n (fun i => (x i:ℂ)) =
      fun i => ((onsite (n:=n) (x ∘ axis n) (pathCoeffEquiv n i)):ℂ) := by
  funext i
  obtain ⟨l,rfl⟩ := (pathCoeffEquiv n).symm.surjective i
  rw [Equiv.apply_symm_apply,restrict]
  rcases l with ⟨j,a⟩|e
  · by_cases h : a=2
    · subst a
      rw [if_pos (show selected n ((pathCoeffEquiv n).symm (.inl (j,2))) from ⟨j,rfl⟩)]
      simp only [onsite,WithLp.ofLp_toLp,if_true,Function.comp_apply,axis,field,axisLabel]
    · have hn : ¬selected n ((pathCoeffEquiv n).symm (.inl (j,a))) := by
        rintro ⟨k,hk⟩
        have he := (pathCoeffEquiv n).symm.injective (show
          (pathCoeffEquiv n).symm (.inl (k,2)) = _ from hk)
        exact h (congrArg Prod.snd (Sum.inl.inj he)).symm
      rw [if_neg hn]
      simp [onsite,h]
  · have hn : ¬selected n ((pathCoeffEquiv n).symm (.inr e)) := by
      rintro ⟨k,hk⟩
      exact Sum.inl_ne_inr ((pathCoeffEquiv n).symm.injective (show
        (pathCoeffEquiv n).symm (.inl (k,2)) = _ from hk))
    rw [if_neg hn]
    simp [onsite]

def vand {R : Type} [CommRing R] (z : Fin K → R) :=
  (∏ i, ∏ j ∈ Finset.Ioi i, (z j^2-z i^2)) * ∏ i, z i

private theorem real_det (x : Coordinates (n+2) → ℝ) :
    MvPolynomial.eval (restrict n (fun i => (x i:ℂ))) (test n) =
      (multiplier (n+2):ℂ) * vand (fun j => (x (axis n j):ℂ)) := by
  rw [real_restrict,output]
  change (response n (onsite (x ∘ axis n) ∘ pathCoeffEquiv n)).det = _
  rw [response_onsite,←RingHom.map_det,Complex.ofRealHom_eq_coe,
    odd_det,Matrix.det_vandermonde]
  have hp (z : Fin (n+2) → ℝ) : partition z 0 = (2:ℝ)^(n+2) := by
    simp [partition]
  simp only [hp,vand,multiplier,rowConstant,Function.comp_apply,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.ofReal_sub,Complex.ofReal_pow]

theorem complex_det (x y : Coordinates (n+2) → ℝ) :
    MvPolynomial.eval (restrict n (fun i => (x i:ℂ)+Complex.I*y i)) (test n) =
      (multiplier (n+2):ℂ) * vand (fun j => (x (axis n j):ℂ)+Complex.I*y (axis n j)) := by
  let l (i) : ℂ[X] := C (x i:ℂ) + X*C (y i:ℂ)
  let p := along (test n) (fun i => if selected n i then l i else 0)
  let q := C (multiplier (n+2):ℂ) * vand (fun j => l (axis n j))
  have he (w : ℂ) :
      p.eval w = MvPolynomial.eval (restrict n (fun i => (x i:ℂ)+w*y i)) (test n) := by
    unfold p
    rw [eval_along]
    apply congrArg (fun z => MvPolynomial.eval z (test n))
    funext i
    unfold restrict
    split
    · rw [show l i = C (x i:ℂ) + X*C (y i:ℂ) by rfl,eval_add,eval_C,eval_mul,eval_X,eval_C]
    · rw [eval_zero]
  have hq (w : ℂ) :
      q.eval w = (multiplier (n+2):ℂ) * vand (fun j => (x (axis n j):ℂ)+w*y (axis n j)) := by
    simp only [q,l,vand,eval_mul,eval_C,eval_prod,eval_sub,eval_pow,eval_add,eval_X]
  have hid : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t,rfl⟩
    rw [Set.mem_setOf_eq,he,hq]
    simpa only [Complex.ofReal_add,Complex.ofReal_mul] using
      real_det (n:=n) (fun i => x i+t*y i)
  rw [←he,←hq,hid]

#print axioms complex_det

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
