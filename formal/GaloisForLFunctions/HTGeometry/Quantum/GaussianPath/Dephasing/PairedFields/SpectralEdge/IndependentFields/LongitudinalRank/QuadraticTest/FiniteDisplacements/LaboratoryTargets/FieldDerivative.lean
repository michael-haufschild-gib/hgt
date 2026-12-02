import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets.TraceResponse

/-! # Operator response to a field change at a fixed physical date -/

open NormedSpace Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets
open SpectralGapMass.Bulk.SparseProbes
noncomputable section
private abbrev M (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ
local instance {N : ℕ} : CStarAlgebra (M N) where

private theorem imaginary_skew {N : ℕ} {H : M N} (hH : IsSelfAdjoint H) :
    (-Complex.I) • H∈skewAdjoint (M N) := by
  rw [skewAdjoint.mem_iff,star_smul,hH.star_eq]
  simp

/-- The derivative of the propagator on a Hermitian pencil has norm
bounded by time times field strength. Pairing its left logarithmic
derivative with any conserved matrix gives exactly its static overlap. -/
theorem field_derivative_trace {N : ℕ} (H P : selfAdjoint (M N)) (x t : ℝ) (ht : 0≤t) :
    let B := H.val+x • P.val
    let U := unitaryEvolution B t
    ∃ D : M N, HasDerivAt (fun y : ℝ => unitaryEvolution (H.val+y • P.val) t) D x ∧
      ‖D‖≤t*‖P.val‖ ∧ ∀ R : M N, Commute R B →
        regTrace (R*(star U*D))=(t:ℂ)*(-Complex.I)*regTrace (R*P.val) := by
  intro B U
  have hB : IsSelfAdjoint B := H.2.add (P.2.smul (IsSelfAdjoint.all x))
  let X := (-Complex.I) • B
  let Z := (-Complex.I) • P.val
  let S := duhamelConjugationPrimitive X Z t
  have hX := imaginary_skew hB
  have hZ := imaginary_skew P.2
  have hd := hasDerivAt_autonomousPerturbedEndpoint_zero X Z hX hZ ht
  have hshift : HasDerivAt (fun y : ℝ => y-x) 1 x := (hasDerivAt_id x).sub_const x
  have h₀ : x-x=0 := sub_self x
  have hd' := (show HasDerivAt (autonomousPerturbedEndpoint X Z t) (U*S) (x-x) from h₀ ▸ hd).comp x hshift
  have he (y : ℝ) : autonomousPerturbedEndpoint X Z t (y-x)=unitaryEvolution (H.val+y • P.val) t := by
    have hy : H.val+y • P.val=B+(y-x) • P.val := by
      dsimp only [B]
      rw [add_assoc,←add_smul,show x+(y-x)=y by ring]
    dsimp only [autonomousPerturbedEndpoint,X,Z,unitaryEvolution]
    rw [hy,smul_add,smul_comm (-Complex.I) (y-x)]
  refine ⟨U*S,?_,?_,?_⟩
  · simpa only [Function.comp_def,he,one_smul] using hd'
  · rw [CStarRing.norm_mem_unitary_mul _ (unitaryEvolution_mem_unitary hB t)]
    have hm : ‖S‖ ≤ ‖Z‖*|t-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => (norm_exp_conjugation_eq X Z hX s).le)
    simpa only [Z,norm_smul,norm_neg,Complex.norm_I,one_mul,sub_zero,abs_of_nonneg ht,mul_comm] using hm
  · intro R hr
    rw [←mul_assoc (star U), (Unitary.mem_iff.mp (unitaryEvolution_mem_unitary hB t)).1,one_mul]
    have h := conserved_duhamel_trace R X Z (hr.smul_right (-Complex.I)) t
    rw [show R*Z=(-Complex.I) • (R*P.val) from Matrix.mul_smul ..] at h
    simpa only [regTrace,trace_smul,smul_eq_mul,mul_div_assoc,mul_assoc] using h

#print axioms field_derivative_trace
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.LaboratoryTargets
