import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.SpectralTable

/-! # Exact energy moment identities for a finite Pauli field shift -/

open Matrix Finset Function
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ClockAdjustment FirstGate.ResponseWeights
open private update_energy from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.CubicTrace
open private update_squareTrace trace_generator_zero from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.ClockAdjustment.SitePair
noncomputable section

/-- Shift a single physical Pauli coefficient by the specified amount. -/
def shift {n : ℕ} (h : Coeff n) (q : PathLabel n) (d : ℝ) : Coeff n :=
  update h q (h q+d)

abbrev energy {n : ℕ} (h : Coeff n) := (generator h).2.isHermitian.eigenvalues

/-- Both spectra use the same decreasing-rank indexing of eigenlevels. -/
def chord {n : ℕ} (h : Coeff n) (q : PathLabel n) (d : ℝ) (j : Fin (n+2)→Bool) : ℝ :=
  (energy (shift h q d) j-energy h j)/d

private theorem sum_cube {n : ℕ} (h : Coeff n) : (∑ j, energy h j^3)=cubicTrace h := by
  have hh := congrArg Complex.re (trace_pow_eq_sum_eigenvalues_pow (generator h).2.isHermitian 3)
  simpa only [energy,cubicTrace,Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re] using hh.symm

private theorem shift_moments {n : ℕ} (h : Coeff n) (q : PathLabel n) (d : ℝ) :
    (∑ j, energy (shift h q d) j)=0 ∧
    (∑ j, energy (shift h q d) j^2)=(∑ j, energy h j^2)+(2:ℝ)^(n+2)*(2*d*h q+d^2) ∧
    (∑ j, energy (shift h q d) j^3)=(∑ j, energy h j^3)+3*d*squareTrace h q := by
  let h' := shift h q d
  obtain ⟨he,hs⟩ := FluxOccupation.path_spectral_moments (WithLp.toLp 2 h')
  obtain ⟨_,hs₀⟩ := FluxOccupation.path_spectral_moments (WithLp.toLp 2 h)
  have hzero : update h q (h q)=h := update_eq_self q h
  have hV₀ := update_energy h q (h q)
  have hW₀ := update_cube h q (h q)
  have hZ₀ := update_squareTrace h q q (h q) rfl
  rw [hzero] at hV₀ hW₀ hZ₀
  rw [finitePauliMatrix_mul_self,mul_one,trace_generator_zero,Complex.zero_re,mul_zero,add_zero] at hZ₀
  refine ⟨he,?_,?_⟩
  · change (∑ j, energy h' j^2)=((2^(n+2):ℕ):ℝ)*(∑ i, h' i^2) at hs
    change (∑ j, energy h j^2)=((2^(n+2):ℕ):ℝ)*(∑ i, h i^2) at hs₀
    rw [hs,hs₀]
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [show (∑ i, h' i^2)=_ from update_energy h q (h q+d),hV₀]
    ring
  · rw [sum_cube,sum_cube,shift,update_cube,hW₀,hZ₀]
    ring

/-- The first three power traces determine the first three mixed moments
of the spectral chord, including the exact quadratic and cubic remainders. -/
theorem chord_moments {n : ℕ} (h : Coeff n) (q : PathLabel n) {d : ℝ} (hd : d≠0) :
    let E := energy h
    let z := chord h q d
    let D := (2:ℝ)^(n+2)
    (∑ j, z j)=0 ∧
    (∑ j, E j*z j)-D*h q=d/2*(D-∑ j, z j^2) ∧
    (∑ j, E j^2*z j)-squareTrace h q =
      -d*(∑ j, E j*z j^2)-d^2/3*(∑ j, z j^3) := by
  intro E z D
  have hz (j) : energy (shift h q d) j=E j+d*z j := by
    dsimp only [z,chord,E]
    field_simp [hd]
    ring
  obtain ⟨he,hq,hc⟩ := shift_moments h q d
  have h₀ : (∑ j, E j)=0 := (FluxOccupation.path_spectral_moments (WithLp.toLp 2 h)).1
  simp only [hz,sum_add_distrib,←mul_sum,h₀,zero_add] at he
  have sqe (j) : (E j+d*z j)^2=E j^2+(2*d)*(E j*z j)+d^2*z j^2 := by ring
  have cue (j) : (E j+d*z j)^3=E j^3+(3*d)*(E j^2*z j)+(3*d^2)*(E j*z j^2)+d^3*z j^3 := by ring
  change (∑ j, energy (shift h q d) j^2)=(∑ j, E j^2)+D*(2*d*h q+d^2) at hq
  change (∑ j, energy (shift h q d) j^3)=(∑ j, E j^3)+3*d*squareTrace h q at hc
  simp only [hz,sqe,sum_add_distrib,←mul_sum] at hq
  simp only [hz,cue,sum_add_distrib,←mul_sum] at hc
  refine ⟨(mul_eq_zero.mp he).resolve_left hd,?_,?_⟩
  · apply mul_left_cancel₀ hd
    linarith only [hq]
  · apply mul_left_cancel₀ hd
    linarith only [hc]

#print axioms chord_moments
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
