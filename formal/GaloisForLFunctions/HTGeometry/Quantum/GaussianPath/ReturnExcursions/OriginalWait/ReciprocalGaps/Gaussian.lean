import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Elimination
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Doublets.PathSymmetry
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.Boundary.GaussianDistinction
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.WindowEvent

/-! # Rational independence of every row of reciprocal gaps in a frozen Pauli path -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset _root_.Matrix MeasureTheory MvPolynomial PrescribedTimes SpectralJets
open scoped Classical

private def terms (n : ℕ) (i : PrefixIndex n) := finitePauliMatrix (pathWord (pathCoeffEquiv n i))

private theorem sum_terms {n : ℕ} (u : PathShell n) :
    (∑ i, (u (pathCoeffEquiv n i):ℂ) • terms n i)=pathHamiltonian u := by
  rw [pathHamiltonian_eq_sum]
  exact (pathCoeffEquiv n).sum_comp fun j => (u j:ℂ) • finitePauliMatrix (pathWord j)

private theorem longitudinal {n : ℕ} (h : Fin (n+2) → ℝ) :
    pathHamiltonian (Doublets.longitudinalShell h) = diagonal (fun j => (onsite h j:ℂ)) := by
  rw [Doublets.longitudinal_matrix]
  apply congrArg diagonal
  funext x
  simp only [onsite,Doublets.fieldEnergy,Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> simp [Walsh.boolSign,spin]

/-- Almost surely, even a prescribed row relation with arbitrary fixed real
coefficients fails, simultaneously on all eigenvalue labelings. -/
theorem fixed_row (n : ℕ) (a : Bits (n+2)) (c : Row a → ℝ) (hc : c≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, let u := pathPauliDisorderShell ω n
      let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
      ∀ s : Equiv.Perm (Bits (n+2)), numerator (E ∘ s) a c ≠ 0 := by
  let F := obstruction (terms n) a c
  obtain ⟨h,hh⟩ := onsite_witness a c hc
  let u₀ := Doublets.longitudinalShell h
  have hw := eval_obstruction (terms n) a c (fun i => (u₀ (pathCoeffEquiv n i):ℂ)) (onsite h)
    (by rw [sum_terms,longitudinal,Matrix.charpoly_diagonal])
  have hp : ∏ s : Equiv.Perm (Bits (n+2)), numerator (onsite h ∘ s) a c ≠ 0 := prod_ne_zero_iff.mpr fun s _ => hh s
  have ha := gaussian_ae_of_real_witness (RingHom.id ℂ) F one_ne_zero
    ⟨fun i => u₀ (pathCoeffEquiv n i), hw.trans_ne (Complex.ofReal_ne_zero.mpr hp)⟩
  filter_upwards [(gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae ha] with ω hω
  intro u E
  have hv := eval_obstruction (terms n) a c (fun i => (u (pathCoeffEquiv n i):ℂ)) E
    (by rw [sum_terms]; exact (isSelfAdjoint_pathHamiltonian u).isHermitian.charpoly_eq)
  have hprod : ∏ s : Equiv.Perm (Bits (n+2)), numerator (E ∘ s) a c ≠ 0 := by
    intro hz
    exact hω (hv.trans (by rw [hz,Complex.ofReal_zero]))
  exact fun s => prod_ne_zero_iff.mp hprod s (mem_univ s)

private theorem row_independence {I : Type*} [Fintype I] (E : I → ℝ)
    (hi : Function.Injective E) (a : I)
    (h : ∀ g : Row a → ℚ, g≠0 → numerator E a (fun j => (g j:ℝ))≠0) :
    LinearIndependent ℚ (fun j : Row a => (E a-E j.val)⁻¹) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  by_contra hj
  exact h g (fun hz => hj (congrFun hz j))
    (numerator_of_relation E hi a _ (by simpa only [Rat.smul_def,smul_eq_mul] using hg))

/-- One Gaussian draw has a rationally independent row of inverse gaps
at every eigenline, simultaneously on every finite prefix of two or more sites. -/
theorem gaussian_independent_rows : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ n : ℕ,
    let E := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)).isHermitian.eigenvalues
    ∀ a, LinearIndependent ℚ (fun j : Row a => (E a-E j.val)⁻¹) := by
  have hsingle (n : ℕ) (a : Bits (n+2)) (g : Row a → ℚ) :
      ∀ᵐ ω ∂pathPauliDisorderLaw, let E :=
        (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)).isHermitian.eigenvalues
        g≠0 → numerator E a (fun j => (g j:ℝ)) ≠ 0 := by
    by_cases hg : g=0
    · exact Filter.Eventually.of_forall fun _ h => (h hg).elim
    have hreal : (fun j => (g j:ℝ))≠0 := fun hz => hg (funext fun j => by
      change g j=0
      have he : (g j:ℝ)=0 := congrFun hz j
      exact_mod_cast he)
    filter_upwards [fixed_row n a _ hreal] with ω hω
    exact fun _ => hω 1
  have hall := ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ae_all_iff.mpr (hsingle n a)
  filter_upwards [hall,FirstGate.Boundary.gaussian_simple_firstZ_distinguishes] with ω hω hsimple
  intro n E a
  exact row_independence E (hsimple n).1 a (hω n a)

#print axioms fixed_row
#print axioms gaussian_independent_rows
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
