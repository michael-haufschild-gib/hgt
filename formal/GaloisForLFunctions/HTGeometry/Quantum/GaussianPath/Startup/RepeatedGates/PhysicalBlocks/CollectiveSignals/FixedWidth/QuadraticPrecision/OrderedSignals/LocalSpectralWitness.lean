import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.DisjointMoments
import GaloisForLFunctions.HTGeometry.TwoReplicaEdgeHallExpansion
import GaloisForLFunctions.HTGeometry.Quantum.LocalPacketComparison
import GaloisForLFunctions.HTGeometry.PathHamiltonianSiteRestriction
import GaloisForLFunctions.HTGeometry.SiteFactorLeafTransport
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.FieldTheory.Minpoly.Field

/-! # Supported witnesses for each local spectral value -/

open Polynomial Matrix
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
noncomputable section
variable {N : ℕ}
private abbrev Mat (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

private theorem polynomial_supported {S : Finset (Fin N)} {R : Mat N} (hR : IsSiteSupported S R)
    (p : ℂ[X]) : IsSiteSupported S (aeval R p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one]
    exact IsSiteSupported.complex_smul c (IsSiteSupported.mono (Finset.empty_subset S) isSiteSupported_one)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ,←mul_assoc,map_mul,aeval_X]
    exact ih.matrix_mul hR

/-- Dividing the minimal polynomial by its linear factor at z produces
a nonzero matrix supported on the same sites whose range lies in the
z-eigenspace. Multiplication by its adjoint gives a nonzero trace. -/
theorem local_spectral_witness {S : Finset (Fin N)} {R : Mat N} (hR : IsSiteSupported S R)
    {z : ℂ} (hz : z∈spectrum ℂ R) :
    ∃ Y : Mat N, IsSiteSupported S Y ∧ Y.trace≠0 ∧ R*Y=z • Y := by
  let p := minpoly ℂ R
  have hp : p≠0 := minpoly.ne_zero (Matrix.isIntegral R)
  have ha : aeval R p=0 := minpoly.aeval .. 
  have hroot := spectrum.subset_polynomial_aeval R p ⟨z,hz,rfl⟩
  rw [ha,spectrum.zero_eq,Set.mem_singleton_iff] at hroot
  obtain ⟨q,hp'⟩ := (Polynomial.dvd_iff_isRoot.mpr hroot : (X-C z)∣p)
  let A := aeval R q
  have hA : A≠0 := by
    intro h
    obtain ⟨g,hg⟩ := minpoly.dvd ℂ R h
    change q=p*g at hg
    have hmul : p*1=p*((X-C z)*g) := by
      calc
        p*1 = p := mul_one _
        _ = (X-C z)*q := hp'
        _ = _ := by rw [hg]; ring
    have he := congrArg (eval z) (mul_left_cancel₀ hp hmul)
    simp at he
  have hsup := polynomial_supported hR q
  have he : R*A=z • A := by
    rw [hp',map_mul,map_sub,aeval_X,aeval_C,sub_mul] at ha
    exact (sub_eq_zero.mp ha).trans (Algebra.smul_def ..).symm
  refine ⟨A*star A,hsup.matrix_mul hsup.conjTranspose,?_,?_⟩
  · rw [Matrix.trace_mul_comm]
    exact fun h => hA (eq_zero_of_trace_conjTranspose_mul_self h)
  · rw [←mul_assoc,he,Matrix.smul_mul]

#print axioms local_spectral_witness
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
