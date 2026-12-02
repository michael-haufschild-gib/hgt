import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.DiagonalWitness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.RealWitness

/-! # Polynomial witnesses for physical first-order longitudinal fields -/

open Matrix MvPolynomial MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
open SpectralJets SpectralJets.Doublets
noncomputable section

/-- The onsite occupation (1−Z)/2 in the numbered computational basis. -/
def siteOccupation (R : Type*) [Zero R] [One R] (K : ℕ) (i : Fin K) :
    Matrix (Fin (2^K)) (Fin (2^K)) R :=
  diagonal (fun j => if (qubitConfigFin K).symm j i then 1 else 0)

private theorem map_siteOccupation {R L : Type*} [CommRing R] [CommRing L]
    (φ : R→+*L) (K : ℕ) (i : Fin K) : φ.mapMatrix (siteOccupation R K i)=siteOccupation L K i := by
  ext a b
  change φ (diagonal _ a b)=diagonal _ a b
  by_cases hab : a=b
  · subst b
    simp only [Matrix.diagonal_apply_eq,apply_ite φ,map_one,map_zero]
  · simp only [Matrix.diagonal_apply_ne _ hab,map_zero]

/-- The same maximal minor detects the rank for almost every draw.
Every entry is a trace of a matrix power with a fixed onsite insertion. -/
theorem typical_moment_minor (n : ℕ) (S : Finset (Fin (n+2))) (g : ℕ)
    (hg : g+1<Fintype.card ({i : Fin (n+2) // i∉S}→Bool)) :
    ∀ᵐ θ ∂centredProductGaussian (Coordinates (n+2)) 1,
      LinearIndependent ℂ (momentRows (g:=g) (numberedBackground n θ)
        (fun i : S => siteOccupation ℂ (n+2) i)) := by
  classical
  let K := n+2
  let e := qubitConfigFin K
  let Q (j : Fin (2^K)) (i : S) : ℂ := if e.symm j i then 1 else 0
  let A (i : S) := siteOccupation ℂ K i
  obtain ⟨E,⟨θ₀,hθ₀⟩,hE,hr⟩ := numbered_bit_witness n S g hg
  have hpower := moments_eq_power (g:=g) (numberedBackground n θ₀) A 1 E
    (by simpa only [OneMemClass.coe_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using hθ₀)
  have hrows : LinearIndependent ℂ (momentRows (g:=g) (numberedBackground n θ₀) A) := by
    rw [hpower]
    apply (independent_power _ E hE).mpr
    simpa only [OneMemClass.coe_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
      A,siteOccupation,Matrix.diagonal_apply_eq] using hr
  obtain ⟨k,_,hk⟩ := exists_injective_det_submatrix_ne_zero hrows
  let M := pencil (integralGenerators K)
  let W (i : S) := siteOccupation (MvPolynomial (Coordinates K) GaussianInt) K i
  let P := ((momentRows (g:=g) M W).submatrix id k).det
  have he (θ : Coordinates K→ℝ) : eval₂Hom GaussianInt.toComplex (fun i => (θ i:ℂ)) P=
      ((momentRows (g:=g) (numberedBackground n θ) A).submatrix id k).det := by
    let φ := eval₂Hom GaussianInt.toComplex (fun i => (θ i:ℂ))
    change φ ((momentRows M W).submatrix id k).det=_
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    have h := map_momentRows (g:=g) φ M W
    simp only [W,map_siteOccupation] at h
    exact congrArg (fun Z => Matrix.submatrix Z id k) h
  have htyp := gaussian_ae_of_real_witness GaussianInt.toComplex P one_ne_zero
    ⟨θ₀,(he θ₀).symm ▸ hk⟩
  filter_upwards [htyp] with θ hθ
  exact linearIndependent_rows_of_det_submatrix_ne_zero (s:=k) ((he θ) ▸ hθ)

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
