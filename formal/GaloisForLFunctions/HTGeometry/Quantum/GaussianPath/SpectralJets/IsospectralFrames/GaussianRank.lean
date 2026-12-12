import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Detector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.RealWitness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates

/-! # Short derivative bases on every prefix of one Gaussian chain -/

open Matrix MvPolynomial Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section

def sample (k : ℕ) (ω : PathPauliDisorder) : Coordinates (k+3) → ℝ :=
  fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)

theorem simple_prefix :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      sample k ω ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k
  let u := pathPauliDisorderShell ω (k+1)
  let e := qubitConfigFin (k+3)
  have hH := (isSelfAdjoint_pathHamiltonian u).isHermitian
  have h : ∃ h : (Matrix.reindex e e (pathHamiltonian u)).IsHermitian,
      MaximallyProjectiveEnergy h.eigenvalues :=
    ⟨hH.reindex e,Matrix.IsHermitian.maximallyProjective_reindexAlgEquiv e hH (hω k)⟩
  rw [reindex_pathHamiltonian] at h
  exact h.choose_spec.injective

/-- Degree and Gaussian small-value estimate for the cleared minor.
The rows have the form of one constant and derivatives ending at onsite Z. -/
theorem short_detector_tail (K : ℕ) :
    let L := K/2+1
    let B := 2^K*(2*(1+2*L*2^K))
    ∃ w : Rows K, short w ∧
      map GaussianInt.toComplex (pathDetector K L w) ≠ 0 ∧
      (pathDetector K L w).totalDegree ≤ B ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        (Measure.pi fun _ : Coordinates K => gaussianReal 0 1)
          {x | ‖eval₂Hom GaussianInt.toComplex (realEmbed x) (pathDetector K L w)‖ < r^B}
          ≤ ENNReal.ofReal (2*(B:ℝ)*r) := by
  intro L B
  obtain ⟨w,hw,hn⟩ := detector_witness K
  have hmap : map GaussianInt.toComplex (pathDetector K L w) ≠ 0 := by
    intro he
    apply hn
    exact (eval_map _ _ _).symm.trans (congrArg (eval (realEmbed (witness K))) he |>.trans (map_zero _))
  exact ⟨w,hw,hmap,pathDetector_degree K L w hw.bound,
    fun _ => pathDetector_lower_tail_of_nonzero K L w hw.bound hmap⟩

/-- The derivatives through order ⌊K/2⌋+1 span all relative energies on
every prefix K≥3 of one Gaussian path. The words are fixed before the draw. -/
theorem gaussian_sorted_rank :
    ∃ w : (k : ℕ) → Rows (k+3), (∀ k, short (w k)) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k, (matrix (w k) (sample k ω)).det ≠ 0 := by
  choose w hw hn using fun k => detector_witness (k+3)
  refine ⟨w,hw,?_⟩
  let Q k := pathDetector (k+3) ((k+3)/2+1) (w k)
  have hω (k) := (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae
    (gaussian_ae_of_real_witness GaussianInt.toComplex (Q k) (v:=1) one_ne_zero ⟨witness _,hn k⟩)
  filter_upwards [ae_all_iff.mpr hω,simple_prefix] with ω hdet hs
  exact fun k => (detector_iff (hw k) _ (hs k)).mp (hdet k)

#print axioms gaussian_sorted_rank
#print axioms short_detector_tail
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
