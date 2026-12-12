import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Volume
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Reading
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.RankOne
import GaloisForLFunctions.HTGeometry.AveragedCentralizerProjectionFloor
import GaloisForLFunctions.HTGeometry.PauliOperatorNormSandwich
import GaloisForLFunctions.HTGeometry.SiteSupportedReindex

/-! # A large coordinate section with an explicit lower slope bound -/

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
open IsospectralFrames
variable {n : ℕ}

/-- Rows are fields and columns are distinct ordered energies. -/
def gradient (n : ℕ) (x : Coordinates (n+2) → ℝ) (f : Fin (n+2) → Fin (2^(n+2))) :
    MomentResponse.Square (n+2) :=
  Matrix.of fun i j => slope (chainPauliFin_isHermitian (n+2)) x (f j) (axis n i)

private theorem generator_norm (K : ℕ) (i : Coordinates K) : ‖chainPauliFin K i‖ = 1 :=
  (l2_opNorm_reindexAlgEquiv_eq (qubitConfigFin K) _).trans (norm_finitePauliMatrix _)

theorem matrix_size (u : PathShell n) :
    ‖spectralEnsembleMatrix (chainPauliFin (n+2)) (fun i => u (pathCoeffEquiv n i))‖ =
      ‖pathHamiltonian u‖ := by
  rw [←reindex_pathHamiltonian]
  exact l2_opNorm_reindexAlgEquiv_eq (qubitConfigFin _) _

theorem qualified (x : Coordinates (n+2) → ℝ)
    (hi : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)))
    {B : ℝ} (hx : ‖spectralEnsembleMatrix (chainPauliFin (n+2)) x‖ ≤ B) :
    let K := n+2
    ∃ f : Fin K → Fin (2^K),
      ‖(response n x).det‖ ≤ ((2^K:ℕ):ℝ)^K * B^(K^2) * ‖(gradient n x f).det‖ ∧
      (∀ i j, ‖gradient n x f i j‖ ≤ 1) ∧
      ((gradient n x f).det ≠ 0 → Function.Injective f) := by
  intro K
  let hP := chainPauliFin_isHermitian K
  let E := sortedEnsembleSpectrum hP x
  let A := Matrix.of fun j i => slope hP x j (axis n i)
  have he (j) : |E j| ≤ B := (abs_eigenvalue_le_l2_opNorm
    (isHermitian_spectralEnsembleMatrix hP x) _).trans hx
  obtain ⟨f,hf⟩ := select_rows E A he
  have heq : gradient n x f = (A.submatrix f id)ᵀ := rfl
  refine ⟨f,?_,fun i j => ?_,?_⟩
  · unfold response
    rw [heq,det_transpose,block_factor hP x hi (axis n)]
    exact hf
  · exact (slope_bound hP x hi (f j) (axis n i)).trans_eq (generator_norm _ _)
  · rw [heq,det_transpose]
    exact row_injective A

theorem selection (x : Coordinates (n+2) → ℝ) (h : large n x)
    (hi : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)))
    (hx : ‖spectralEnsembleMatrix (chainPauliFin (n+2)) x‖ ≤ ((n+2:ℕ):ℝ)^2) :
    let K := n+2
    ∃ f : Fin K → Fin (2^K), Function.Injective f ∧ ∀ q > 0,
      ∃ S : Finset (Fin K), S.card ≤ K/q ∧ Controls (gradient n x f) S (resolution K q) := by
  intro K
  obtain ⟨f,hf,hb,hfi⟩ := qualified x hi hx
  unfold large at h
  have hdet (q) (hq : 0 < q) :
      (K.factorial:ℝ)*resolution K q^(K/q+1) < ‖(gradient n x f).det‖ :=
    volume_price K q (by unfold K; omega) hq (h.trans hf)
  have hn : (gradient n x f).det ≠ 0 := norm_pos_iff.mp
    ((show 0 ≤ (K.factorial:ℝ)*resolution K 1^(K/1+1) by
      unfold resolution; positivity).trans_lt (hdet 1 zero_lt_one))
  refine ⟨f,hfi hn,fun q hq => ?_⟩
  have h₁ : 0 < resolution K q := by unfold resolution K; positivity
  obtain ⟨S,hs,hctrl⟩ := condition _ hb (K/q+1) h₁ (hdet q hq)
  exact ⟨S,Nat.le_of_lt_succ hs,hctrl⟩

theorem gaussian_selection :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      ∃ f : Fin K → Fin (2^K), Function.Injective f ∧ ∀ q > 0,
        ∃ S : Finset (Fin K), S.card ≤ K/q ∧
          Controls (gradient (k+1) (sample k ω) f) S (resolution K q) := by
  filter_upwards [gaussian_large,gaussian_size,simple_prefix] with ω hw hs hi
  filter_upwards [hw,hs] with k hk hk'
  exact selection _ hk (hi k) ((matrix_size _).le.trans hk')

/-- Both a free scalar phase and a time correction can depend on
the draw. Each of these rank-one changes costs at most one more label. -/
theorem gaussian_adjusted :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      ∃ f : Fin K → Fin (2^K), Function.Injective f ∧ ∀ q > 0,
        ∀ u v w z : Fin K → ℂ, ∃ S : Finset (Fin K), S.card ≤ K/q+2 ∧
          Controls (rankOne (rankOne (gradient (k+1) (sample k ω) f) u v) w z)
            S (resolution K q/16) := by
  filter_upwards [gaussian_selection] with ω hw
  filter_upwards [hw] with k hk
  intro K
  obtain ⟨f,hf,h⟩ := hk
  refine ⟨f,hf,fun q hq u v w z => ?_⟩
  have hc : 0 < resolution K q := by unfold resolution K; positivity
  obtain ⟨S,hS,hs⟩ := h q hq
  obtain ⟨T,_,ht,ht'⟩ := hs.rank_one hc u v
  obtain ⟨B,_,hb,hb'⟩ := ht'.rank_one (by positivity) w z
  exact ⟨B,by unfold K; omega,by rwa [show resolution K q/16 = resolution K q/4/4 by ring]⟩

#print axioms gaussian_selection
#print axioms gaussian_adjusted
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
