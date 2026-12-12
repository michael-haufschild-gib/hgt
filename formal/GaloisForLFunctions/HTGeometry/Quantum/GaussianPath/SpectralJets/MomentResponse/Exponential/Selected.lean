import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Powers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Minor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Local

/-! # Truncated response in the physical eigenbasis -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
open FirstGate.ResponseWeights
open private generator_norm from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Selection
noncomputable section
variable {n d : ℕ}

/-- Restrict the rows to the marked sites and the columns to a
choice of d actual energy labels. -/
def readings (p : PathShell n) (j : Fin d → Fin (n+2)) (f : Fin d → (Fin (n+2) → Bool)) :
    Square d := Matrix.of fun i l => (localMean p (.inl (j i,2)) (f l):ℂ)

theorem selected (hd : d ≤ n+2) (hD : 2^(n+2) ≤ (n+2)^d) (p : PathShell n)
    (j : Fin d → Fin (n+2))
    (hi : (fun i => p (pathCoeffEquiv n i)) ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)))
    (h : largeAt n j (fun i => p (pathCoeffEquiv n i))) (hp : ‖pathHamiltonian p‖ ≤ ((n+2:ℕ):ℝ)^2) :
    ∃ (f : Fin d → (Fin (n+2) → Bool)) (S : Finset (Fin d)),
      S.card ≤ d/8 ∧ Controls (readings p j f) S (radius (n+2) d^8) := by
  let K := n+2
  let hP := chainPauliFin_isHermitian K
  let x := fun i => p (pathCoeffEquiv n i)
  let E := sortedEnsembleSpectrum hP x
  let A := Matrix.of fun l i => slope hP x l (axis n (j i))
  have he (l) : |E l| ≤ (K:ℝ)^2 := (abs_eigenvalue_le_l2_opNorm
    (isHermitian_spectralEnsembleMatrix hP x) _).trans ((matrix_size p).le.trans hp)
  obtain ⟨g,hg⟩ := select_rows E A he
  let M := (A.submatrix g id)ᵀ
  have hm : (1/(K:ℝ)^4)^(d^2) ≤ ((2^K:ℕ):ℝ)^d * ((K:ℝ)^2)^(d^2) * ‖M.det‖ := by
    apply le_trans h
    unfold M
    rw [det_transpose]
    exact (congrArg (fun B : Square d => ‖B.det‖) (block_factor hP x hi (axis n ∘ j))).trans_le hg
  have hdet := volume_cost (by unfold K; omega : 2 ≤ K) hd hD hm
  have hb (i l) : ‖M i l‖ ≤ 1 :=
    (slope_bound hP x hi (g l) (axis n (j i))).trans_eq (generator_norm _ _)
  have hr : 0 < radius K d := radius_pos (by unfold K; omega) _
  obtain ⟨S,hS,hc⟩ := condition M hb (d/8+1) (by positivity) hdet
  obtain ⟨w,_,hw⟩ := MomentResponse.labels p hi
  have eq : readings p j (w ∘ g) = M := by
    ext i l
    exact (hw (g l) (j i)).symm
  exact ⟨w ∘ g,S,Nat.le_of_lt_succ hS,eq.symm ▸ hc⟩

#print axioms selected
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
