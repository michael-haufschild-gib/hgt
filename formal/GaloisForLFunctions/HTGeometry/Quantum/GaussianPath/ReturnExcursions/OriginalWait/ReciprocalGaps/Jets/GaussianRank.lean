import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.ResponseTable
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.LongitudinalSlice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.OnsiteJacobian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PauliDetector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IntegralSublevel

/-! # Integral detection of full mixed reciprocal rank on the Gaussian chain -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets SpectralJets.SpinExtension.DirectedBond Matrix MvPolynomial Filter Topology Finset
open scoped Classical Matrix.Norms.Elementwise
open private zeroBits from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.OnsiteJacobian

def pivotRow (n : ℕ) := qubitConfigFin (n+2) (zeroBits (n+2))

def physicalWords (n : ℕ) (j : Fin (2^(n+2))) :=
  (siteWord ((qubitConfigFin (n+2)).symm j)).map (siteIndex n)

theorem physicalWords_length (n : ℕ) (j) : (physicalWords n j).length≤n+2 := by
  simp only [physicalWords,List.length_map,siteWord,Finset.length_toList]
  simpa only [Finset.card_univ,Fintype.card_fin] using card_le_univ (support (zeroBits (n+2)) ((qubitConfigFin (n+2)).symm j))

def pathReciprocalDetector (n : ℕ) :=
  let A := integralGenerators (n+2)
  detector (pencil A) (rows (characteristic A) (n+2) (pivotRow n) (physicalWords n))

/-- Degree of the single detector controlling all anchors and their reciprocal rows. -/
theorem pathReciprocalDetector_degree (n : ℕ) :
    let K := n+2
    let D := 2^K
    (pathReciprocalDetector n).totalDegree ≤ D*(2*(D+D*(2*(1+2*D+K*(4*D+2))))) := by
  intro K D
  let A := integralGenerators K
  apply detector_degree (pencil A) (pencil_degree A)
  intro i
  by_cases h : i=pivotRow n
  · simp [rows,h]
  · rw [rows,if_neg h]
    apply (padded_degree _ _ (physicalWords_length n i)).trans
    have hD := characteristic_degree A
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left K (by omega))

/-- At a dyadic onsite point every nonempty onsite word has nonzero diagonal coefficient
in the inclusion matrix for the nonempty flip sets, for every anchor simultaneously. -/
theorem simple_onsite_detector (n : ℕ) (h : Fin (n+2)→ℝ) (hi : Function.Injective (onsite h)) :
    let u := Doublets.longitudinalShell h
    eval₂Hom GaussianInt.toComplex (fun i => (u (pathCoeffEquiv n i):ℂ)) (pathReciprocalDetector n)≠0 := by
  let K := n+2
  let q := qubitConfigFin K
  let u := Doublets.longitudinalShell h
  let θ := fun j => u (pathCoeffEquiv n j)
  let x := fun j => (θ j:ℂ)
  let P := chainPauliFin K
  let f := fun l : Fin (2^K) => branch h (q.symm l)
  have hval (l) : f l 0=(onsite h (q.symm l):ℂ) := by simp only [f,branch,affine,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  have hif : Function.Injective (fun l => f l 0) := by
    intro i j he
    rw [hval,hval] at he
    exact q.symm.injective (hi (Complex.ofReal_injective he))
  have hf (l) : AnalyticAt ℂ (f l) 0 ∧ ∀ᶠ y in 𝓝 0, matrixCharpolyRelation (synthesis P (embed x (siteIndex n) y),f l y)=0 := by
    constructor
    · dsimp only [f,branch,affine]; fun_prop
    · apply Eventually.of_forall
      intro y
      rw [show synthesis P (embed x (siteIndex n) y)=diagonal (fun j => f j y) from slice_matrix n h y]
      rw [matrixCharpolyRelation,←Matrix.eval_charpoly,Matrix.charpoly_diagonal,Polynomial.eval_prod]
      exact prod_eq_zero (mem_univ l) (by simp)
  obtain ⟨F,hFi,hF,he⟩ := lift_reciprocals P x (siteIndex n) f hif hf
  apply (germ_detector (integralGenerators K) GaussianInt.toComplex x F hFi
    (fun l => by simpa only [generators_map,synthesis_apply] using hF l) K (pivotRow n) (physicalWords n)
    (physicalWords_length n)).mpr
  intro a
  let B := Matrix.of fun (i j : Bits K) => if i=zeroBits K then (1:ℂ) else if j=q.symm a then 0 else
    mixed (siteWord i) (fun y => (branch h (q.symm a) y-branch h j y)⁻¹) 0
  have hid : table (pivotRow n) a (physicalWords n) F x=B.submatrix q.symm q.symm := by
    ext i j
    by_cases h₁ : i=pivotRow n
    · subst i; simp [table,B,pivotRow,q]
    · have h₁' : q.symm i≠zeroBits K := fun e => h₁ (q.symm_apply_eq.mp e)
      by_cases h₂ : j=a
      · subst j; simp [table,B,h₁,h₁']
      · simp only [table,Matrix.of_apply,Matrix.submatrix_apply,B,h₁,h₁',h₂,
          Equiv.apply_eq_iff_eq,if_false,physicalWords]
        exact he a j (siteWord (q.symm i))
  rw [hid,Matrix.det_submatrix_equiv_self]
  exact full_site_rows h hi (q.symm a)

theorem pathReciprocalDetector_witness (n : ℕ) :
    ∃ θ : Coordinates (n+2)→ℝ, eval₂Hom GaussianInt.toComplex (fun j => (θ j:ℂ)) (pathReciprocalDetector n)≠0 := by
  obtain ⟨h,hi,_,_⟩ := onsite_rank_and_integral (n+2)
  exact ⟨_,simple_onsite_detector n h hi⟩

#print axioms simple_onsite_detector
#print axioms pathReciprocalDetector_degree
#print axioms pathReciprocalDetector_witness
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets Filter Topology MeasureTheory ProbabilityTheory Matrix MvPolynomial
open scoped Classical Matrix.Norms.Elementwise
open private numbered_simple path_branches_at_simple from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PauliDetector

/-- The complete detector at every anchor has a polynomial small-value bound in the
Gaussian coupling dimension. Its algebraic degree is cubic in Hilbert dimension. -/
theorem gaussian_reciprocal_detector_tail (n : ℕ) :
    let K := n+2
    let D := 2^K
    let B := D*(2*(D+D*(2*(1+2*D+K*(4*D+2)))))
    ∀ r : ℝ, 0 < r → r≤1 → (Measure.pi fun _ : Coordinates K => gaussianReal 0 1)
      {x | ‖eval₂Hom GaussianInt.toComplex (fun i => (x i:ℂ)) (pathReciprocalDetector n)‖ < r^B} ≤
        ENNReal.ofReal (2*(B:ℝ)*r) := by
  intro K D B
  apply gaussianInt_sublevel_of_degree_le _ B (pathReciprocalDetector_degree n)
  obtain ⟨θ,hθ⟩ := pathReciprocalDetector_witness n
  intro he
  exact hθ ((eval_map _ _ _).symm.trans ((congrArg (eval (fun i => (θ i:ℂ))) he).trans (map_zero _)))

/-- All nonempty squarefree onsite coordinate words have order at most K. On one
Gaussian chain they give a nonsingular reciprocal-response matrix at every eigenline
of every prefix of size at least three. -/
theorem gaussian_reciprocal_site_jets :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let θ := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
      let x := fun i => (θ i:ℂ)
      let hH := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) θ
      ∃ F : Fin (2^K)→(Coordinates K→ℂ)→ℂ,
        (∀ l, AnalyticAt ℂ (F l) x ∧ F l x=(hH.eigenvalues l:ℂ) ∧
          ∀ᶠ y in 𝓝 x, matrixCharpolyRelation (∑ i, y i • chainPauliFin K i,F l y)=0) ∧
          (∀ i, (physicalWords (k+1) i).length≤K) ∧
          ∀ a, (table (pivotRow (k+1)) a (physicalWords (k+1)) F x).det≠0 := by
  have hnon (k : ℕ) := (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae
    (gaussian_ae_of_real_witness GaussianInt.toComplex (pathReciprocalDetector (k+1)) (v:=1) one_ne_zero
      (pathReciprocalDetector_witness (k+1)))
  filter_upwards [ae_all_iff.mpr hnon,numbered_simple] with ω hn hs k
  intro K θ x hH
  obtain ⟨F,_,hf,_⟩ := path_branches_at_simple K θ (hs k)
  have hi : Function.Injective (fun j => F j x) := by
    intro i j he
    rw [(hf i).2.2.1,(hf j).2.2.1] at he
    exact hs k (Complex.ofReal_injective he)
  refine ⟨F,fun j => (hf j).2,physicalWords_length (k+1),?_⟩
  apply (germ_detector (integralGenerators K) GaussianInt.toComplex x F hi
    (fun j => ⟨(hf j).2.1,by simpa only [generators_map] using (hf j).2.2.2⟩)
    K (pivotRow (k+1)) (physicalWords (k+1)) (physicalWords_length (k+1))).mp
  exact hn k

#print axioms gaussian_reciprocal_detector_tail
#print axioms gaussian_reciprocal_site_jets
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
