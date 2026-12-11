import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.ProjectorWeights
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension
import GaloisForLFunctions.HTGeometry.ProjectiveOperatorNormReturnTarget

/-! # Recovering energy-phase ratios from the transport of one observable -/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
open PhaseBoundary.FiniteCertificates.SpectralCoordinates
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Algebra K ℂ]
local notation "Mat" => Matrix I I ℂ

/-- The spectral block of A with output on line i and input on line j.
The scalar coordinate of the block in the energy basis depends on the
eigenvector convention. Its membership in a field after projection does not. -/
def lineProj {M : Mat} (h : M.IsHermitian) (i : I) : Mat :=
  Unitary.conjStarAlgAut ℂ Mat h.eigenvectorUnitary (diagonal fun l => if i=l then 1 else 0)

private theorem projection_entries {M : Mat} (h : M.IsHermitian) (F : IntermediateField K ℂ)
    (hm : EntriesIn F M) (he : ∀ j, (h.eigenvalues j:ℂ)∈F)
    (hi : Function.Injective h.eigenvalues) (i : I) : EntriesIn F (lineProj h i) := by
  intro a b
  have hp := projector_weight_mem F h hm he hi a b i
  change (h.eigenvectorUnitary.val*diagonal (fun l => if i=l then (1:ℂ) else 0)*
    star h.eigenvectorUnitary.val) a b∈F
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact hp

private theorem line_products {M : Mat} (h : M.IsHermitian) (t : ℝ) (i : I) :
    let U := unitaryEvolution M t
    let c := anchorPhase h.eigenvalues i t
    lineProj h i*U=c • lineProj h i ∧ U*lineProj h i=c • lineProj h i := by
  intro U c
  let g := Unitary.conjStarAlgAut ℂ Mat h.eigenvectorUnitary
  let D := diagonal (fun l => anchorPhase h.eigenvalues l t)
  let P : Mat := diagonal (fun l => if i=l then 1 else 0)
  have hU : U=g D := unitaryEvolution_spectral h t
  have h₁ : P*D=c • P := by
    rw [show P=diagonal (fun l => if i=l then (1:ℂ) else 0) from rfl,
      show D=diagonal (fun l => anchorPhase h.eigenvalues l t) from rfl,Matrix.diagonal_mul_diagonal,
      ←Matrix.diagonal_smul]
    congr 1
    funext l
    by_cases hl : i=l
    · subst l; simp [c]
    · simp [hl]
  have h₂ : D*P=P*D := by
    change diagonal _*diagonal _=diagonal _*diagonal _
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext l
    exact mul_comm ..
  change g P*U=c • g P ∧ U*g P=c • g P
  exact ⟨by rw [hU,←map_mul,h₁,map_smul],by rw [hU,←map_mul,h₂,h₁,map_smul]⟩

/-- If U A = B U then every nonzero spectral block of A discloses a
relative phase over the common field of H, the energies, A and B. -/
theorem active_phase_ratio {M : Mat} (h : M.IsHermitian) (F : IntermediateField K ℂ)
    (hm : EntriesIn F M) (he : ∀ j, (h.eigenvalues j:ℂ)∈F) (hi : Function.Injective h.eigenvalues)
    (A B : Mat) (hA : EntriesIn F A) (hB : EntriesIn F B) (t : ℝ)
    (hAB : unitaryEvolution M t*A=B*unitaryEvolution M t) (i j : I)
    (hn : lineProj h i*A*lineProj h j≠0) :
    anchorPhase h.eigenvalues i t/anchorPhase h.eigenvalues j t∈F := by
  let P := lineProj h i
  let Q := lineProj h j
  let U := unitaryEvolution M t
  let p (l : I) := anchorPhase h.eigenvalues l t
  have hP : EntriesIn F P := projection_entries h F hm he hi i
  have hQ : EntriesIn F Q := projection_entries h F hm he hi j
  have heq : p i • (P*A*Q)=p j • (P*B*Q) := calc
    _ = ((P*U)*A)*Q := by rw [(line_products h t i).1,Matrix.smul_mul,Matrix.smul_mul]
    _ = P*B*(U*Q) := by rw [mul_assoc P U A,hAB,←mul_assoc P B U,mul_assoc (P*B) U Q]
    _ = _ := by rw [(line_products h t j).2,Matrix.mul_smul]
  have hex : ∃ a b, (P*A*Q) a b≠0 := by
    by_contra! hz
    exact hn (Matrix.ext fun a b => hz a b)
  obtain ⟨a,b,hab⟩ := hex
  have hentry := congrFun (congrFun heq a) b
  change p i*((P*A*Q) a b)=p j*((P*B*Q) a b) at hentry
  have hrat : p i/p j=(P*B*Q) a b/(P*A*Q) a b := by
    have hpj : p j≠0 := Complex.exp_ne_zero _
    apply (div_eq_div_iff hpj hab).mpr
    simpa only [mul_comm (p j)] using hentry
  rw [show anchorPhase h.eigenvalues i t/anchorPhase h.eigenvalues j t=p i/p j from rfl,hrat]
  exact F.div_mem ((hP.mul hB |>.mul hQ) a b) ((hP.mul hA |>.mul hQ) a b)

#print axioms active_phase_ratio
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
