import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.GaussianPairs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.Measurement
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.JointMarginals.ProductReadings
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.MarkedReflections.PhysicalTest
import GaloisForLFunctions.HTGeometry.PauliTwoLocalLabels

/-! # Sparse preparations versus every eigenstate of the frozen Gaussian chain -/

open Matrix Filter MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
open SpectralApproximation.MarkedReflections
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section

def bitSign {K : ℕ} (v : Fin K) (x : Bits K) : ℝ := if x v then -1 else 1

theorem bitSign_abs {K : ℕ} (v : Fin K) (x : Bits K) : |bitSign v x|=1 := by
  cases h : x v <;> simp [bitSign,h]

theorem zspin_diagonal {n : ℕ} (v : Fin (n+2)) :
    spin v 2=diagonal (fun y => (bitSign v y:ℂ)) := by
  ext x y
  change finitePauliMatrix (pauliZLabel v) x y=_
  rw [finitePauliMatrix_pauliZLabel]
  by_cases h : x=y
  · subst y
    simp only [if_true,diagonal_apply_eq]
    cases hv : x v <;> simp [bitSign,zSign,hv]
  · simp [h]

private theorem untouched_reading {n : ℕ} {F : Finset (Fin (n+2))}
    (C : unitary (Reg (n+2))) (hC : IsSiteSupported F C.val)
    (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ) (v : Fin (n+2)) (hv : v∉F) :
    let W := C*basisUnitary B
    rotatedSpin B v=W.val*diagonal (fun y => (bitSign v y:ℂ))*star W.val := by
  intro W
  have hcomm (a) := commute_of_isSiteSupported_disjoint
    (show Disjoint F {v} by simpa using hv) hC (spin_supported v a)
  have hid (a) : C.val*spin v a*star C.val=spin v a := by
    rw [(hcomm a).eq,mul_assoc,(Unitary.mem_iff.mp C.2).2,mul_one]
  have hconj : rotatedSpin B v=C.val*rotatedSpin B v*star C.val := by
    obtain ⟨c,_,hs⟩ := rotatedSpin_sum B v
    simp only [hs,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hid]
  rw [hconj,rotatedSpin,←zspin_diagonal]
  change _=(C.val*(basisUnitary B).val)*spin v 2*star (C.val*(basisUnitary B).val)
  simp only [star_mul,mul_assoc]

/-- An arbitrary unitary on a sufficiently small fraction of the wires
cannot prepare any energy eigenvector from a product state with squared
overlap above κ. The active wires and the product input may depend on the draw. -/
theorem gaussian_sparse_support_overlap (κ : ℝ) (hκ : 0<κ) :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨pathHamiltonian (pathPauliDisorderShell ω n),isSelfAdjoint_pathHamiltonian _⟩
      ∀ F : Finset (Fin (n+2)), (F.card:ℝ)<c*(n+2) →
        ∀ C : unitary (Reg (n+2)), IsSiteSupported F C.val →
        ∀ (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ) i x,
          ‖((H.2.isHermitian.eigenvectorUnitary⁻¹*(C*basisUnitary B)).val) i x‖^2≤κ := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2/κ)
  obtain ⟨c,hc,hw⟩ := gaussian_spin_pairs q (κ/18) (div_pos hκ (by norm_num))
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with n hn
  intro H F hF C hC B i x
  obtain ⟨v,hv,hpair⟩ := hn F hF
  let m : ℝ := (q:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have hqm := (div_lt_iff₀ hκ).mp hq
  have hscale : 2 ≤ m*κ := by dsimp only [m]; linarith only [hqm,hκ]
  have hmass := prepared_atom H (C*basisUnitary B) (fun j => bitSign (v j)) (fun j => bitSign_abs (v j))
    (fun j => rotatedSpin B (v j)) (fun j => untouched_reading C hC B (v j) (hv j))
    (half_pos hκ).le i x (fun j k h => (rotatedSpin_pair H B _ _ i (fun a b => hpair j k h a b i)).trans_eq
      (by ring : 9*(κ/18)=κ/2))
  push_cast at hmass
  change m^2*_ ≤ m+m^2*(κ/2) at hmass
  have hbound : m+m^2*(κ/2) ≤ m^2*κ := by
    linarith only [mul_le_mul_of_nonneg_left hscale hm.le]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hm)).mp (hmass.trans hbound)

/-- The support bound gives a linear gate floor at every fixed positive
eigenstate fidelity, uniformly over pure product inputs. -/
theorem gaussian_sparse_eigenstate_overlap (κ : ℝ) (hκ : 0<κ) :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨pathHamiltonian (pathPauliDisorderShell ω n),isSelfAdjoint_pathHamiltonian _⟩
      ∀ C : TwoQubitCircuit (n+2), (C.gateCount:ℝ)≤c*(n+2) →
        ∀ (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ) i x,
          ‖((H.2.isHermitian.eigenvectorUnitary⁻¹*(C.eval*basisUnitary B)).val) i x‖^2≤κ := by
  obtain ⟨c,hc,hw⟩ := gaussian_sparse_support_overlap κ hκ
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with n hn
  intro H C hC
  apply hn C.touchedSites _ C.eval C.isSiteSupported_touchedSites
  have ht : (C.touchedSites.card:ℝ)≤2*C.gateCount := by exact_mod_cast C.card_touchedSites_le
  have hvol : 0<c*((n:ℝ)+2) := by positivity
  linarith only [hvol,hC,ht]

/-- Reflections about any bounded number of columns of a sparse
preparation stay at projective distance at least √2 at every date.
Time zero attains this distance. -/
theorem gaussian_sparse_reflection_distance (r : ℕ) :
    ∃ c > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let H : selfAdjoint (Reg (n+2)) := ⟨pathHamiltonian (pathPauliDisorderShell ω n),isSelfAdjoint_pathHamiltonian _⟩
      ∀ C : TwoQubitCircuit (n+2), (C.gateCount:ℝ)≤c*(n+2) →
        ∀ (B : Fin (n+2) → Matrix.unitaryGroup Bool ℂ) (M : Finset (Bits (n+2))), M.Nonempty → M.card≤r →
          IsLeast {d : ℝ | ∃ (t : ℝ) (z : ℂ), ‖z‖=1 ∧
            d=‖z • unitaryEvolution H.val t-reflection (C.eval*basisUnitary B) M‖} (Real.sqrt 2) := by
  let κ : ℝ := 1/(2*((r:ℝ)+1))
  obtain ⟨c,hc,hw⟩ := gaussian_sparse_eigenstate_overlap κ (by dsimp [κ]; positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with ω hω
  filter_upwards [hω] with n hn
  intro H C hC B M hm hsize
  apply least_physical_distance H (C.eval*basisUnitary B) M hm
  intro i
  calc
    _ ≤ ∑ _x∈M, κ := sum_le_sum fun x _ => hn C hC B i x
    _ = (M.card:ℝ)*κ := by simp
    _ ≤ ((r:ℝ)+1)*κ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show M.card≤r+1 by omega)) (by dsimp [κ]; positivity)
    _ = 1/2 := by dsimp only [κ]; field_simp

#print axioms gaussian_sparse_support_overlap
#print axioms gaussian_sparse_eigenstate_overlap
#print axioms gaussian_sparse_reflection_distance
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
