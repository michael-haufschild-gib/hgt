import GaloisForLFunctions.HTGeometry.GeneralParametricEigenbranch
import GaloisForLFunctions.HTGeometry.AffineEigenbranchGeneralSecondOrderLaw
import GaloisForLFunctions.HTGeometry.HermitianInertia

/-! # First derivatives from a two-sided eigenmatrix of nonzero trace -/

open Matrix Finset Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℂ

/-- In a simple diagonal basis a two-sided eigenmatrix is supported at
the single diagonal position of its energy. -/
private theorem diagonal_reading {e : ι → ℂ} (hi : Function.Injective e) {E : Mat ι}
    (j : ι) (hl : diagonal e * E = e j • E) (hr : E * diagonal e = e j • E)
    (Z : Mat ι) : trace (E * Z) = Z j j * trace E := by
  have row (a b : ι) (h : a ≠ j) : E a b = 0 := by
    have he := congrArg (fun M : Mat ι => M a b) hl
    simp only [diagonal_mul,Matrix.smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp (by rw [sub_mul,he,sub_self] : (e a - e j)*E a b=0)).resolve_left
      (sub_ne_zero.mpr (hi.ne h))
  have col (b : ι) (h : b ≠ j) : E j b = 0 := by
    have he := congrArg (fun M : Mat ι => M j b) hr
    simp only [mul_diagonal,Matrix.smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp (by rw [sub_mul,mul_comm (e b),he,sub_self] :
      (e b - e j)*E j b=0)).resolve_left (sub_ne_zero.mpr (hi.ne h))
  rw [Matrix.trace,Matrix.trace,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [diag_apply,diag_apply,Matrix.mul_apply]
  by_cases h : a=j
  · subst a
    rw [sum_eq_single j,mul_comm]
    · exact fun b _ hb => by rw [col b hb,zero_mul]
    · simp
  · simp [fun k => row a k h]

private theorem conj_mul (U A B : Mat ι) (hu : U * Uᴴ = 1) :
    Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
  rw [←Matrix.mul_assoc (Uᴴ * A * U),←Matrix.mul_assoc,Matrix.mul_assoc (Uᴴ * A) U,hu,
    Matrix.mul_one,Matrix.mul_assoc Uᴴ A B]

private theorem conj_trace (U E : Mat ι) (hu : U * Uᴴ = 1) :
    trace (Uᴴ * E * U) = trace E := by
  rw [trace_mul_cycle,hu,one_mul]

private theorem conjugated_energy {H : Mat ι} (hH : H.IsHermitian) :
    let U : Mat ι := hH.eigenvectorUnitary
    U * Uᴴ = 1 ∧ Uᴴ * H * U = diagonal (fun j => (hH.eigenvalues j:ℂ)) := by
  intro U
  have hu : U * Uᴴ = 1 := (Unitary.mem_iff.mp hH.eigenvectorUnitary.2).2
  exact ⟨hu,conjTranspose_mul_mul_eigenvectorUnitary hH⟩

/-- A nonzero diagonal trace in the eigenbasis certifies membership in
the actual Hermitian spectrum. -/
theorem sector_energy {H E : Mat ι} (hH : H.IsHermitian) {a : ℝ}
    (ht : trace E ≠ 0) (hl : H * E = a • E) : ∃ j, hH.eigenvalues j = a := by
  let U : Mat ι := hH.eigenvectorUnitary
  let A := Uᴴ * E * U
  let e := fun j => (hH.eigenvalues j : ℂ)
  obtain ⟨hu,hd⟩ : U * Uᴴ = 1 ∧ Uᴴ * H * U = diagonal e := conjugated_energy hH
  have ha : diagonal e * A = a • A := by
    rw [←hd,show A = Uᴴ * E * U from rfl,conj_mul U H E hu,hl,Matrix.mul_smul,Matrix.smul_mul]
  by_contra! h
  apply ht
  rw [←conj_trace U E hu,Matrix.trace]
  apply sum_eq_zero
  intro j _
  change A j j = 0
  have he := congrArg (fun M : Mat ι => M j j) ha
  simp only [diagonal_mul,Matrix.smul_apply,Complex.real_smul] at he
  exact (mul_eq_zero.mp (by rw [sub_mul,he,sub_self] : (e j - (a:ℂ))*A j j=0)).resolve_left
    (sub_ne_zero.mpr (fun hz => h j (Complex.ofReal_injective hz)))

/-- The derivative of any analytic root through the selected simple energy
is its trace reading, divided by the total trace. -/
theorem sector_slope {H E : Mat ι} (hH : H.IsHermitian) (hi : Function.Injective hH.eigenvalues)
    (j : ι) (hl : H * E = hH.eigenvalues j • E) (hr : E * H = hH.eigenvalues j • E)
    (Z : Mat ι) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = (hH.eigenvalues j:ℂ))
    (hz : ∀ᶠ z in 𝓝 0, matrixCharpolyRelation (H + z • Z, f z) = 0) :
    trace (E * Z) = deriv f 0 * trace E := by
  let U : Mat ι := hH.eigenvectorUnitary
  let e := fun j => (hH.eigenvalues j : ℂ)
  obtain ⟨hu,hd⟩ : U * Uᴴ = 1 ∧ Uᴴ * H * U = diagonal e := conjugated_energy hH
  have hu' : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  have he : Function.Injective e := Complex.ofReal_injective.comp hi
  have hroot : ∀ᶠ z in 𝓝 0, matrixCharpolyRelation (diagonal e + z • (Uᴴ * Z * U), f z) = 0 := by
    filter_upwards [hz] with z h
    rw [←matrixCharpolyRelation_unitary_conj hu',Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,hd] at h
    exact h
  have hs : (hH.eigenvalues j:ℂ) • E = hH.eigenvalues j • E := by
    ext a b
    exact Complex.real_smul.symm
  have h₁ : diagonal e * (Uᴴ * E * U) = e j • (Uᴴ * E * U) := by
    rw [←hd,conj_mul U H E hu,hl,←hs,Matrix.mul_smul,Matrix.smul_mul]
  have h₂ : Uᴴ * E * U * diagonal e = e j • (Uᴴ * E * U) := by
    rw [←hd,conj_mul U E H hu,hr,←hs,Matrix.mul_smul,Matrix.smul_mul]
  rw [affineEigenbranch_firstDerivative_eq_diagonal e he _ j _ hf h0 hroot,
    ←conj_trace U (E * Z) hu,←conj_mul U E Z hu,diagonal_reading he j h₁ h₂,conj_trace U E hu]

#print axioms sector_slope
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
