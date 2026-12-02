import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Compressions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.MaximalError.AngularMesh
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage

/-! # All angular shifts on a common compressed register -/

open Matrix Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section

def phase (t d : ℝ) := Complex.exp ((-(t*d):ℝ)*Complex.I)

private theorem shifted_evolution {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (d t : ℝ) :
    unitaryEvolution (M+(d:ℂ) • 1) t=phase t d • unitaryEvolution M t := by
  let z : ℂ := (-(t*d):ℝ)*Complex.I
  let B := t • ((-Complex.I) • M)
  have hs : t • ((-Complex.I) • (M+(d:ℂ) • 1))=z • 1+B := by
    rw [smul_add,smul_add,add_comm]
    congr 1
    ext i j
    simp only [z,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  have hcomm : Commute (z • (1 : Matrix J J ℂ)) B := by
    change (z • (1 : Matrix J J ℂ))*B=B*(z • 1)
    simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  change NormedSpace.exp _=Complex.exp z • NormedSpace.exp B
  rw [hs,Matrix.exp_add_of_commute _ _ hcomm,exp_complex_smul_one_matrix,Matrix.smul_mul,one_mul]

private theorem target_angle (z : ℂ) (hz : ‖z‖=1) :
    ∃ a∈Set.Icc (0:ℝ) (2*π), Complex.exp ((-a:ℝ)*Complex.I)=z := by
  have hp : Complex.exp ((z.arg:ℂ)*Complex.I)=z := by
    simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
  by_cases h : z.arg≤0
  · refine ⟨-z.arg,⟨neg_nonneg.mpr h,?_⟩,by simpa only [neg_neg] using hp⟩
    linarith only [Complex.neg_pi_lt_arg z,pi_pos]
  · refine ⟨2*π-z.arg,⟨by linarith only [Complex.arg_le_pi z,pi_pos],by linarith only [lt_of_not_ge h]⟩,?_⟩
    have he : ((-(2*π-z.arg):ℝ):ℂ)*Complex.I=(z.arg:ℂ)*Complex.I-2*(π:ℂ)*Complex.I := by
      push_cast; ring
    rw [he,Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one,hp]

/-- When the free longitudinal mass spans a full turn, every desired
angular shift of one and the same active unitary occurs on a sheet,
to an error at most 42t‖u‖ in its scalar phase. -/
theorem compressed_phases {n : ℕ} (u : PathShell n) (S : Finset (Fin (n+2))) {t : ℝ} (ht : 0<t) :
    ∃ R : Finset (Fin (n+2)), S⊆R ∧ R.card≤43*S.card ∧
      ∃ V : unitary (Matrix (S→Bool) (S→Bool) ℂ),
      2*π≤t*(2*∑ i∈Rᶜ, |u (.inl (i,2))|) → ∀ z : ℂ, ‖z‖=1 →
        ∃ (b : Fin (n+2)→Bool) (c : ℂ), ‖c-z‖≤42*t*‖u‖ ∧
          unitaryEvolution (compressed S b (pathHamiltonian u)) t=c • V.val := by
  obtain ⟨R,hSR,hR,x,hx⟩ := common_compressed_generator u S
  let H := pathHamiltonian u
  let A := compressed S x H
  have hA : IsSelfAdjoint A := ((isSelfAdjoint_pathHamiltonian u).isHermitian.submatrix (fill S x)).isSelfAdjoint
  refine ⟨R,hSR,hR,⟨_,unitaryEvolution_mem_unitary hA t⟩,?_⟩
  intro hfull z hz
  obtain ⟨a,ha,hz'⟩ := target_angle z hz
  let r := a/t
  have hr : r∈Set.Icc 0 (2*∑ i∈Rᶜ, |u (.inl (i,2))|) :=
    ⟨div_nonneg ha.1 ht.le,(div_le_iff₀ ht).mpr ((ha.2.trans hfull).trans_eq (mul_comm ..))⟩
  obtain ⟨b,hb⟩ := hx r hr
  let d := pathDiagEnergy u b-pathDiagEnergy u x
  have he : t*r=a := by dsimp only [r]; field_simp
  refine ⟨b,phase t d,?_,?_⟩
  · rw [←hz',←he]
    apply (norm_exp_ofReal_mul_I_sub_le (-(t*d)) (-(t*r))).trans
    rw [neg_sub_neg,←mul_sub,abs_mul,abs_of_pos ht,abs_sub_comm r d]
    exact (mul_le_mul_of_nonneg_left hb.1 ht.le).trans_eq (by ring)
  · rw [hb.2,shifted_evolution]

#print axioms compressed_phases
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
