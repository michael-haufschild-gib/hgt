import GaloisForLFunctions.HTGeometry.SchurTriangulation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
import GaloisForLFunctions.HTGeometry.LocalLogarithmRigidity
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! # Partition sums under complex perturbations

The diagonal in a Schur frame has real part bounded by a
doubly stochastic average of the energies plus the perturbation
norm. Jensen therefore costs no factor of the dimension. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
private abbrev Op (ι : Type) := Matrix ι ι ℂ
open _root_.RiemannGaussian.HermitianRankTrace
open private diagonalEnergy_spectral from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis

omit [Nonempty ι] in
private theorem schur (A : Op ι) :
    ∃ U : unitaryGroup ι ℂ,
      ∀ i j, Fintype.equivFin ι j < Fintype.equivFin ι i →
        (U.valᴴ*A*U.val) i j=0 := by
  let e := Fintype.equivFin ι
  obtain ⟨V,T,hl,_,hT,he⟩ :=
    exists_schur_triangulation _ (A.submatrix e.symm e.symm)
  let U := V.submatrix e e
  have hu : U ∈ unitaryGroup ι ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change ((Vᴴ).submatrix e e)*(V.submatrix e e)=1
    rw [submatrix_mul_equiv,hl,submatrix_one_equiv]
  refine ⟨⟨U,hu⟩,?_⟩
  have ha : (A.submatrix e.symm e.symm).submatrix e e = A := by
    ext i j
    simp only [submatrix_apply,Equiv.symm_apply_apply]
  have hb : Uᴴ*A*U=T.submatrix e e := by
    change ((Vᴴ).submatrix e e)*A*V.submatrix e e=_
    rw [←ha,submatrix_mul_equiv,submatrix_mul_equiv,he]
  change ∀ i j, e j < e i → (Uᴴ*A*U) i j=0
  rw [hb]
  exact fun i j h => hT h

omit [Nonempty ι] in
private theorem diagonal_power (A : Op ι)
    (h : ∀ i j, Fintype.equivFin ι j < Fintype.equivFin ι i → A i j=0)
    (m : ℕ) :
    ∀ i, (A^m) i i=(A i i)^m := by
  let e := Fintype.equivFin ι
  have ht : A.BlockTriangular e := fun _ _ h' => h _ _ h'
  induction m with
  | zero => intro i;rw [pow_zero,pow_zero,one_apply_eq]
  | succ m ih =>
    intro i
    rw [pow_succ,Matrix.mul_apply,sum_eq_single i,ih i,pow_succ]
    · intro k _ hk
      rcases lt_or_gt_of_ne (e.injective.ne hk) with h₁|h₁
      · rw [ht.pow m h₁,zero_mul]
      · rw [h k i h₁,mul_zero]
    exact fun hn => (hn (mem_univ _)).elim

private theorem diagonal_exp (A : Op ι)
    (h : ∀ i j, Fintype.equivFin ι j < Fintype.equivFin ι i → A i j=0)
    (i : ι) : exp A i i=Complex.exp (A i i) := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  let L := (Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap
  change L (exp A)=_
  rw [Complex.exp_eq_exp_ℂ,exp_eq_tsum ℂ,exp_eq_tsum ℂ,L.map_tsum (expSeries_summable' (𝕂:=ℂ) A)]
  refine tsum_congr fun m => ?_
  rw [map_smul]
  change _ • (A^m) i i=_
  rw [diagonal_power A h m i]

theorem exp_frame (U : unitaryGroup ι ℂ) (A : Op ι) :
    exp (U.valᴴ*A*U.val)=U.valᴴ * exp A * U.val := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  let W : (Op ι)ˣ := ⟨U.valᴴ,U.val,U.2.1,U.2.2⟩
  exact exp_units_conj W A

theorem trace_frame (U : unitaryGroup ι ℂ) (A : Op ι) :
    trace (U.valᴴ*A*U.val)=trace A := by
  rw [Matrix.trace_mul_cycle,show U.val*U.valᴴ=1 from U.2.2,one_mul]

theorem trace_schur (A : Op ι) :
    ∃ U : unitaryGroup ι ℂ, trace (exp A)=∑ i, Complex.exp ((U.valᴴ*A*U.val) i i) := by
  obtain ⟨U,h⟩ := schur A
  refine ⟨U,?_⟩
  rw [←trace_frame U (exp A),←exp_frame,Matrix.trace]
  exact sum_congr rfl fun i _ => diagonal_exp _ h i

/-- Exponentiating a real scalar multiple retains the same frame. -/
theorem exp_spectral {A : Op ι} (h : A.IsHermitian) (β : ℝ) :
    exp (β • A)=h.eigenvectorUnitary.val *
      diagonal (fun i => (Real.exp (β*h.eigenvalues i):ℂ)) * h.eigenvectorUnitary.valᴴ := by
  let U := h.eigenvectorUnitary
  let λ₀ := fun i => (h.eigenvalues i:ℂ)
  have he : β • A=(U⁻¹).valᴴ * diagonal (β • λ₀) * (U⁻¹).val := by
    change _=(U.valᴴ)ᴴ*diagonal (β • λ₀)*U.valᴴ
    rw [conjTranspose_conjTranspose,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (β • ·) (isHermitian_eq_conj_diagonal h)
  rw [he,exp_frame,exp_diagonal_entries]
  change (U.valᴴ)ᴴ * _ * U.valᴴ=_
  rw [conjTranspose_conjTranspose]
  simp only [Pi.smul_apply,λ₀,U,Complex.real_smul,Complex.ofReal_exp,Complex.ofReal_mul]

theorem trace_weighted {A : Op ι} (h : A.IsHermitian) (β : ℝ) (Z : Op ι) :
    trace (exp (β • A)*Z)=∑ i, (Real.exp (β*h.eigenvalues i):ℂ) *
      (h.eigenvectorUnitary.valᴴ * Z * h.eigenvectorUnitary.val) i i := by
  let U := h.eigenvectorUnitary.val
  let D := diagonal fun i => (Real.exp (β*h.eigenvalues i):ℂ)
  rw [exp_spectral h]
  have he : trace (U * D * Uᴴ * Z)=trace (D * (Uᴴ * Z * U)) := by
    rw [mul_assoc (U * D),mul_assoc U,Matrix.trace_mul_comm]
    simp only [mul_assoc]
  rw [he,Matrix.trace]
  exact sum_congr rfl fun i _ => diagonal_mul _ _ _ _

theorem trace_partition {A : Op ι} (h : A.IsHermitian) (β : ℝ) :
    trace (exp (β • A))=((∑ i, Real.exp (β*h.eigenvalues i):ℝ):ℂ) := by
  rw [←mul_one (exp _),trace_weighted h,mul_one,
    show h.eigenvectorUnitary.valᴴ*h.eigenvectorUnitary.val=1 from h.eigenvectorUnitary.2.1,
    Complex.ofReal_sum]
  simp only [Matrix.one_apply_eq,mul_one]

private theorem diagonal_average {A : Op ι} (h : A.IsHermitian) (β : ℝ) (U : unitaryGroup ι ℂ) :
    ∑ i, Real.exp (β*diagonalEnergy U A i) ≤ ∑ i, Real.exp (β*h.eigenvalues i) := by
  let W := U⁻¹*h.eigenvectorUnitary
  let p := normSqMatrix W.val
  obtain ⟨hn,hr,hc⟩ := mem_doublyStochastic_iff_sum.mp
    (normSqMatrix_mem_doublyStochastic_of_unitary W.2)
  have hw (i) : β*diagonalEnergy U A i=∑ j, p i j*(β*h.eigenvalues j) := by
    rw [diagonalEnergy_spectral U h,rowMean,Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [hw]
  have hrow (i : ι) : Real.exp (∑ j, p i j*(β*h.eigenvalues j)) ≤
      ∑ j, p i j*Real.exp (β*h.eigenvalues j) := by
    exact convexOn_exp.map_sum_le (t:=univ) (w:=p i) (p:=fun j => β*h.eigenvalues j)
      (fun j _ => hn i j) (hr i) (fun _ _ => Set.mem_univ _)
  refine (sum_le_sum fun i _ => hrow i).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [←sum_mul,show (∑ i, p i j)=1 from hc j,one_mul]

/-- No commutation, reality or normality of the perturbation is needed. -/
theorem norm_trace_exp {A : Op ι} (h : A.IsHermitian) (β : ℝ) (E : Op ι) :
    ‖trace (exp (β • A + E))‖ ≤ Real.exp ‖E‖ * ∑ i, Real.exp (β*h.eigenvalues i) := by
  obtain ⟨U,he⟩ := trace_schur (β • A + E)
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (diagonal_average h β U) (Real.exp_pos _).le))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hn := (Complex.re_le_norm _).trans (norm_entry_le_l2_opNorm (U.valᴴ * E * U.val) i i)
  rw [CStarRing.norm_mul_mem_unitary _ U.2,
    CStarRing.norm_mem_unitary_mul _ (show U.valᴴ ∈ unitary (Op ι) from (U⁻¹).2)] at hn
  rw [Complex.norm_exp,←Real.exp_add,Real.exp_le_exp,mul_add,add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.add_apply,Complex.add_re,Matrix.smul_apply,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_comm ‖E‖]
  exact add_le_add le_rfl hn

#print axioms trace_partition
#print axioms norm_trace_exp

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
