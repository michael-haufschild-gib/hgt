import GaloisForLFunctions.HTGeometry.SchurTriangulation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
import GaloisForLFunctions.HTGeometry.LocalLogarithmRigidity
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import GaloisForLFunctions.HTGeometry.TwoTimeDuhamelObserverCoercivityLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Liouville
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Grid
import GaloisForLFunctions.HTGeometry.HermitianSubmoduleTraceOrthonormal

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

/-! ## An inserted observable in the complex partition sum

The trace derivative is an insertion by Duhamel and cyclicity.
Cauchy on the unit circle inherits the external partition factor
from the scalar trace estimate. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
open Filter Topology

theorem analytic_insertion (A E Z : Op ι) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => trace (exp (A+w • E)*Z)) z := by
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have h : AnalyticAt ℂ (fun w : ℂ => A+w • E) z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (L.analyticAt _).comp (((exp_analytic (𝕂:=ℂ) _).comp h).mul (analyticAt_const (v:=Z)))

theorem entire_trace (A Z : Op ι) :
    Differentiable ℂ fun z : ℂ => trace (exp (A+z • Z)) := by
  intro z
  simpa only [mul_one] using (analytic_insertion A Z 1 z).differentiableAt

private def kernel (A Z : Op ι) (z : ℂ) (s : ℝ) :=
  exp A * exp (s • (-A)) * Z * exp (s • (A+z • Z))

private theorem kernel_zero (A Z : Op ι) (s : ℝ) :
    trace (kernel A Z 0 s)=trace (exp A*Z) := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  have he : exp (s • A) * (exp A * exp (s • (-A)))=exp A := by
    rw [smul_neg,←mul_assoc,←exp_add_of_commute ((Commute.refl A).smul_left s),
      ←exp_add_of_commute (((Commute.refl _).add_left ((Commute.refl A).smul_right s)).neg_right),
      add_comm (s • A) A,add_assoc,add_neg_cancel,add_zero]
  rw [kernel,zero_smul,add_zero,Matrix.trace_mul_cycle,he]

private theorem quotient (A Z : Op ι) (z : ℂ) :
    trace (exp (A+z • Z))-trace (exp A)=
      z • ∫ s : ℝ in 0..1, trace (kernel A Z z s) := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  let L := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have hc : Continuous (kernel A Z z) := by unfold kernel; fun_prop
  have he := exp_sub_exp_eq_intervalIntegral_duhamel A (A+z • Z) 1
  simp only [one_smul,add_sub_cancel_left,Matrix.mul_smul,Matrix.smul_mul] at he
  change L (exp (A+z • Z))-L (exp A)=
    z • ∫ s : ℝ in 0..1, L (kernel A Z z s)
  rw [←map_sub,he,intervalIntegral.integral_smul,map_smul,
    L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  rfl

theorem trace_derivative (A Z : Op ι) :
    HasDerivAt (fun z : ℂ => trace (exp (A+z • Z))) (trace (exp A*Z)) 0 := by
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  let g := fun z : ℂ => ∫ s : ℝ in 0..1, trace (kernel A Z z s)
  have hg : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun z s => trace (kernel A Z z s))
    apply Continuous.matrix_trace
    simp only [Function.uncurry,kernel]
    fun_prop
  have h₀ : g 0=trace (exp A*Z) := by
    simp [g,kernel_zero,intervalIntegral.integral_const]
  rw [hasDerivAt_iff_tendsto_slope_zero,←h₀]
  refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  simp only [zero_add,zero_smul,add_zero,quotient,inv_smul_smul₀ hn]
  rfl

theorem insertion_bound {A : Op ι} (h : A.IsHermitian) (β : ℝ) (E Z : Op ι) :
    ‖trace (exp (β • A+E)*Z)‖ ≤ Real.exp (‖E‖+‖Z‖)*∑ i, Real.exp (β*h.eigenvalues i) := by
  rw [←(trace_derivative (β • A+E) Z).deriv]
  have hn : 0 ≤ ∑ i, Real.exp (β*h.eigenvalues i) :=
    sum_nonneg fun i _ => (Real.exp_pos _).le
  apply le_trans _ (div_one _).le
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1)
    (entire_trace (β • A+E) Z).diffContOnCl
  intro z hz
  have he : ‖z‖=1 := by simpa [Metric.mem_sphere] using hz
  rw [add_assoc]
  apply (norm_trace_exp h β (E+z • Z)).trans
  apply mul_le_mul_of_nonneg_right _ hn
  apply Real.exp_le_exp.mpr
  exact (norm_add_le ..).trans_eq (by rw [norm_smul,he,one_mul])

#print axioms trace_derivative
#print axioms insertion_bound

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## Interpolation of Gibbs averages

Normalize the entire determinant by the fixed partition sums
at the calibration. At real arguments the correction back to
the actual Gibbs probabilities is a product of row factors. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {q : ℕ} {B : ℝ}

def denominator (A : Op ι) (β : ℝ) := (trace (exp (β • A))).re

def inserted (A Z : Op ι) (β : ℝ) := (trace (exp (β • A)*Z)).re

def averages (A : Op ι) (Z : Fin q → Op ι) (B : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => inserted A (Z j) (temperature B i)/denominator A (temperature B i)

def extended (A E : Op ι) (Z : Fin q → Op ι) (B : ℝ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    let β := temperature B i
    trace (exp (β • A+z • (β • E))*Z j)/(denominator A β:ℂ)

theorem denominator_eq {A : Op ι} (h : A.IsHermitian) (β : ℝ) :
    denominator A β = ∑ i, Real.exp (β*h.eigenvalues i) := by
  rw [denominator,trace_partition h,Complex.ofReal_re]

theorem denominator_pos {A : Op ι} (h : A.IsHermitian) (β : ℝ) : 0 < denominator A β := by
  rw [denominator_eq h]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem entire (A E : Op ι) (Z : Fin q → Op ι) (B : ℝ) :
    Differentiable ℂ fun z => (extended A E Z B z).det := by
  simp only [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply differentiable_const.mul
  apply Differentiable.fun_finsetProd
  intro j _
  exact (show Differentiable ℂ (fun z => trace
    (exp (temperature B (σ j) • A+z • (temperature B (σ j) • E))*Z j)) from
      fun z => (analytic_insertion _ _ _ z).differentiableAt).div_const _

theorem extended_real {A E : Op ι} {Z : Fin q → Op ι} (hA : A.IsHermitian)
    (hZ : ∀ j, (Z j).IsHermitian) (t : ℝ) (hH : (A+t • E).IsHermitian) (B : ℝ) :
    ((extended A E Z B t).det).re =
      (∏ i, denominator (A+t • E) (temperature B i)/denominator A (temperature B i)) *
        (averages (A+t • E) Z B).det := by
  let H := A+t • E
  let v (i : Fin q) := denominator H (temperature B i)/denominator A (temperature B i)
  let M := Matrix.of fun i j => v i*averages H Z B i j
  have he : extended A E Z B t=Complex.ofRealHom.mapMatrix M := by
    ext i j
    let β := temperature B i
    have hd : (β • H).IsHermitian := hH.smul (show IsSelfAdjoint β from star_trivial β)
    have hc : β • A+(t:ℂ) • (β • E)=β • H := by
      rw [Complex.coe_smul,smul_comm t β,←smul_add]
    rw [extended,Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    change trace (exp (β • A+(t:ℂ) • (β • E))*Z j)/(denominator A β:ℂ)=
      (((denominator H β/denominator A β)*(inserted H (Z j) β/denominator H β):ℝ):ℂ)
    rw [hc,trace_mul_eq_ofReal_re hd.exp (hZ j),←Complex.ofReal_div]
    change ((inserted H (Z j) β/denominator A β:ℝ):ℂ)=_
    apply congrArg Complex.ofReal
    have h₁ : 0 < denominator H β := denominator_pos hH _
    have h₂ := denominator_pos hA β
    field_simp
  rw [he,←RingHom.map_det,show Complex.ofRealHom M.det=(M.det:ℂ) from rfl,Complex.ofReal_re]
  exact Matrix.det_mul_column v (averages H Z B)

private theorem norm_det (A : Matrix (Fin q) (Fin q) ℂ) {L : ℝ} (h : ∀ i j, ‖A i j‖ ≤ L) :
    ‖A.det‖ ≤ q.factorial*L^q := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have hb (σ : Equiv.Perm (Fin q)) :
      ‖((Equiv.Perm.sign σ:ℤ):ℂ)*∏ i, A (σ i) i‖ ≤ L^q := by
    have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖=1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h' <;> simp [h']
    rw [norm_mul,hs,one_mul,norm_prod]
    exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  refine (sum_le_sum fun σ _ => hb σ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

def entryPrice (q : ℕ) := (2:ℝ)^(2*q^22)

theorem factorial_bound (q : ℕ) : (q.factorial:ℝ) ≤ 2^(q*q) := by
  rw [pow_mul]
  exact_mod_cast ((Nat.factorial_le_pow q).trans
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le q))

theorem product_price (hq : 1024 ≤ q) : q.factorial*(entryPrice q)^q ≤ 2^(q^24) := by
  apply (mul_le_mul_of_nonneg_right (factorial_bound q)
    (by unfold entryPrice;positivity : 0 ≤ (entryPrice q)^q)).trans
  rw [entryPrice,←pow_mul,←pow_add]
  have h₁ : q*q ≤ q^23 := (sq q).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : 3*q^23 ≤ q^24 :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ q)).trans_eq (pow_succ' q 23).symm
  exact pow_le_pow_right₀ (by norm_num) (by rw [mul_assoc,←pow_succ];omega)

theorem perturbation_price {E : Op ι} (hq : 1024 ≤ q) (hE : ‖E‖ ≤ 2*(q:ℝ)^19)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ (q:ℝ)^2) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    Real.exp (‖z • (β • E)‖+2) ≤ entryPrice q := by
  apply exp_bound
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hβ,Nat.cast_pow]
  have hl : 1024 ≤ (q:ℝ) := by exact_mod_cast hq
  have hh : 1 ≤ (q:ℝ)^21 := one_le_pow₀ (by linarith only [hl])
  have h := mul_le_mul hz (mul_le_mul hβ' hE (norm_nonneg _) (sq_nonneg _))
    (mul_nonneg hβ (norm_nonneg _)) (by norm_num)
  linarith only [h,hh,mul_le_mul_of_nonneg_left hl (show 0 ≤ (q:ℝ)^21 by positivity)]

theorem extended_bound {A E : Op ι} {Z : Fin q → Op ι} (hq : 1024 ≤ q)
    (hA : A.IsHermitian) (hE : ‖E‖ ≤ 2*(q:ℝ)^19) (hZ : ∀ j, ‖Z j‖ ≤ 2)
    (hB : 1 ≤ B) (hb : B ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 3) :
    ‖(extended A E Z B z).det‖ ≤ 2^(q^24) := by
  refine (norm_det _ ?_).trans (product_price hq)
  intro i j
  let β := temperature B i
  have h := temperature_bounds hB hb i
  have hv : 0 < denominator A β := denominator_pos hA _
  change ‖trace (exp (β • A+z • (β • E))*Z j)/(denominator A β:ℂ)‖≤_
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,div_le_iff₀ hv]
  refine (insertion_bound hA β _ (Z j)).trans ?_
  rw [←denominator_eq hA]
  exact mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr (add_le_add le_rfl (hZ j))).trans
      (perturbation_price hq hE (zero_le_one.trans (hB.trans h.1)) h.2 hz)) hv.le

theorem ratio {A E : Op ι} (hq : 1024 ≤ q) (hA : A.IsHermitian)
    (hE : ‖E‖ ≤ 2*(q:ℝ)^19) (hB : 1 ≤ B) (hb : B ≤ q)
    {t : ℝ} (ht : |t| ≤ 3) (i : Fin q) :
    denominator (A+t • E) (temperature B i)/denominator A (temperature B i) ≤ entryPrice q := by
  let β := temperature B i
  have h := temperature_bounds hB hb i
  have hv := denominator_pos hA β
  have ht' : ‖(t:ℂ)‖ ≤ 3 := by rw [Complex.norm_real,Real.norm_eq_abs];exact ht
  rw [div_le_iff₀ hv]
  unfold denominator
  rw [smul_add,smul_comm β t,←Complex.coe_smul t]
  apply (Complex.re_le_norm _).trans
  apply (norm_trace_exp hA β _).trans
  rw [←denominator_eq hA]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))).trans
      (perturbation_price hq hE (zero_le_one.trans (hB.trans h.1)) h.2 ht')) hv.le

theorem witness_price (hq : 1024 ≤ q) : tiny (q^8) ≤ Real.exp (-(2*(q:ℝ)^7))/2 := by
  have he : 2*(q:ℝ)^7 ≤ ((2*q^7:ℕ):ℝ) := by push_cast;exact le_rfl
  have h := exp_bound he
  rw [Real.exp_neg,←one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) ((mul_le_mul_of_nonneg_right h two_pos.le).trans
    (by rw [←pow_succ];apply pow_le_pow_right₀ (by norm_num);rw [pow_succ']
        have h₁ := Nat.mul_le_mul_right (q^7) hq
        have h₂ : 0 < q^7 := pow_pos (by omega) _
        omega))

theorem tested {A E : Op ι} {Z : Fin q → Op ι} (hq : 1024 ≤ q)
    (hA : A.IsHermitian) (hE : ‖E‖ ≤ 2*(q:ℝ)^19)
    (hZ : ∀ j, (Z j).IsHermitian) (hn : ∀ j, ‖Z j‖ ≤ 2)
    (hB : 1 ≤ B) (hb : B ≤ q) (h : Calibrated B (averages A Z B)) :
    Tested q (fun z => (extended A E Z B z).det) := by
  refine ⟨entire ..,?_,fun _ hz => extended_bound hq hA hE hn hB hb hz⟩
  have h₀ := extended_real (E:=E) hA hZ 0 (by simpa using hA) B
  simp only [Complex.ofReal_zero,zero_smul,add_zero,div_self (denominator_pos hA _).ne',
    prod_const_one,one_mul] at h₀
  rw [h₀]
  exact (witness_price hq).trans ((calibrated_lower (by omega) hB hb h).trans (le_abs_self _))

theorem corrected {A E : Op ι} {Z : Fin q → Op ι} (hq : 1024 ≤ q)
    (hA : A.IsHermitian) (hE : ‖E‖ ≤ 2*(q:ℝ)^19) (hZ : ∀ j, (Z j).IsHermitian)
    (hB : 1 ≤ B) (hb : B ≤ q) {t : ℝ} (ht : |t| ≤ 3) (hH : (A+t • E).IsHermitian)
    (h : |(averages (A+t • E) Z B).det| ≤ tiny (q^29)) :
    |((extended A E Z B t).det).re| ≤ tiny (q^28) := by
  let v (i : Fin q) := denominator (A+t • E) (temperature B i)/denominator A (temperature B i)
  have hp (i : Fin q) : 0 ≤ v i :=
    (div_pos (denominator_pos hH _) (denominator_pos hA _)).le
  have hv : (∏ i, v i) ≤ (2:ℝ)^(q^24) := by
    apply (prod_le_prod (fun i _ => hp i) (fun i _ => ratio hq hA hE hB hb ht i)).trans
    rw [prod_const,card_univ,Fintype.card_fin]
    have hf : (1:ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
    exact (le_mul_of_one_le_left (by unfold entryPrice;positivity) hf).trans (product_price hq)
  rw [extended_real hA hZ t hH,abs_mul,abs_of_nonneg (prod_nonneg fun i _ => hp i)]
  refine (mul_le_mul hv h (abs_nonneg _) (by positivity)).trans (tiny_ratio ?_)
  have hp' := Nat.pow_le_pow_right (by omega : 0 < q) (by norm_num : 24 ≤ 28)
  have h₂ := Nat.mul_le_mul_left (q^28) hq
  rw [pow_succ]
  omega

#print axioms tested
#print axioms corrected

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## One isolated longitudinal field

Conjugation by a local flip exchanges the two thermal sectors.
The exterior partition function cancels even when its internal
interactions do not commute. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem exponential_sector {A P : Op ι} {r : ℝ} (h : A*P=r • P) :
    exp A*P=Real.exp r • P := by
  have hp (k : ℕ) : A^k*P=r^k • P := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mul,one_smul]
    | succ k ih =>
      rw [pow_succ,mul_assoc,h,Matrix.mul_smul,ih,smul_smul,pow_succ']
  have ht := ((expSeries_summable' (𝕂:=ℝ) A).hasSum.mul_right P)
  have hu := ((expSeries_summable' (𝕂:=ℝ) r).hasSum.smul_const P)
  rw [Real.exp_eq_exp_ℝ,exp_eq_tsum ℝ,exp_eq_tsum ℝ]
  simp only [Matrix.smul_mul,hp,smul_smul] at ht
  simp only [smul_eq_mul] at hu
  exact ht.unique hu

private theorem sector_flip {V X Z : Op ι}
    (hx : X*X=1) (hz : X*Z=-(Z*X)) (hc : Commute X V) :
    trace (V*(1-Z))=trace (V*(1+Z)) := by
  have h : (1-Z)*X=X*(1+Z) := by
    rw [sub_mul,one_mul,mul_add,mul_one,hz,sub_eq_add_neg]
  calc
    _ = trace (V*(1-Z)*(X*X)) := by rw [hx,mul_one]
    _ = trace (X*(V*(1-Z))*X) := by rw [←mul_assoc,Matrix.trace_mul_cycle]
    _ = trace (V*(1+Z)) := by
      rw [←mul_assoc,hc.eq,mul_assoc _ (1-Z) _,h,←mul_assoc,
        mul_assoc V X X,hx,mul_one]

private theorem sector_equation (W X Z : Op ι) (hX : X*X=1) (hZ : Z*Z=1)
    (hx : Commute X W) (hz : Commute W Z) (ha : X*Z=-(Z*X)) (r : ℝ) :
    trace (exp (W+r • Z)*(1+Z)) =
      (Real.exp (2*r):ℂ)*trace (exp (W+r • Z)*(1-Z)) := by
  have h₁ : (r • Z)*(1+Z)=r • (1+Z) := by
    rw [Matrix.smul_mul,mul_add,mul_one,hZ,add_comm]
  have h₂ : (r • Z)*(1-Z)=(-r) • (1-Z) := by
    rw [Matrix.smul_mul,mul_sub,mul_one,hZ,neg_smul,←smul_neg,neg_sub]
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  rw [exp_add_of_commute (hz.smul_right r),mul_assoc,mul_assoc (exp W),
    exponential_sector h₁,exponential_sector h₂,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,sector_flip hX ha hx.exp_right,
    Complex.real_smul,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
    ←Real.exp_add,show 2*r + -r=r by ring]

theorem isolated_weight {A W X Z : Op ι} {h β : ℝ} (hA : A.IsHermitian)
    (he : A=W+h • Z) (hX : X*X=1) (hZ : Z*Z=1) (hx : Commute X W)
    (hz : Commute W Z) (ha : X*Z=-(Z*X)) :
    inserted A (1-Z) β / denominator A β =
      2/(1+Real.exp (2*β*h)) := by
  have hsum : trace (exp (β • A)*(1-Z))+trace (exp (β • A)*(1+Z))=
      trace (exp (β • A))+trace (exp (β • A)) := by
    rw [←Matrix.trace_add,←mul_add,show (1-Z)+(1+Z)=1+(1:Op ι) by abel,
      mul_add,mul_one,Matrix.trace_add]
  have h := sector_equation (β • W) X Z hX hZ (hx.smul_right β)
    (hz.smul_left β) ha (β*h)
  rw [←smul_smul,←smul_add,←he,←mul_assoc] at h
  rw [h] at hsum
  have hr := congrArg Complex.re hsum
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hr
  rw [div_eq_div_iff (denominator_pos hA _).ne'
    (ne_of_gt (by positivity : 0 < 1+Real.exp (2*β*h)))]
  unfold inserted denominator
  linarith only [hr]

theorem weight_bounds {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 2/(1+Real.exp x) ∧ 2/(1+Real.exp x) ≤ 2*Real.exp (-x) := by
  have h := Real.exp_pos x
  have he := Real.one_le_exp hx
  rw [Real.exp_neg,←one_div,mul_one_div]
  exact ⟨(div_le_div_iff₀ h (by positivity)).mpr (by linarith only [he]),
    div_le_div_of_nonneg_left two_pos.le h (le_add_of_nonneg_left zero_le_one)⟩

#print axioms isolated_weight

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
