import GaloisForLFunctions.HTGeometry.UniformObservations.MixingDefect
import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnRange

/-!
# Composition from closure of one set under midpoints

The test reads only whether a single input is accepted. In the finite
exclusion model the set passes precisely when the alternatives carry
a coherent response, necessarily unique up to reversal. In this case
the scalar satisfies a stronger strict midpoint inequality.
-/

open Finset Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture

open Activation Polar

section Rectangles

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem moment_weight (A : Matrix X Y ℂ) : moment A = (weight (A*Aᴴ) : ℂ) := by
  rw [← trace_weight,conjTranspose_mul,conjTranspose_conjTranspose,moment,squareTrace]

theorem moment_nonneg (A : Matrix X Y ℂ) : 0 ≤ (moment A).re := by
  rw [moment_weight,ofReal_re]
  exact weight_nonneg _

theorem moment_zero (A : Matrix X Y ℂ) : (moment A).re = 0 ↔ A = 0 := by
  rw [moment_weight,ofReal_re,weight_zero]
  refine ⟨fun e => ?_,by rintro rfl; rw [Matrix.zero_mul]⟩
  have t := trace_weight A
  rw [e,trace_zero,eq_comm,ofReal_eq_zero,weight_zero] at t
  exact t

theorem cross_weight (A B : Matrix X Y ℂ) :
    ((A*Aᴴ)*(B*Bᴴ)).trace = (weight (Aᴴ*B) : ℂ) := by
  rw [← trace_weight,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc A Aᴴ,trace_mul_comm A]
  simp only [Matrix.mul_assoc]

/-- Exact midpoint remainder, with a quartic term and two quadratic terms
in the displacement B. All three are squared lengths. -/
theorem midpoint_identity (A B : Matrix X Y ℂ) :
    (moment (A+B)).re + (moment (A-B)).re =
      2 * ((moment A).re + (moment B).re + 2 * weight (Aᴴ*B)
        + weight (A*Bᴴ + B*Aᴴ)) := by
  have h : squareTrace (A*Bᴴ + B*Aᴴ) = (weight (A*Bᴴ + B*Aᴴ) : ℂ) := by
    rw [← trace_weight,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_conjTranspose,add_comm (B*Aᴴ),squareTrace]
  rw [← add_re,real_pair,plus,cross_weight,h,← moment,← moment,two_mul]
  simp only [add_re,ofReal_re,two_mul]

theorem midpoint_bound (A B : Matrix X Y ℂ) :
    2 * ((moment A).re + (moment B).re) ≤
      (moment (A+B)).re + (moment (A-B)).re := by
  rw [midpoint_identity]
  linarith only [weight_nonneg (Aᴴ*B),weight_nonneg (A*Bᴴ + B*Aᴴ)]

#print axioms moment_zero
#print axioms midpoint_identity
#print axioms midpoint_bound

end Rectangles

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}

theorem reading_nonneg (h : Binary.Responds N m) (z : E → ℂ) : 0 ≤ (returned N z).re := by
  rw [as_trace h]
  exact moment_nonneg _

theorem reading_zero (h : Binary.Responds N m) (z : E → ℂ) :
    (returned N z).re = 0 ↔ z = 0 := by
  rw [as_trace h,moment_zero,← h.matrix_zero,h.matrix_injective.eq_iff]

theorem midpoint (h : Binary.Responds N m) (z w : E → ℂ) :
    2 * ((returned N z).re + (returned N w).re) ≤
      (returned N (z+w)).re + (returned N (z-w)).re := by
  simp only [as_trace h]
  exact midpoint_bound (h.matrix z) (h.matrix w)

theorem closed (h : Binary.Responds N m) : Mixes (accepted (returned N)) := by
  intro z w a b
  refine ⟨(Reality.reality_iff _).mpr h.pairs _,reading_nonneg h _,?_⟩
  linarith only [midpoint h z w,a.2.2,b.2.2,reading_nonneg h w]

/-- One calibrated radial test at height r uses only membership at one. -/
def gauge (r : ℝ) : ℂ := (Real.sqrt (Real.sqrt r⁻¹) : ℂ)

theorem scale_reading (p : Pairs N) (z : E → ℂ) (r : ℝ) (a : 0 < r) :
    (returned N (gauge r • z)).re = r⁻¹ * (returned N z).re := by
  have v : normSq (gauge r) ^ 2 = r⁻¹ := by
    rw [gauge,normSq_ofReal,← pow_two,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (inv_nonneg.mpr a.le)]
  have t : returned N (gauge r • z) =
      ((normSq (gauge r) ^ 2 : ℝ) : ℂ) * returned N z := by
    rw [returned_eq,returned_eq,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [p.signal_perm,Pi.smul_apply,smul_eq_mul,map_mul,ofReal_pow,← mul_conj]
    ring
  rw [t,v,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem gauge_test (p : Pairs N) (z : E → ℂ) (r : ℝ) (a : 0 < r)
    (b : 0 ≤ (returned N z).re) :
    gauge r • z ∈ accepted (returned N) ↔ (returned N z).re ≤ r := by
  have g := (Reality.reality_iff _).mpr p (gauge r • z)
  rw [accepted,Set.mem_setOf_eq,scale_reading p _ _ a,and_iff_right g,
    and_iff_right (mul_nonneg (inv_nonneg.mpr a.le) b),inv_mul_le_one₀ a]

theorem Mixes.responds (h : Mixes (accepted (returned N))) : ∃ m, Binary.Responds N m := by
  have p := h.real.tests.pairs
  by_contra bad
  obtain ⟨z,w,e,f,g⟩ := uphill p bad
  have u {v : E → ℂ} (b : 0 ≤ (returned N v).re) :=
    gauge_test p v 3172041 (by norm_num) b
  have l : gauge 3172041 • (z+w) ∈ accepted (returned N) :=
    (u (by rw [f]; norm_num)).mpr (by rw [f]; norm_num)
  have r : gauge 3172041 • (z-w) ∈ accepted (returned N) :=
    (u (by rw [g]; norm_num)).mpr (by rw [g]; norm_num)
  rw [smul_add] at l
  rw [smul_sub] at r
  have t := (u (v := z) (by rw [e]; norm_num)).mp (h _ _ l r)
  rw [e] at t
  norm_num at t

theorem mixes_iff (N : Set (Set E)) :
    Mixes (accepted (returned N)) ↔ ∃ m, Binary.Responds N m :=
  ⟨Mixes.responds,fun ⟨_,h⟩ => closed h⟩

/-- One yes/no set forces the two equivalences, all combinations of their
classes, the ordered response up to reversal, and both absorption laws. -/
theorem reconstruction (N : Set (Set E)) : Mixes (accepted (returned N)) ↔
    ∃ (m : E → E → E) (h : Binary.Responds N m),
      (∀ n, Binary.Responds N n → n = m ∨ n = Binary.reverse m) ∧
      Function.Bijective (fun x => (h.roles.row x,h.roles.col x)) ∧
      (∀ x y, h.chart (m x y) = (h.roles.row x,h.roles.col y)) ∧
      (∀ x y z, m (m x y) z = m x z ∧ m x (m y z) = m x z) := by
  rw [mixes_iff]
  exact ⟨fun ⟨m,h⟩ => ⟨m,h,fun _ => h.classification,h.chart.bijective,h.chart_mix,h.collapse⟩,
    fun ⟨m,h,_⟩ => ⟨m,h⟩⟩

#print axioms reading_zero
#print axioms midpoint
#print axioms gauge_test
#print axioms mixes_iff
#print axioms reconstruction

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Mixture
