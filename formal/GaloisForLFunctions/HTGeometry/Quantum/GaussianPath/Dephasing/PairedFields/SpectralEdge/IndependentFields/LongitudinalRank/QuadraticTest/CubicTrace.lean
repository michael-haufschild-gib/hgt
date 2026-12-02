import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.ClockAdjustment.SitePair

/-! # Cubic dependence of a single retimed onsite response -/

open Matrix Finset Function
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
open ClockAdjustment
open private generator_at trace_generator_zero update_squareTrace from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.ClockAdjustment.SitePair
open private trace_local from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.ResponseWeights.PauliTrace
noncomputable section

private abbrev pauli {n : ℕ} (p : PathLabel n) := finitePauliMatrix (pathWord p)

def cubicTrace {n : ℕ} (h : Coeff n) : ℝ := (((generator h).val^3).trace).re

/-- Unnormalized second-moment response with its energy component removed. -/
def fieldTest {n : ℕ} (h : Coeff n) (q : PathLabel n) :=
  (∑ l, h l^2)*squareTrace h q-h q*cubicTrace h

private theorem cube_add {I : Type*} [DecidableEq I] [Fintype I] (A P : Matrix I I ℂ) (x : ℂ)
    (hP : P*P=1) (hA : A.trace=0) (htr : P.trace=0) :
    ((A+x • P)^3).trace=(A^3).trace+3*x*(A^2*P).trace := by
  have h₁ : (P*A*A).trace=(A*A*P).trace := by rw [mul_assoc,Matrix.trace_mul_comm P (A*A)]
  have h₂ : (A*P*A).trace=(A*A*P).trace := by rw [Matrix.trace_mul_comm (A*P) A,←mul_assoc]
  have h₃ : (A*P*P).trace=0 := by rw [mul_assoc,hP,mul_one,hA]
  have h₄ : (P*A*P).trace=0 := by rw [Matrix.trace_mul_comm (P*A) P,←mul_assoc,hP,one_mul,hA]
  simp only [pow_succ,pow_zero,one_mul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,h₁,h₂,h₃,h₄,hP,one_mul,hA,htr]
  ring

/-- Shifting a single Pauli coefficient changes the cubic trace affinely.
The quadratic and cubic powers of the shift vanish by tracelessness. -/
theorem update_cube {n : ℕ} (h : Coeff n) (p : PathLabel n) (x : ℝ) :
    cubicTrace (update h p x)=cubicTrace (update h p 0)+3*x*squareTrace (update h p 0) p := by
  let y := update h p 0
  let P := pauli p
  have hl := cube_add (generator y).val P (x:ℂ) (finitePauliMatrix_mul_self _)
    (trace_generator_zero y) (finitePauliMatrix_trace_eq_zero_of_ne_identity _ (pathWord_ne_identity p))
  change (((generator (update h p x)).val^3).trace).re=_
  rw [generator_at]
  change (((generator y).val+(x:ℂ) • P)^3).trace.re=_
  rw [hl]
  rw [show (3:ℂ)*(x:ℂ)=((3*x:ℝ):ℂ) by norm_cast]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

private theorem update_energy {n : ℕ} (h : Coeff n) (p : PathLabel n) (x : ℝ) :
    (∑ l, update h p x l^2)=(∑ l, update h p 0 l^2)+x^2 := by
  rw [←add_sum_erase univ _ (mem_univ p),←add_sum_erase univ _ (mem_univ p)]
  simp only [update_self,zero_pow (by decide : 2≠0),zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi),update_of_ne (ne_of_mem_erase hi)]

/-- With q the observed site, p its neighbour and l their joint Pauli,
resampling p gives a cubic whose leading coefficient is 2D times the
bond coordinate, independently of all remaining couplings. -/
theorem cubic_slice_data {n : ℕ} (h : Coeff n) (p q l : PathLabel n)
    (hqp : q≠p) (hlp : l≠p) (hpq : pauli p*pauli q=pauli l)
    (hcomm : pauli q*pauli p=pauli p*pauli q) :
    ∃ a b c : ℝ, ∀ x : ℝ, fieldTest (update h p x) q=
      (2*(2:ℝ)^(n+2)*h l)*x^3+a*x^2+b*x+c := by
  let y := update h p 0
  let D := (2:ℝ)^(n+2)
  let V := ∑ i, y i^2
  let w := squareTrace y q
  let u := 2*D*h l
  have tr : ((generator y).val*pauli l).trace.re=D*h l := by
    change (pathHamiltonian (WithLp.toLp 2 y)*finitePauliMatrix (pathWord l)).trace.re=_
    rw [trace_local]
    change D*update h p 0 l=D*h l
    rw [update_of_ne hlp]
  refine ⟨w,V*u-3*h q*squareTrace y p,V*w-h q*cubicTrace y,fun x => ?_⟩
  rw [fieldTest,update_energy,update_cube,update_of_ne hqp,update_squareTrace h p q x hcomm,hpq]
  change (V+x^2)*(w+2*x*((generator y).val*pauli l).trace.re)-
    h q*(cubicTrace y+3*x*squareTrace y p)=_
  rw [tr]
  dsimp only [u,D]
  ring

#print axioms cubic_slice_data
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
