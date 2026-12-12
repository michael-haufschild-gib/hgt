import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Grid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Detector
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed

/-! # Matrix divided differences for the even traces

Inserting a letter in all positions telescopes a noncommutative
difference of powers. On the diagonal each insertion has the
same trace by cyclicity. -/

open Matrix Finset MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {D d : ℕ}

abbrev Mat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

def embed (x : Inputs d) : Fin d → ℂ := fun i => x i

def affine (H : Mat D) (Z : Fin d → Mat D) (x : Inputs d) :=
  H + ∑ j, (x j:ℂ) • Z j

def observable (d : ℕ) (A : Mat D) : Inputs d :=
  fun i => (trace (A^(2*i.val+1+1))).re

def insertions {R : Type} [CommRing R] (A B Z : Matrix (Fin D) (Fin D) R) (r : ℕ) :=
  ∑ k ∈ range (r+1), trace (A^(r-k) * Z * B^k)

private theorem telescope (A B : Mat D) (r : ℕ) :
    insertions A B (A-B) r = trace (A^(r+1)) - trace (B^(r+1)) := by
  let f (k : ℕ) := trace (A^(r+1-k) * B^k)
  have h (k) (hk : k ∈ range (r+1)) :
      trace (A^(r-k) * (A-B) * B^k) = f k - f (k+1) := by
    have hk' := mem_range.mp hk
    unfold f
    rw [show r+1-k = r-k+1 by omega,Nat.add_sub_add_right,pow_succ A,pow_succ' B,
      Matrix.mul_sub,Matrix.sub_mul,trace_sub,Matrix.mul_assoc _ B]
  unfold insertions
  rw [sum_congr rfl h,sum_range_sub']
  simp only [f,Nat.sub_zero,pow_zero,mul_one,Nat.sub_self,one_mul]

theorem cyclic (A Z : Mat D) (r : ℕ) :
    insertions A A Z r = ((r+1:ℕ):ℂ) * trace (A^r * Z) := by
  have h (k) (hk : k ∈ range (r+1)) :
      trace (A^(r-k)*Z*A^k) = trace (A^r*Z) := by
    rw [trace_mul_cycle,←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [insertions,sum_congr rfl h,sum_const,card_range,nsmul_eq_mul]

private theorem expand (A B : Mat D) (Z : Fin d → Mat D) (r : ℕ) (v : Fin d → ℂ) :
    insertions A B (∑ j, v j • Z j) r = ∑ j, insertions A B (Z j) r * v j := by
  simp only [insertions,Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm _ _

def secant (A B : Mat D) (Z : Fin d → Mat D) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => insertions A B (Z j) (2*i.val+1)

theorem secant_apply (H : Mat D) (Z : Fin d → Mat D) (x y : Inputs d) (i : Fin d) :
    (secant (affine H Z x) (affine H Z y) Z *ᵥ (embed x - embed y)) i =
    trace (affine H Z x ^ (2*i.val+1+1)) - trace (affine H Z y ^ (2*i.val+1+1)) := by
  have h : affine H Z x - affine H Z y = ∑ j, (embed x - embed y) j • Z j := by
    simp only [affine,add_sub_add_left_eq_sub,←sum_sub_distrib,←sub_smul,embed,Pi.sub_apply]
  rw [←telescope,h,expand]
  rfl

theorem secant_self (A : Mat D) (Z : Fin d → Mat D) :
    secant A A Z = diagonal (fun i : Fin d => ((2*i.val+1+1:ℕ):ℂ)) * block A Z := by
  ext i j
  rw [secant,Matrix.of_apply,cyclic,diagonal_mul]
  rfl

/-- Taking real parts preserves the full determinant at the diagonal. -/
theorem secant_real {A : Mat D} (ha : A.IsHermitian) {Z : Fin d → Mat D}
    (hz : ∀ i, (Z i).IsHermitian) :
    Complex.ofRealHom.mapMatrix ((secant A A Z).map Complex.re) = secant A A Z := by
  ext i j
  change (((secant A A Z i j).re:ℝ):ℂ) = secant A A Z i j
  apply Complex.conj_eq_iff_re.mp
  rw [secant,Matrix.of_apply,cyclic,map_mul,map_natCast]
  congr 1
  rw [←Complex.star_def,←trace_conjTranspose,conjTranspose_mul,(hz j).eq,
    conjTranspose_pow,ha.eq,trace_mul_comm]

theorem real_trace {A : Mat D} (ha : A.IsHermitian) (r : ℕ) :
    ((trace (A^r)).re:ℂ) = trace (A^r) := by
  apply Complex.conj_eq_iff_re.mp
  rw [←Complex.star_def,←trace_conjTranspose,conjTranspose_pow,ha.eq]

#print axioms secant_apply
#print axioms secant_self
#print axioms secant_real

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
