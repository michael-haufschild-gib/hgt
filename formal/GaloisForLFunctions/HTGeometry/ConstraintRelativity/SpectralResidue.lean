import GaloisForLFunctions.HTGeometry.GeometricKallenLehmannResponse

/-!
# The coefficient measured by a scale change

Apply b-dilation, followed on two increments by a lower triangular
matrix with diagonal 1−X, a(1−X) and off-diagonal 1−a.
The congruence that preserves a graph reads exactly the first
moments of the geometric mass distribution.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

def scale (b : ℝ) : ℝ[X] →+* ℝ[X] := compRingHom (C b * X)

theorem scale_C (b c : ℝ) : scale b (C c) = C c := C_comp

theorem scale_X (b : ℝ) : scale b X = C b * X := X_comp

theorem scale_coeff (b : ℝ) (s : ℝ[X]) (j : ℕ) :
    (scale b s).coeff j = s.coeff j * b^j := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,scale_C,scale_X,mul_pow,← map_pow,
      ← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    split
    · subst k
      rfl
    rw [zero_mul]

def jet (N : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range N, monomial j (f j)

theorem jet_coeff (f : ℕ → ℝ) (hj : j < N) : (jet N f).coeff j = f j := by
  simp [jet,coeff_monomial,hj]

theorem agrees_iff (f : ℕ → ℝ) (s : ℝ[X]) (hh : h ≤ N) :
    X^h ∣ s - jet N f ↔ ∀ j < h, s.coeff j = f j := by
  rw [X_pow_dvd_iff]
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [coeff_sub,jet_coeff f (lt_of_lt_of_le hj hh),sub_eq_zero]

theorem geometric_prefix (p : ℝ[X]) (c : ℝ) (h : ℕ) :
    X^h ∣ (1-X)*p - C c ↔ ∀ j < h, p.coeff j = c := by
  rw [X_pow_dvd_iff,sub_mul,one_mul]
  have first : (p-X*p-C c).coeff 0 = p.coeff 0 - c := by simp
  have step (i : ℕ) : (p-X*p-C c).coeff (i+1) = p.coeff (i+1) - p.coeff i := by
    simp only [coeff_sub,coeff_X_mul,coeff_C_succ,sub_zero]
  constructor
  · intro f j hj
    induction j with
    | zero => exact sub_eq_zero.mp (first.symm.trans (f _ hj))
    | succ i ih => exact (sub_eq_zero.mp ((step i).symm.trans (f _ hj))).trans (ih (by omega))
  intro f j hj
  cases j with
  | zero => rw [first,f 0 hj,sub_self]
  | succ i => rw [step,f (i+1) hj,f i (by omega),sub_self]

def residual (a b : ℝ) (s : ℝ[X]) :=
  (1-X) * (s - C a * scale b s) - C (1-a)

theorem read_moments (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)
    (h : ℕ) (s : ℝ[X]) :
    X^h ∣ residual a b s ↔ ∀ j < h, s.coeff j = geometricKallenLehmannMoment a b j := by
  rw [residual,geometric_prefix]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  have hp := geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le j
  rw [coeff_sub,coeff_C_mul,scale_coeff,
    show s.coeff j - a * (s.coeff j * b^j) = (1-a*b^j)*s.coeff j by ring,
    ← geometricKallenLehmannMoment_constraint ha.le hu hb.le hv.le j]
  exact mul_right_inj' hp.ne'

theorem residual_iff (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)
    (s : ℝ[X]) (hh : h ≤ N) :
    X^h ∣ residual a b s ↔ X^h ∣ s - jet N (geometricKallenLehmannMoment a b) :=
  (read_moments ha hu hb hv _ _).trans (agrees_iff _ _ hh).symm

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
