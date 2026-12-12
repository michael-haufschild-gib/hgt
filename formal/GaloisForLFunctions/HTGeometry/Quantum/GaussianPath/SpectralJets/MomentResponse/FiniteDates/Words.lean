import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Digits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.GaussianActions

/-! # Product of short Fourier sums under Gaussian perturbations

A digit vector indexes one choice of harmonic at each label. The
covariance of two words sees the full vector of slope differences. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open Dephasing.PairedFields.SpectralEdge
open private term_integrable character_integral action from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.GaussianActions
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

abbrev noise (J : Type*) [Fintype J] := Measure.pi fun _ : J => gaussianReal 0 1
abbrev Word (I : Type*) := I → Fin 4

def digits (a : Word I) : I → ℕ := fun i => (a i).val

def offset (z : I → ℂ) (a : Word I) := ∏ i, z i ^ (a i).val

def digitPhase (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) (g : J → ℝ) (i : I) :=
  z i * Complex.exp (↑(L * fieldEnergy v g i) * Complex.I)

def signal (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) (g : J → ℝ) :=
  ∏ i, shortSum (digitPhase v z L g i)

theorem offset_norm {z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1) (a : Word I) :
    ‖offset z a‖ = 1 := by
  simp only [offset,norm_prod,norm_pow,hz,one_pow,prod_const_one]

private theorem factor (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) (g : J → ℝ) (a : Word I) :
    offset (digitPhase v z L g) a = offset z a *
      Complex.exp (↑(L*replicaMultiplicityEnergy (fieldEnergy v g) (digits a))*Complex.I) := by
  simp only [offset,digitPhase,mul_pow,prod_mul_distrib,←Complex.exp_nat_mul,←Complex.exp_sum]
  congr 2
  simp only [replicaMultiplicityEnergy,digits,mul_sum,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun i _ => by push_cast; ring

variable [DecidableEq I]

private theorem expansion (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) (g : J → ℝ) :
    signal v z L g = ∑ a : Word I, offset (digitPhase v z L g) a := by
  unfold signal shortSum offset
  rw [prod_univ_sum (κ:=fun _ : I => Fin 4) (fun _ => univ)
    (fun i j => digitPhase v z L g i ^ j.val),Fintype.piFinset_univ]

/-- The frequency vector of a pair, in the independent coefficient coordinates. -/
def frequency (v : J → I → ℝ) (L : ℝ) (a b : Word I) (l : J) :=
  L*slopeDifference v (digits a) (digits b) l

private theorem pair (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) (g : J → ℝ) (a b : Word I) :
    offset (digitPhase v z L g) a * conj (offset (digitPhase v z L g) b) =
    offset z a * conj (offset z b) *
      Complex.exp (↑(∑ l, frequency v L a b l * g l)*Complex.I) := by
  rw [factor,factor,map_mul,←Complex.exp_conj,mul_mul_mul_comm,←Complex.exp_add]
  unfold frequency
  rw [←action, map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  push_cast
  ring

/-- Fourier transform of the full product, for arbitrary fixed phases. -/
theorem signal_mean (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) :
    ((∫ g, ‖signal v z L g‖^2 ∂noise J : ℝ):ℂ) =
      ∑ a : Word I, ∑ b : Word I, offset z a * conj (offset z b) *
        (Real.exp (-(∑ l, (frequency v L a b l)^2)/2):ℂ) := by
  rw [←integral_complex_ofReal]
  simp only [Complex.ofReal_pow,←Complex.mul_conj',expansion,map_sum,sum_mul_sum,pair]
  have hi (a b) := (term_integrable (frequency v L a b)).const_mul (offset z a * conj (offset z b))
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  exact sum_congr rfl fun b _ => by rw [integral_const_mul,character_integral]

theorem signal_integrable (v : J → I → ℝ) (z : I → ℂ) (L : ℝ) :
    Integrable (fun g => ‖signal v z L g‖^2) (noise J) := by
  have h (g : J → ℝ) : ((‖signal v z L g‖^2:ℝ):ℂ) =
      ∑ a : Word I, ∑ b : Word I, offset z a * conj (offset z b) *
        Complex.exp (↑(∑ l, frequency v L a b l * g l)*Complex.I) := by
    simp only [Complex.ofReal_pow,←Complex.mul_conj',expansion,map_sum,sum_mul_sum,pair]
  have hi (a b) := (term_integrable (frequency v L a b)).const_mul (offset z a * conj (offset z b))
  have he : Integrable (fun g => ((‖signal v z L g‖^2:ℝ):ℂ)) (noise J) := by
    simp_rw [h]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b
  exact he.re

#print axioms signal_mean
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
