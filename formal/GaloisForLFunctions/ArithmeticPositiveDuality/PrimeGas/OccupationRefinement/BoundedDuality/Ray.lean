import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Mass
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CoherentRay.Readings
import GaloisForLFunctions.HTGeometry.PrimeRadialFusionNaturality
import GaloisForLFunctions.RHTower.RouteEIntegerWindowMass

/-! # Every branch on one prime-power shell lies under the same binomial envelope -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality

open Finset ModeCapacities CoherentRay SquareTest LossChannel

def atom (u v : ℕ → ℝ) (n : ℕ+) (i : n.val.divisorsAntidiagonal) := branch u v i.val.1 i.val.2

theorem atom_pos {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) (i : n.val.divisorsAntidiagonal) :
    0 < atom u v n i :=
  branch_pos hu hv (divisorsAntidiagonalFactors n i).1 (divisorsAntidiagonalFactors n i).2

theorem atom_sum {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    ∑ i, atom u v n i=1 := by
  change (∑ i : n.val.divisorsAntidiagonal, branch u v i.val.1 i.val.2)=1
  rw [univ_eq_attach,sum_attach _ (fun d : ℕ × ℕ => branch u v d.1 d.2),branch_sum hu hv]

theorem column_moment (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    mass (kernel s u v) n=∑ i, (atom u v n i)^(2*s.re) := by
  unfold mass
  exact sum_congr rfl fun i _ => kernel_norm s hu hv _ _

def envelope (x : ℝ) (n : ℕ) := Real.sqrt (HTGeometry.bernsteinRowSquare x (1-x) n)

/-- The divisors of a prime power enumerate every branch of its binomial law. -/
theorem atom_le_envelope {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) (n : ℕ)
    (i : (rayState p n).val.divisorsAntidiagonal) :
    atom u v (rayState p n) i ≤ envelope (share u v p) n := by
  have member := i.property
  change i.val ∈ (p.val^n).divisorsAntidiagonal at member
  rw [HTGeometry.divisorsAntidiagonal_prime_pow] at member
  obtain ⟨⟨j,k⟩,mem,eqn⟩ := mem_map.mp member
  have sum : j+k=n := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
  have left : p.val^j=i.val.1 := congrArg Prod.fst eqn
  have right : p.val^k=i.val.2 := congrArg Prod.snd eqn
  have other : v p.val/(u p.val+v p.val)=1-share u v p := by
    have swapped : v p.val/(u p.val+v p.val)=share v u p := by rw [share,add_comm]
    rw [swapped]
    linarith only [share_sum hu hv p]
  have bin := _root_.RHTower.IntegerCubeAperture.binomial_atom_le_sqrt_row n j (share u v p) (by omega)
  change branch u v i.val.1 i.val.2 ≤ _
  rw [←left,←right,branch_on_ray,prime_ray (hu p) (hv p),binomial,sum,other,←mul_assoc]
  change (n.choose j:ℝ)*(share u v p)^j*(1-share u v p)^k ≤ Real.sqrt _
  rw [show n-j=k by omega] at bin
  exact bin

#print axioms column_moment
#print axioms atom_le_envelope

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality
