import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Identification
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ParticleAssembly.Products

/-! # Rational calibration determines every branch probability after particle assembly -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open Finset ModeCapacities UniversalResponse SquareTest

/-- Apparatus capacity expressed in the units of the measured odds. -/
def capacity (A : Response) (u : ℕ → ℝ) (p : ℕ) := W A (u p)

private theorem capacity_pos (A : Response) {u : ℕ → ℝ} (hu : positive u) : positive (capacity A u) :=
  fun p => W_pos A (hu p)

private theorem profile_map (A : Response) (law : rationalLaw A) {u : ℕ → ℝ} (hu : positive u) (n : ℕ+) :
    W A (profile u n.val) = profile (capacity A u) n.val := by
  have integer := (integer_iff_rational A).mpr law
  unfold profile _root_.RHTower.Sieve.localEuler
  change W A (if n.val=0 then 0 else _) = (if n.val=0 then 0 else _)
  simp only [if_neg n.ne_zero]
  have pos (p) (hp : p∈n.val.primeFactors) : 0<divided (u p) (n.val.factorization p) :=
    div_pos (pow_pos (hu ⟨p,Nat.prime_of_mem_primeFactors hp⟩) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [W_prod A _ _ pos]
  apply prod_congr rfl
  intro p hp
  let k := n.val.factorization p
  have up := hu ⟨p,Nat.prime_of_mem_primeFactors hp⟩
  change W A ((u p)^k/(k.factorial:ℝ))=(W A (u p))^k/(k.factorial:ℝ)
  rw [W_div A (pow_pos up k) (Nat.cast_pos.mpr (Nat.factorial_pos k)),W_pow A up,integer _ (Nat.factorial_pos k)]

private def scale (A : Response) (u v : ℕ → ℝ) (n : ℕ+) :=
  profile (capacity A u+capacity A v) n.val / W A (profile (u+v) n.val)

private theorem raw_factor (A : Response) (law : rationalLaw A) {u v : ℕ → ℝ}
    (hu : positive u) (hv : positive v) (a b : ℕ+) :
    W A (branch u v a.val b.val)=scale A u v (a*b)*branch (capacity A u) (capacity A v) a.val b.val := by
  have p := profile_pos (positive_add hu hv) (a*b)
  have q := profile_pos (positive_add (capacity_pos A hu) (capacity_pos A hv)) (a*b)
  unfold branch
  rw [←PNat.mul_coe,W_div A (mul_pos (profile_pos hu a) (profile_pos hv b)) p,W_mul A (profile_pos hu a) (profile_pos hv b),
    profile_map A law hu,profile_map A law hv]
  let D := W A (profile (u+v) (a*b).val)
  let C := profile (capacity A u+capacity A v) (a*b).val
  let V := profile (capacity A u) a.val * profile (capacity A v) b.val
  change V/D=C/D*(V/C)
  have nz : C≠0 := q.ne'
  rw [show C/D*(V/C)=(C/C)*(V/D) by ring,div_self nz,one_mul]

/-- The rational-share law transforms every normalized branch into an ordinary binomial
branch with remeasured prime capacities. The unknown phases need no regularity. -/
theorem all_branches (A : Response) (law : rationalLaw A) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (a b : ℕ+) :
    ‖device A u v a b‖^2 = branch (capacity A u) (capacity A v) a.val b.val := by
  let n := a*b
  have sum : LossChannel.mass (routing A.val u v) n=scale A u v n := by
    rw [mass_sum A hu hv]
    calc
      _ = ∑ d∈n.val.divisorsAntidiagonal, scale A u v n*branch (capacity A u) (capacity A v) d.1 d.2 := by
        apply sum_congr rfl
        intro d hd
        let z := divisorsAntidiagonalFactors n ⟨d,hd⟩
        have prod : z.1*z.2=n := PNat.coe_injective (divisorsAntidiagonalFactors_eq ⟨d,hd⟩)
        have h := raw_factor A law hu hv z.1 z.2
        rwa [prod,show z.1.val=d.1 from rfl,show z.2.val=d.2 from rfl] at h
      _ = _ := by rw [←mul_sum,branch_sum (capacity_pos A hu) (capacity_pos A hv),mul_one]
  have pos : 0<scale A u v n := sum ▸ positive_mass A hu hv n
  rw [device_probability A hu hv,raw_factor A law hu hv,sum]
  exact mul_div_cancel_left₀ _ pos.ne'

def composes (A : Response) (u v : ℕ → ℝ) :=
  ∀ m n : ℕ+, stay A u v (m*n) = stay A u v m*stay A u v n

private theorem standard_stay {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    ParticleAssembly.stay (1/2:ℂ) u v n=branch u v 1 n.val := by
  have line : (1/2:ℂ).re=1/2 := by norm_num
  rw [ParticleAssembly.stay,NormalizedTime.gain_on_line _ hu hv line,kernel_norm _ hu hv]
  change (branch u v 1 n.val)^(2*(1/2:ℂ).re)=_
  rw [line,show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one]

/-- Independent grouping at any one positive apparatus is equivalent to the rational Born law. -/
theorem composition_iff (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    composes A u v ↔ rationalLaw A := by
  constructor
  · intro allPairs
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    apply (packets_iff_rational A hu hv p).mp
    intro k
    induction k with
    | zero =>
      rw [passes,packet_reading A hu hv p 0,row_zero,pow_zero,div_one]
    | succ k ih =>
      have labels : rayState p (k+1)=rayState p k*rayState p 1 :=
        PNat.coe_injective (by change p.val^(k+1)=p.val^k*p.val^1; rw [pow_succ,pow_one])
      change stay A u v (rayState p (k+1))=(stay A u v (rayState p 1))^(k+1)
      rw [labels,allPairs,show stay A u v (rayState p k)=_ from ih,pow_succ]
  · intro law m n
    let U := capacity A u
    let V := capacity A v
    have hU : positive U := capacity_pos A hu
    have hV : positive V := capacity_pos A hv
    have read (j : ℕ+) : stay A u v j=ParticleAssembly.stay (1/2:ℂ) U V j :=
      (all_branches A law hu hv 1 j).trans (standard_stay hU hV j).symm
    simp only [read]
    exact (ParticleAssembly.assembly (1/2:ℂ) hU hV m n).1.mpr (Or.inl (by norm_num))

/-- Tests on packets of one specified species certify grouping on every apparatus. -/
theorem single_species_iff_all (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    (∀ k, passes A u v p k) ↔ ∀ U V, positive U → positive V → composes A U V := by
  rw [packets_iff_rational A hu hv p]
  exact ⟨fun law _ _ hU hV => (composition_iff A hU hV).mpr law, fun h => (composition_iff A hu hv).mp (h u v hu hv)⟩

#print axioms all_branches
#print axioms composition_iff
#print axioms single_species_iff_all

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
