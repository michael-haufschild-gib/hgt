import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Instrument
import GaloisForLFunctions.HTGeometry.HilbertSchmidtRankOne

/-! # A single surviving particle tests the reduced time law on the entire trace class -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime

open ModeCapacities CoassociativeSplitting LossChannel

/-- No larger multiple of this occupation is populated. -/
private def isolated (R : MatrixData) (n : ℕ+) :=
  ∀ a : ℕ+, a≠1 → R (a*n) (a*n)=0

private theorem stays_isolated (s : ℂ) (t : Duration) {R : MatrixData} {n : ℕ+} (h : isolated R n) :
    isolated (reduced s t R) n := by
  intro q hq
  have outside (a : ℕ+) : R (a*(q*n)) (a*(q*n))=0 := by
    rw [←mul_assoc]
    apply h
    intro eqn
    apply hq
    apply PNat.coe_injective
    apply Nat.dvd_one.mp
    exact ⟨a.val,(congrArg PNat.val eqn).symm.trans (Nat.mul_comm a.val q.val)⟩
  simp only [reduced,outside,mul_zero,tsum_zero]

private theorem population (s : ℂ) (t : Duration) {R : MatrixData} {n : ℕ+} (h : isolated R n) :
    reduced s t R n n = ((‖calibrated s t 1 n‖^2:ℝ):ℂ)*R n n := by
  rw [reduced,tsum_eq_single 1 (fun a ha => by rw [h a ha,mul_zero])]
  simp only [coefficient,Complex.mul_conj,Complex.normSq_eq_norm_sq,one_mul]

/-- Pure state with one occupied integer label. -/
def occupationProjection (n : ℕ+) : Gas →L[ℂ] Gas :=
  InnerProductSpace.rankOne ℂ (HilbertSchmidt.lpBasis ℕ+ n) (HilbertSchmidt.lpBasis ℕ+ n)

private theorem basis_pair (n m : ℕ+) :
    inner ℂ (HilbertSchmidt.lpBasis ℕ+ n) (HilbertSchmidt.lpBasis ℕ+ m) =
      if n=m then 1 else 0 :=
  orthonormal_iff_ite.mp (HilbertSchmidt.lpBasis ℕ+).orthonormal n m

private theorem particle_traceClass (n : ℕ+) : (occupationProjection n).IsTraceClass := by
  have hs := HTGeometry.isHilbertSchmidt_rankOne (HilbertSchmidt.lpBasis ℕ+ n) (HilbertSchmidt.lpBasis ℕ+ n)
  refine ⟨occupationProjection n,occupationProjection n,hs,hs,?_⟩
  rw [occupationProjection,InnerProductSpace.rankOne_comp_rankOne,basis_pair,if_pos rfl,one_smul]

private theorem particle_diagonal (n i : ℕ+) :
    operatorEntries (occupationProjection n) i i = if i=n then 1 else 0 := by
  simp only [operatorEntries,occupationProjection,InnerProductSpace.rankOne_apply,inner_smul_right,basis_pair]
  by_cases h : i=n
  · subst i
    simp
  · simp [h,Ne.symm h]

private theorem isolated_particle (n : ℕ+) : isolated (operatorEntries (occupationProjection n)) n := by
  intro a ha
  have ne : a*n≠n := fun eqn => ha (mul_right_cancel (eqn.trans (one_mul n).symm))
  rw [particle_diagonal,if_neg ne]

/-- Measuring only whether the original prime remains detects the critical line.
The emitted particles need never be observed. -/
theorem remaining_particle_iff (s : ℂ) (p : Nat.Primes) (t r : Duration) :
    let n := singlePrime p
    let R := operatorEntries (occupationProjection n)
    reduced s r (reduced s t R) n n = reduced s (joined t r) R n n ↔ s.re=1/2 := by
  let n := singlePrime p
  let R := operatorEntries (occupationProjection n)
  have h := isolated_particle n
  have unit : operatorEntries (occupationProjection n) n n=1 := (particle_diagonal n n).trans (if_pos rfl)
  change reduced s r (reduced s t R) n n = reduced s (joined t r) R n n ↔ _
  rw [population s r (stays_isolated s t h),population s t h,population s (joined t r) h]
  simp only [unit,mul_one,←Complex.ofReal_mul,Complex.ofReal_inj]
  rw [mul_comm (‖calibrated s r 1 n‖^2)]
  exact (calibrated_time s p t r (calibrated_isometric s t) (calibrated_isometric s r)
    (calibrated_isometric s (joined t r))).2.1

theorem traceClass_time_iff (s : ℂ) (t r : Duration) :
    (∀ T : {V : Gas →L[ℂ] Gas // V.IsTraceClass},
      reduced s r (reduced s t (operatorEntries T.val)) = reduced s (joined t r) (operatorEntries T.val)) ↔
      s.re=1/2 := by
  constructor
  · intro law
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    let n := singlePrime p
    exact (remaining_particle_iff s p t r).mp (congrArg (fun M : MatrixData => M n n)
      (law ⟨occupationProjection n,particle_traceClass n⟩))
  · intro line
    exact (reduced_on_critical_line ⟨s,line⟩ t r).1

#print axioms remaining_particle_iff
#print axioms traceClass_time_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime
