import GaloisForLFunctions.HTGeometry.ArchimedeanCorank
import GaloisForLFunctions.HTGeometry.SmoothNumbers
import GaloisForLFunctions.HTGeometry.RationalBasisIntegerCombination

/-! # The rational span of prime energies and positive roots of rational numbers -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

/-- Some positive integer power of x is rational. -/
def rationalPower (x : ℝ) := ∃ k : ℕ+, ∃ r : ℚ, x^k.val=(r:ℝ)

theorem prime_mem_span (p : Nat.Primes) : Real.log (p.val:ℝ) ∈ primeLogFullSpan :=
  Submodule.subset_span ⟨p,rfl⟩

theorem nat_mem_span (n : ℕ+) : Real.log (n.val:ℝ) ∈ primeLogFullSpan := by
  rw [log_nat_eq_sum_factorization n.ne_zero,Finsupp.sum]
  apply Submodule.sum_mem
  intro p _
  simpa only [Rat.smul_def,Rat.cast_natCast] using
    primeLogFullSpan.smul_mem ((primeExponentVector n.val p:ℕ):ℚ) (prime_mem_span p)

private theorem rat_mem_span {r : ℚ} (hr : 0<r) : Real.log (r:ℝ) ∈ primeLogFullSpan := by
  have hnum := Rat.num_pos.mpr hr
  have cast : (r.num.toNat:ℝ)=(r.num:ℝ) := by
    have h : (r.num.toNat:ℤ)=r.num := Int.toNat_of_nonneg hnum.le
    exact_mod_cast congrArg (fun z : ℤ => (z:ℝ)) h
  let m : ℕ+ := ⟨r.num.toNat,by omega⟩
  let n : ℕ+ := ⟨r.den,r.den_pos⟩
  have eqn : (r:ℝ)=(m.val:ℝ)/n.val := by rw [Rat.cast_def]; exact congrArg (· / (r.den:ℝ)) cast.symm
  rw [eqn,Real.log_div (Nat.cast_pos.mpr m.pos).ne' (Nat.cast_pos.mpr n.pos).ne']
  exact primeLogFullSpan.sub_mem (nat_mem_span m) (nat_mem_span n)

/-- Clearing denominators in a finite rational combination of prime energies
turns its exponential into an integer root of a rational product. -/
theorem log_span_iff {x : ℝ} (hx : 0<x) : Real.log x∈primeLogFullSpan ↔ rationalPower x := by
  constructor
  · intro h
    obtain ⟨n,q,g,hsum⟩ := Submodule.mem_span_set'.mp h
    choose p hp using fun i : Fin n => (g i).property
    let D := ∏ i : Fin n, (q i).den
    have hD : 0<D := Finset.prod_pos fun i _ => (q i).den_pos
    have divides (i : Fin n) : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    choose c hc using fun i : Fin n => exists_int_nat_mul (q i) (divides i)
    have scaled : (D:ℝ)*Real.log x=∑ i : Fin n, (c i:ℝ)*Real.log ((p i).val:ℝ) := by
      rw [←hsum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have cast : (D:ℝ)*(q i:ℝ)=(c i:ℝ) := by exact_mod_cast hc i
      rw [Rat.smul_def,←mul_assoc,cast]
      exact congrArg (fun z : ℝ => (c i:ℝ)*z) (hp i).symm
    refine ⟨⟨D,hD⟩,∏ i : Fin n, ((p i).val:ℚ)^(c i),?_⟩
    change x^D=_
    rw [←Real.exp_log hx,←Real.exp_nat_mul,scaled,Real.exp_sum,Rat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Rat.cast_zpow,Rat.cast_natCast,mul_comm,←Real.rpow_def_of_pos (Nat.cast_pos.mpr (p i).property.pos),
      Real.rpow_intCast]
  · rintro ⟨k,r,eqn⟩
    have pos : 0<(r:ℝ) := eqn ▸ pow_pos hx k.val
    have scaled : (k.val:ℚ) • Real.log x = Real.log (r:ℝ) := by
      simpa only [Rat.smul_def,Rat.cast_natCast,Real.log_pow] using congrArg Real.log eqn
    have mem := rat_mem_span (show 0<r by exact_mod_cast pos)
    rw [←scaled] at mem
    have back := primeLogFullSpan.smul_mem ((k.val:ℚ)⁻¹) mem
    simpa only [smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.ne_zero : (k.val:ℚ)≠0),one_smul] using back

#print axioms nat_mem_span
#print axioms log_span_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
