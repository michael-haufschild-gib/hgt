import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Observation

/-! # Exactly one duration fails to identify a noise-controlled amplitude modulus -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold

open UniversalResponse ReferenceDuration ModeCapacities

private def curve (a x : ℝ) := 1/(1+((1-x)/x)^a)

private theorem measured {A : ℝ → ℂ} {a x : ℝ} (power : hasExponent A a) (hx : x∈interior) :
    population A x=curve a x := by
  have other : 1-x∈Shares := ⟨sub_pos.mpr hx.2,by linarith only [hx.1]⟩
  rw [population,power x ⟨hx.1,hx.2.le⟩,power (1-x) other,curve,Real.div_rpow other.1.le hx.1.le,
    one_add_div (Real.rpow_pos_of_pos hx.1 a).ne',one_div,inv_div]

private theorem identifies_exponent {x : ℝ} (hx : x∈interior) (unbalanced : x≠1/2) :
    Function.Injective (fun a => curve a x) := by
  let b := (1-x)/x
  have positive : 0 < b := div_pos (sub_pos.mpr hx.2) hx.1
  have different : b≠1 := by
    intro eqn
    have h := (div_eq_iff hx.1.ne').mp eqn
    exact unbalanced (by linarith only [h])
  intro a c eqn
  change 1/(1+b^a)=1/(1+b^c) at eqn
  have same : b^a=b^c := add_left_cancel (inv_injective (by simpa only [one_div] using eqn))
  rcases lt_or_gt_of_ne different with small|large
  · exact (Real.strictAnti_rpow_of_base_lt_one positive small).injective same
  · exact (Real.strictMono_rpow_of_base_gt_one large).injective same

private theorem at_one {x : ℝ} (hx : x∈interior) : curve 1 x=x := by
  rw [curve,Real.rpow_one,one_add_div hx.1.ne',add_sub_cancel,one_div,inv_div,div_one]

/-- With the uniform error band, agreement on one unbalanced population forces the Born law. -/
theorem born_of_unbalanced {A : ℝ → ℂ} (seq : sequential A) (half : A (1/2)≠0) (test : uniformError A)
    {x : ℝ} (hx : x∈interior) (unbalanced : x≠1/2) (read : population A x=x) : born A := by
  obtain ⟨a,⟨_,power⟩,_⟩ := (uniform_iff_exponent seq half).mp test
  have one : a=1 := identifies_exponent hx unbalanced ((measured power hx).symm.trans (read.trans (at_one hx).symm))
  exact fun y hy => (power y hy).trans (by rw [one,Real.rpow_one])

/-- Every duration except the fixed half-survival duration identifies the Born law.
At balance, constant unit amplitudes satisfy the measurement and violate the Born law. -/
theorem identifying_time_iff (p : Nat.Primes) (t : Duration) :
    (∀ A : ℝ → ℂ, sequential A → A (1/2)≠0 → timeBand A p →
      observed A p t.val=survive t.val p.val → born A) ↔ t≠reference p := by
  constructor
  · intro identify same
    subst t
    let A : ℝ → ℂ := fun _ => 1
    have seq : sequential A := fun _ _ _ _ => (one_mul _).symm
    have bounded : contractive A := by intro x _; simp [ReferenceDuration.weight,A]
    have band := (timeBand_iff (A:=A) one_ne_zero p).mpr (uniform_of_contractive seq one_ne_zero bounded)
    have read : observed A p (reference p).val=survive (reference p).val p.val := by
      rw [observed,reference_share,balanced_reading seq one_ne_zero]
    have atHalf := identify A seq one_ne_zero band read (1/2) ⟨by norm_num,by norm_num⟩
    norm_num [A] at atHalf
  · intro distinct A seq half band read
    have hx : survive t.val p.val∈interior :=
      ⟨survive_pos t.val p,sub_pos.mp (show 0 < 1-survive t.val p.val from emit_pos t.property p)⟩
    apply born_of_unbalanced seq half ((timeBand_iff half p).mp band) hx _ read
    intro same
    have energy := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt : (1:ℝ) < p.val)
    have h := same.trans (reference_share p).symm
    exact distinct (Subtype.ext (neg_injective (mul_right_cancel₀ energy.ne' (Real.exp_injective h))))

#print axioms born_of_unbalanced
#print axioms identifying_time_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold
