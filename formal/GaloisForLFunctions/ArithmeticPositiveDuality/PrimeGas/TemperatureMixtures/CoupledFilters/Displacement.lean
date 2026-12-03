import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Joint

/-! # Displacement of the composition line under correlated attenuation -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
open MeasureTheory Set SpectralEdge TransmissionTails

/-- Equality of the squared norm after the joint filter and the product from two separate splits. -/
def factorizes (J : Joint) (s : ℂ) := ∀ n : ℕ+, outputMass (combined J) s n =
  outputMass (first J) s n * outputMass (second J) s n

def dilation (s : ℂ) := scale (1/2-s.re)

theorem dilation_pos (s : ℂ) : 0<dilation s := scale_pos _

theorem dilation_le_one (s : ℂ) : dilation s ≤ 1 ↔ 1/2 ≤ s.re := by
  rw [dilation,scale,Real.exp_le_one_iff,← sub_nonpos (a:=1/2) (b:=s.re)]
  simpa only [zero_mul] using (mul_le_mul_iff_of_pos_right (b:=1/2-s.re) (c:=0) log_two_pos)

private theorem shell_iff (J : Joint) (s : ℂ) (n : ℕ+) :
    outputMass (combined J) s n = outputMass (first J) s n * outputMass (second J) s n ↔
      weight (combined J) n = (dilation s)^exponent n * weight (combined (separate J)) n := by
  rw [outputMass_eq,outputMass_eq,outputMass_eq,← mul_pow,
    pow_left_inj₀ (gain_nonnegative _ _ _) (mul_nonneg (gain_nonnegative _ _ _) (gain_nonnegative _ _ _))
    (by decide : 2≠0)]
  let x := (dilation s)^exponent n
  have nz : x≠0 := (Real.rpow_pos_of_pos (dilation_pos s) _).ne'
  simp only [gain_eq]
  change weight (combined J) n*x = (weight (first J) n*x)*(weight (second J) n*x) ↔ _
  have product : weight (combined (separate J)) n = weight (first J) n * weight (second J) n :=
    compose_moment _ _ (exponent_nonneg n)
  rw [product]
  change _ ↔ weight (combined J) n=x*(weight (first J) n*weight (second J) n)
  rw [show (weight (first J) n*x)*(weight (second J) n*x) =
      (x*(weight (first J) n*weight (second J) n))*x by ring,mul_left_inj' nz]

theorem factorizes_iff_weights (J : Joint) (s : ℂ) :
    factorizes J s ↔ ∀ n, weight (combined J) n =
      (dilation s)^exponent n * weight (combined (separate J)) n :=
  forall_congr' (shell_iff J s)

/-- Shrink both transmissions into the unit interval even when the inferred dilation exceeds one. -/
def leftScale (s : ℂ) : Level :=
  ⟨(1+dilation s)⁻¹,(inv_pos.mpr (by linarith only [dilation_pos s])).le,
    inv_le_one_of_one_le₀ (by linarith only [dilation_pos s])⟩

def rightScale (s : ℂ) : Level :=
  ⟨dilation s/(1+dilation s),div_nonneg (dilation_pos s).le (by linarith only [dilation_pos s]),
    (div_le_one (by linarith only [dilation_pos s])).mpr (by linarith)⟩

theorem scales (s : ℂ) : (rightScale s).val = (leftScale s).val*dilation s := by
  change dilation s/(1+dilation s) = (1+dilation s)⁻¹*dilation s
  ring

def scaled (r : Level) (L : Law) := compose (single r) L

private theorem scaled_weight (r : Level) (L : Law) (n : ℕ+) :
    weight (scaled r L) n = r.val^exponent n * weight L n := by
  rw [scaled,weight,compose_moment _ _ (exponent_nonneg n),single_moment]
  rfl

private theorem scaled_shell (J : Joint) (s : ℂ) (n : ℕ+) :
    weight (scaled (leftScale s) (combined J)) n =
      weight (scaled (rightScale s) (combined (separate J))) n ↔
    weight (combined J) n = (dilation s)^exponent n * weight (combined (separate J)) n := by
  have pos : 0 < (leftScale s).val := inv_pos.mpr (by linarith only [dilation_pos s])
  rw [scaled_weight,scaled_weight,scales,Real.mul_rpow pos.le (dilation_pos s).le,mul_assoc,
    mul_right_inj' (Real.rpow_pos_of_pos pos _).ne']

/-- Complete law classification. Only the relative scale is observable. -/
theorem factorizes_iff_scaled (J : Joint) (s : ℂ) : factorizes J s ↔
    scaled (leftScale s) (combined J) = scaled (rightScale s) (combined (separate J)) := by
  rw [factorizes_iff_weights]
  constructor
  · intro h
    exact (law_eq_iff_dyadic _ _ s).mpr fun k => (mass_eq_iff_weight _ _ _ _).mpr
      ((scaled_shell J s _).mpr (h _))
  · intro laws n
    exact (scaled_shell J s n).mp (congrArg (fun L => weight L n) laws)

/-- Powers of two certify factorization on every input, even when the filters are correlated. -/
theorem factorizes_iff_dyadic (J : Joint) (s : ℂ) : factorizes J s ↔
    ∀ k : ℕ, outputMass (combined J) s (2^k) =
      outputMass (first J) s (2^k)*outputMass (second J) s (2^k) := by
  constructor
  · exact fun h k => h _
  · intro h
    apply (factorizes_iff_scaled J s).mpr
    exact (law_eq_iff_dyadic _ _ s).mpr fun k => (mass_eq_iff_weight _ _ _ _).mpr
      ((scaled_shell J s _).mpr ((shell_iff J s _).mp (h k)))

/-- Integer moments expose the factor required on each repeated prime-two input. -/
theorem factorizes_iff_nat (J : Joint) (s : ℂ) : factorizes J s ↔
    ∀ k : ℕ, moment (combined J) (k:ℝ) =
      (dilation s)^k * moment (combined (separate J)) (k:ℝ) := by
  rw [factorizes_iff_dyadic]
  apply forall_congr'
  intro k
  simpa only [weight,SpectralEdge.BoundarySeries.exponent_dyadic,Real.rpow_natCast] using shell_iff J s (2^k)

private theorem edge_single (r : Level) : edge (single r)=r.val := by
  apply le_antisymm
  · apply essSup_le_of_ae_le _ _ (GaloisForLFunctions.HTGeometry.isCoboundedUnder_of_nonneg
        (single r : Measure Level) (fun u : Level => u.property.1))
    change ∀ᵐ u : Level ∂Measure.dirac r, u.val ≤ r.val
    simp
  · have bound := ae_le_edge (single r)
    change ∀ᵐ u : Level ∂Measure.dirac r, u.val ≤ edge (single r) at bound
    simpa using bound

theorem combined_edge_le (J : Joint) : edge (combined J) ≤ edge (first J)*edge (second J) := by
  apply essSup_le_of_ae_le _ _ (GaloisForLFunctions.HTGeometry.isCoboundedUnder_of_nonneg
    (combined J : Measure Level) (fun r : Level => r.property.1))
  apply (ae_map_iff continuous_multiply.aemeasurable
    (measurableSet_le measurable_subtype_coe measurable_const)).mpr
  have l := (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_le measurable_subtype_coe measurable_const)).mp (ae_le_edge (first J))
  have r := (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_le measurable_subtype_coe measurable_const)).mp (ae_le_edge (second J))
  filter_upwards [l,r] with w hl hr
  exact mul_le_mul hl hr w.2.property.1 (edge_mem _).1

/-- The essential upper transmission measures the displacement exactly. -/
theorem edge_displacement {J : Joint} {s : ℂ} (h : factorizes J s) :
    edge (combined J) = dilation s * (edge (first J)*edge (second J)) := by
  have bound := congrArg edge ((factorizes_iff_scaled J s).mp h)
  simp only [scaled,compose_edge,edge_single,separate_combined,scales,mul_assoc] at bound
  apply mul_left_cancel₀ (a:=(leftScale s).val) _ bound
  exact (inv_pos.mpr (by linarith only [dilation_pos s] : 0<1+dilation s)).ne'

/-- With a nonzero signal, correlated composition can imitate conservation only on or to the
right of the isometry line. -/
theorem right_of_isometry {J : Joint} {s : ℂ} (pass : 0<weight (combined J) 2)
    (h : factorizes J s) : 1/2 ≤ s.re := by
  have upper := upper_moment (combined J) (a:=exponent 2) (exponent_nonneg 2)
  change weight (combined J) 2 ≤ edge (combined J)^exponent 2 at upper
  rw [exponent_two,Real.rpow_one] at upper
  have pos := pass.trans_le upper
  have le := combined_edge_le J
  have edges := pos.trans_le le
  rw [edge_displacement h] at le
  apply (dilation_le_one s).mp
  exact (mul_le_mul_iff_of_pos_right edges).mp (by simpa only [one_mul] using le)

#print axioms factorizes_iff_scaled
#print axioms edge_displacement
#print axioms right_of_isometry
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
