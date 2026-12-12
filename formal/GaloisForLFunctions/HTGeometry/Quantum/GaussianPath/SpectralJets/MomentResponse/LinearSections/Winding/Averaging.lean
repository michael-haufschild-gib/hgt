import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.GaussianFields

/-! # Transferring a short angular fraction to one frozen field

Only the event being tested must be measurable. A bound on sections
of the exceptional pairs suffices for the final probability estimate. -/

open MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section
open Dephasing.PairedFields
variable {n : ℕ}

def normalize (ρ : ℝ) := (Real.sqrt (1+ρ^2))⁻¹
def move (ρ : ℝ) (z : FieldPair n) :=
  rotated (normalize ρ) (normalize ρ * ρ) z

theorem normalize_pos (ρ : ℝ) : 0 < normalize ρ := by
  unfold normalize
  positivity

theorem normalize_le (ρ : ℝ) : normalize ρ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg ρ])

theorem moved (ρ : ℝ) (x y : Coeff n) :
    move ρ (fun i => (x i,y i)) = normalize ρ • (x + ρ • y) := by
  funext i
  simp only [move,rotated,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,mul_assoc]

theorem move_law (n : ℕ) (ρ : ℝ) :
    MeasurePreserving (move (n:=n) ρ) (pairLaw n) (fieldLaw n) := by
  apply rotated_law
  rw [show normalize ρ^2+(normalize ρ*ρ)^2=normalize ρ^2*(1+ρ^2) by ring,normalize,inv_pow,
    Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

private theorem continuous_move (n : ℕ) :
    Continuous (fun z : FieldPair n × ℝ => move z.2 z.1) := by
  have h : Continuous normalize :=
    Continuous.inv₀ (by fun_prop) (fun t => ne_of_gt (by positivity))
  exact continuous_pi fun i => by
    unfold move rotated
    have h' := h.comp (continuous_snd : Continuous (Prod.snd : FieldPair n × ℝ → ℝ))
    change Continuous (fun z : FieldPair n × ℝ =>
      (normalize ∘ Prod.snd) z * (z.1 i).1 + (normalize ∘ Prod.snd) z*z.2*(z.1 i).2)
    exact (h'.mul (by fun_prop)).add ((h'.mul continuous_snd).mul (by fun_prop))

def angularSection (F : Set (Coeff n)) (R : ℝ) (z : FieldPair n) :=
  {ρ ∈ Icc (0:ℝ) R | move ρ z ∈ F}

def heavy (F : Set (Coeff n)) (R p : ℝ) :=
  {z : FieldPair n | p*R < volume.real (angularSection F R z)}

private def test (F : Set (Coeff n)) (R : ℝ) :=
  {z : FieldPair n × ℝ | z.2 ∈ Icc (0:ℝ) R ∧ move z.2 z.1 ∈ F}

private theorem measurable_test {F : Set (Coeff n)} (hf : MeasurableSet F) (R : ℝ) :
    MeasurableSet (test F R) :=
  (measurableSet_Icc.preimage measurable_snd).inter (hf.preimage (continuous_move n).measurable)

theorem measurable_heavy {F : Set (Coeff n)} (hf : MeasurableSet F) (R p : ℝ) :
    MeasurableSet (heavy F R p) :=
  measurableSet_lt measurable_const
    (measurable_measure_prodMk_left (ν:=volume) (measurable_test hf R)).ennreal_toReal

private theorem total {F : Set (Coeff n)} (hf : MeasurableSet F) {R : ℝ} (hr : 0 < R) :
    ((pairLaw n).prod volume).real (test F R) = R*(fieldLaw n).real F := by
  let I := Icc (0:ℝ) R
  let q := (fieldLaw n).real F
  have h (ρ : ℝ) :
      (pairLaw n).real ((fun z => (z,ρ)) ⁻¹' test F R) = I.indicator (fun _ => q) ρ := by
    by_cases hρ : ρ ∈ I
    · rw [indicator_of_mem hρ,show (fun z => (z,ρ)) ⁻¹' test F R = move ρ ⁻¹' F from
        Set.ext fun z => and_iff_right hρ,Measure.real,
        (move_law n ρ).measure_preimage hf.nullMeasurableSet]
      rfl
    rw [indicator_of_notMem hρ,show (fun z => (z,ρ)) ⁻¹' test F R = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun _ h => hρ h.1),measureReal_empty]
  have hI : MeasurableSet I := measurableSet_Icc
  rw [Measure.real,Measure.prod_apply_symm (measurable_test hf R),
    ←integral_toReal (measurable_measure_prodMk_right (measurable_test hf R)).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top _ _))]
  change (∫ ρ : ℝ, (pairLaw n).real ((fun z => (z,ρ)) ⁻¹' test F R)) = _
  simp_rw [h]
  rw [integral_indicator_const _ hI,smul_eq_mul,Real.volume_real_Icc_of_le hr.le,sub_zero]

theorem transfer {F : Set (Coeff n)} (hf : MeasurableSet F) {R p : ℝ} (hr : 0 < R) (hp : 0 ≤ p) :
    (fieldLaw n).real F ≤ p + (pairLaw n).real (heavy F R p) := by
  let B := heavy F R p
  let μ := pairLaw n
  have hB : MeasurableSet B := measurable_heavy hf _ _
  have hI : volume (Icc (0:ℝ) R) ≠ ⊤ := measure_Icc_lt_top.ne
  have hsub (z : FieldPair n) : angularSection F R z ⊆ Icc (0:ℝ) R := fun _ h => h.1
  have hh (z : FieldPair n) :
      volume.real (angularSection F R z) ≤ p*R + B.indicator (fun _ => R) z := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hp hr.le))
      exact (measureReal_mono (hsub z) hI).trans_eq (by
        rw [Real.volume_real_Icc_of_le hr.le,sub_zero])
    rw [indicator_of_notMem hz,add_zero]
    exact le_of_not_gt hz
  have hi : Integrable (B.indicator (fun _ => R)) μ := (integrable_const _).indicator hB
  have ht := (total hf hr).symm
  apply le_of_mul_le_mul_left _ hr
  rw [ht,Measure.real,Measure.prod_apply (measurable_test hf R),
    ←integral_toReal (measurable_measure_prodMk_left (measurable_test hf R)).aemeasurable
      (ae_of_all _ fun z => lt_top_iff_ne_top.mpr (measure_ne_top_of_subset (hsub z) hI))]
  change (∫ z, volume.real (angularSection F R z) ∂μ) ≤ R*(p+μ.real B)
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => measureReal_nonneg))
    ((integrable_const (p*R)).add hi) (ae_of_all _ hh)).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const (p*R)) hi,integral_const,integral_indicator_const _ hB,
    probReal_univ,one_smul,smul_eq_mul]
  ring

#print axioms transfer

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
