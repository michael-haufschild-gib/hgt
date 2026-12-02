import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.ComparableWindings.CompactTranslations
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.ClockRows
import GaloisForLFunctions.HTGeometry.ActivePhaseLattice

/-! # Comparable integer windings of one energy pair have independent spectator phases -/

open Filter Set MeasureTheory Real Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
open PrescribedTimes.PhaseLaws
noncomputable section
variable {J : Type*} [Fintype J]

/-- Relative phases at the prescribed integer windings, measured from the
same endpoint of the same energy pair. Each row may use its own arc. -/
def roundedRows (k : ℕ) (i j : Level k) (v r : J→ℝ) (n : ℕ) (x : Coupling k) : UnitAddTorus (J×Outside i j) :=
  fun p => (((1-r p.1+(⌊(n:ℝ)*v p.1⌋₊:ℝ))*gapFrequency k i j x p.2:ℝ):UnitAddCircle)

omit [Fintype J] in
theorem measurable_roundedRows (k : ℕ) (i j : Level k) (v r : J→ℝ) (n : ℕ) :
    Measurable (roundedRows k i j v r n) := measurable_pi_lambda _ fun p =>
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp (((measurable_pi_apply p.2).comp
    (gapFrequency_measurable k i j)).const_mul _)

theorem rounded_rows_haar (k : ℕ) {i j : Level k} (hij : i≠j) (v r : J→ℝ)
    (hv : RationallyIndependentFrequency v) (hp : ∀ l, 0≤v l)
    (μ : ProbabilityMeasure (Coupling k)) (hμ : (μ : Measure (Coupling k))≪volume) :
    Tendsto (fun n => μ.map (measurable_roundedRows k i j v r n).aemeasurable) atTop
      (𝓝 (finiteTorusHaarProbabilityMeasure _)) := by
  classical
  apply probabilityMeasure_tendsto_of_mFourier_integral_tendsto
  intro m
  rw [finiteTorusHaarProbabilityMeasure_mFourier_integral]
  by_cases hm : m=0
  · subst m
    simp only [UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,integral_const,probReal_univ,one_smul]
    exact tendsto_const_nhds
  rw [if_neg hm]
  let F := gapFrequency k i j
  let a (l : Outside i j) := ∑ s : J, (m (s,l):ℝ)*v s
  have ha : a≠0 := by
    intro h
    apply hm
    funext p
    rcases p with ⟨s,l⟩
    exact congrFun (hv (fun j => m (j,l)) (congrFun h l)) s
  let A (x : Coupling k) := -(∑ l, a l*F x l)
  have hA : Measurable A := (Finset.measurable_fun_sum _ fun l _ =>
    (((measurable_pi_apply l).comp (gapFrequency_measurable k i j)).const_mul (a l))).neg
  let z (n : ℕ) (s : J) := (⌊(n:ℝ)*v s⌋₊:ℝ)-(n:ℝ)*v s
  let B := Set.pi (univ : Set J) (fun _ => Icc (-1:ℝ) 0)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hz (n) : z n∈B := by
    intro s _
    have h₁ := Nat.lt_floor_add_one ((n:ℝ)*v s)
    have h₂ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hp s))
    exact ⟨by dsimp only [z]; linarith only [h₁],sub_nonpos.mpr h₂⟩
  let U (b : J→ℝ) (x : Coupling k) : UnitAddTorus (J×Outside i j) :=
    fun p => (((1-r p.1+b p.1)*F x p.2:ℝ):UnitAddCircle)
  let g (b : J→ℝ) (x : Coupling k) := UnitAddTorus.mFourier m (U b x)
  have hmg b : Measurable (g b) := (UnitAddTorus.mFourier m).continuous.measurable.comp
    (measurable_pi_lambda _ fun p => (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
      (((measurable_pi_apply p.2).comp (gapFrequency_measurable k i j)).const_mul _))
  have hcg x : Continuous (fun b => g b x) := (UnitAddTorus.mFourier m).continuous.comp
    (continuous_pi fun p => (AddCircle.continuous_mk' (1:ℝ)).comp
      ((continuous_const.add (continuous_apply p.1)).mul continuous_const))
  have hnorm b x : ‖g b x‖=1 := by
    simp only [g,UnitAddTorus.mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]
  let T (n : ℕ) := 2*π*(n:ℝ)
  have htime : Tendsto T atTop (cocompact ℝ) :=
    (Filter.Tendsto.const_mul_atTop two_pi_pos (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_right atTop_le_cocompact
  have hlim := compact_translation_decay (μ : Measure _) A hA (gap_projection_ac k i j hij _ hμ a ha)
    g hmg hcg hnorm hB z hz T htime
  apply hlim.congr
  intro n
  rw [ProbabilityMeasure.toMeasure_map,integral_map (measurable_roundedRows k i j v r n).aemeasurable
    (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun x => ?_)
  have hadd : roundedRows k i j v r n x = U (z n) x+finiteClockPhasePoint (clockRows k i j v x) (T n) := by
    funext p
    change ((_:ℝ):UnitAddCircle)=((_:ℝ):UnitAddCircle)+((_:ℝ):UnitAddCircle)
    rw [←AddCircle.coe_add]
    congr 1
    dsimp only [roundedRows,U,z,F,finiteClockPhasePoint,clockRows,T]
    field_simp [two_pi_pos.ne']
    ring
  have hdet : finiteTorusCharacterDetuning m (clockRows k i j v x) = -A x := by
    simp only [A,neg_neg,finiteTorusCharacterDetuning,clockRows,Fintype.sum_prod_type,a,Finset.sum_mul,mul_assoc,F]
    exact Finset.sum_comm
  rw [hadd,show ∀ a b : UnitAddTorus (J×Outside i j), UnitAddTorus.mFourier m (a+b)=
      UnitAddTorus.mFourier m a*UnitAddTorus.mFourier m b from fun a b => by
        simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_add_point,Finset.prod_mul_distrib],
    mFourier_finiteClockPhasePoint,hdet]
  simp only [g,PrescribedTimes.PhaseLaws.oscillation,mul_neg,Complex.ofReal_neg]

#print axioms rounded_rows_haar
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
