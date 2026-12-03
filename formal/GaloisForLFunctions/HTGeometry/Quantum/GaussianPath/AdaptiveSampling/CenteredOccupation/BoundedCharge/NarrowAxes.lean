import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.PivotPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.BoundedCharge.Multiples
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.PerturbedBoxes

/-! # Box frequencies for a clock with a bounded resonant charge -/

open Filter Set MeasureTheory Finset Real Topology
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.BoundedCharge
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem scaled_phase (v t : ℝ) (l : ℕ) :
    ((t*((l:ℝ)*v)/(2*π):ℝ):UnitAddCircle) = l • ((t*v/(2*π):ℝ):UnitAddCircle) := by
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul]
  congr 1
  ring

private def readout (m : I → ℤ) (p : I) (i : {j : I // j≠p}) :=
  if m i=0 then (m p).natAbs else 1

/-- Width retained on a nonpivot readout. Only charged axes lose the factor B+1. -/
def readoutWidth (m : I → ℤ) (p : I) (B : ℕ) (y : ℝ) (i : {j : I // j≠p}) :=
  y*(if m i=0 then 1 else ((B:ℝ)+1)⁻¹)

/-- Only charged nonpivot coordinates require a narrower interval. The
pivot is recovered at the retained multiples, using the exact resonance. -/
theorem narrow_box (ω : I → ℝ) {τ : ℝ} (m : I → ℤ) (k : ℤ)
    (hk : τ*finiteTorusCharacterDetuning m ω=(k:ℝ)*(2*π))
    (hgen : ∀ (w : I → ℤ) (l : ℤ), τ*finiteTorusCharacterDetuning w ω=(l:ℝ)*(2*π) →
      ∃ j : ℤ, w=fun i => j*m i) (p : I) (hp : m p≠0) (B : ℕ)
    (hB : ∑ i, (m i).natAbs ≤ B) {y : ℝ} (hy : 0<y) (hy' : y≤1) :
    (∏ i, ENNReal.ofReal (readoutWidth m p B y i)) ≤ ((m p).natAbs : ℝ≥0∞) *
      atTop.liminf (fun N => (integerClockPrefixLaw (fun n => finiteClockPhasePoint ω ((n:ℝ)*τ)) N :
        Measure (UnitAddTorus I)) (arcBox 0 (fun _ => y))) := by
  let L := (m p).natAbs
  have hL : 0<L := Int.natAbs_pos.mpr hp
  let γ (i : {j : I // j≠p}) := ((readout m p i:ℕ):ℝ)*ω i
  have hf : FreeAtStep γ τ := free_readouts ω m hgen p hp _ (fun i => by
    dsimp [readout]; split <;> first | exact hL | exact Nat.zero_lt_one)
  let f (j : ℕ) := finiteClockPhasePoint γ ((j:ℝ)*τ)
  let g (j : ℕ) := finiteClockPhasePoint ω ((j:ℝ)*τ)
  let A := arcBox 0 (readoutWidth m p B y)
  let D := arcBox (0 : UnitAddTorus I) (fun _ => y)
  have hwidth (i) : readoutWidth m p B y i≤1 := by
    apply le_trans _ hy'
    unfold readoutWidth
    apply mul_le_of_le_one_right hy.le
    split
    · rfl
    · exact inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) B])
  have hit (j : ℕ) (ha : f j∈A) : g (L*j)∈D := by
    have he (i : {i : I // i≠p}) : f j i=readout m p i • g j i :=
      scaled_phase (ω i) _ _
    have hread (i : {i : I // i≠p}) : ‖readout m p i • g j i‖<readoutWidth m p B y i/2 := by
      have hi : dist (f j i) 0<readoutWidth m p B y i/2 := ha i (mem_univ i)
      rwa [he i,dist_zero_right] at hi
    have h := pivot_control m p (g j) (tick_relation ω m k hk j) (B:=(B:ℝ))
      (by exact_mod_cast hB) (half_pos hy) (by
        intro i hi hm
        have hr := hread ⟨i,hi⟩
        simp only [readout,readoutWidth,if_neg hm,one_nsmul] at hr
        exact hr.le.trans_eq (by ring)) (by
        intro i hi hm
        simpa only [readout,readoutWidth,if_pos hm,mul_one] using hread ⟨i,hi⟩)
    intro i _
    change dist (g (L*j) i) 0<y/2
    rw [dist_zero_right]
    have he' : g (L*j) i=L • g j i := by
      change (((((L*j:ℕ):ℝ)*τ)*ω i/(2*π):ℝ):UnitAddCircle)=_
      rw [Nat.cast_mul,show (L:ℝ)*j*τ*ω i=((j:ℝ)*τ)*((L:ℝ)*ω i) by ring,scaled_phase]
      rfl
    simpa only [he'] using h i
  have hdiv : Tendsto (fun N : ℕ => N/L) atTop atTop := tendsto_atTop.mpr fun M =>
    (eventually_ge_atTop (M*L)).mono fun N hN => (Nat.le_div_iff_mul_le hL).mpr hN
  have hconv : Tendsto (integerClockPrefixLaw f) atTop (𝓝 (finiteTorusHaarProbabilityMeasure _)) := by
    simpa only [zero_add] using affine_phaseLaw γ τ 0 hf
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hconv.comp hdiv) (isOpen_arcBox 0 (readoutWidth m p B y))
  rw [finiteTorusHaarProbabilityMeasure_toMeasure_eq_volume,volume_arcBox _ _ hwidth] at hl
  apply hl.trans
  rw [←ENNReal.liminf_const_mul_of_ne_top (by finiteness : (L:ℝ≥0∞)≠⊤)]
  apply liminf_le_liminf (Eventually.of_forall fun N => ?_)
  have hh := multiple_frequency f g (isOpen_arcBox _ _).measurableSet (isOpen_arcBox _ _).measurableSet hL hit N
  simpa only [Function.comp_apply,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_mul (Nat.cast_nonneg L),ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh

#print axioms narrow_box
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation.BoundedCharge
