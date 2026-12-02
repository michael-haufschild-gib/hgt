import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.FieldIntervals.Counts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.FirstReturn
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCouplings.TerminalField
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCouplings.Resampling

/-! # Exponentially many discontinuities on each longitudinal field interval -/

open Filter MeasureTheory Set ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open PrefixCouplings
open private address address_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCouplings.TerminalField
noncomputable section

/-- Absolute date of the first scalar return after this field setting's own crossing. -/
def fieldVisit (ω : PathPauliDisorder) (p k : ℕ) (y : ℝ) :=
  visitDate (pathPauliDisorderShell (Function.update ω (p,Sum.inl 2) y) (k+1)) 0

private theorem update_shift (ω : PathPauliDisorder) {n : ℕ} (v : Fin (n+2)) (y d : ℝ) :
    let q : PathLabel n := .inl (v,2)
    let i := address q
    let u := pathPauliDisorderShell (Function.update ω i y) n
    WithLp.toLp 2 (shift u.ofLp q d)=pathPauliDisorderShell (Function.update ω i (y+d)) n := by
  intro q i u
  have hc (h : PathPauliDisorder) (l : PathLabel n) : (pathPauliDisorderShell h n) l=h (address l) := by
    cases l <;> rfl
  apply WithLp.ofLp_injective 2
  funext l
  change Function.update u.ofLp q (u q+d) l=_
  by_cases hl : l=q
  · subst l
    simp only [u,hc,i,Function.update_self]
  · rw [Function.update_of_ne hl]
    change (pathPauliDisorderShell (Function.update ω i y) n) l=(pathPauliDisorderShell (Function.update ω i (y+d)) n) l
    rw [hc,hc,Function.update_of_ne ((address_injective n).ne hl),Function.update_of_ne ((address_injective n).ne hl)]

private theorem local_field_detection {b : ℝ} (hb : 1<b) (hb' : b<2) (p : ℕ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᵐ y : ℝ ∂volume, ∀ᶠ k : ℕ in atTop,
      ∃ z, ¬ContinuousAt (fieldVisit ω p k) z ∧ z∈Icc y (y+1/b^(k+3)) := by
  let i : ℕ×PathPauliDirections := (p,.inl 2)
  have h := (resample_preserving (gaussianReal 0 1) i).quasiMeasurePreserving.ae
    (gaussian_first_scalar_return_discontinuity hb hb')
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hw
  filter_upwards [(gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hw] with y hy
  have hsmall := (tendsto_pow_const_div_const_pow_of_one_lt 16 hb).eventually_lt_const (zero_lt_one : (0:ℝ)<1)
  filter_upwards [hy,eventually_ge_atTop p,(tendsto_add_atTop_nat 3).eventually hsmall] with k hk hpk hsize
  let K := k+3
  let v : Fin K := ⟨p,by omega⟩
  let d := 1/b^K
  let u := pathPauliDisorderShell (Function.update ω i y) (k+1)
  have hd : 0<d := one_div_pos.mpr (pow_pos (zero_lt_one.trans hb) _)
  have hbound : d≤1/(K:ℝ)^16 := one_div_le_one_div_of_le (by dsimp only [K]; positivity)
    ((div_lt_one (pow_pos (zero_lt_one.trans hb) K)).mp hsize).le
  obtain ⟨t,ht,hn⟩ := hk v d (abs_of_pos hd).ge (by rwa [abs_of_pos hd])
  rw [uIcc_of_le hd.le] at ht
  refine ⟨y+t,?_,by dsimp only [d,K] at ht; exact ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩⟩
  intro hc
  apply hn
  have he : (fun w => visitDate (WithLp.toLp 2 (shift u.ofLp (.inl (v,2)) w)) 0) =
      fun w => fieldVisit ω p k (y+w) := by
    funext w
    exact congrArg (fun h => visitDate h 0) (update_shift ω v y w)
  rw [he]
  exact (hc.comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt

/-- On almost every chain, each fixed site's longitudinal field has more
than aᴷ first-return discontinuities on every nonempty open interval,
eventually for every fixed 1 < a < 2. -/
theorem gaussian_field_discontinuity_count {a : ℝ} (ha : 1<a) (ha' : a<2) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ p : ℕ, ∀ l u : ℝ, l<u → ∀ᶠ k : ℕ in atTop,
      ∀ Q : Finset ℝ, (Q.card:ℝ)≤a^(k+3) → ∃ z, ¬ContinuousAt (fieldVisit ω p k) z ∧ z∈Ioo l u ∧ z∉Q := by
  obtain ⟨b,hab,hb⟩ := exists_between ha'
  filter_upwards [ae_all_iff.mpr (local_field_detection (ha.trans hab) hb)] with ω hw p l u hlu
  exact field_interval_counts (fun k => {z | ¬ContinuousAt (fieldVisit ω p k) z}) ha hab (hw p) hlu

#print axioms gaussian_field_discontinuity_count
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
