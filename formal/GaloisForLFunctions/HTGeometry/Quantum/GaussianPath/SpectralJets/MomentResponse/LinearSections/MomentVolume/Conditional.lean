import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Jacobian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Witness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Slices

/-! # Conditional anti-concentration of all short even moments

Reveal every coordinate except specified onsite longitudinal fields.
A prediction can use all revealed data. Only the determinant threshold
is paid once outside the volume estimate. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d n : ℕ}
open Matrix Exponential

abbrev Data (K : ℕ) := Coordinates K → ℝ

def observe (d K : ℕ) (x : Data K) : Inputs d := fun i =>
  observable d (spectralEnsembleMatrix (chainPauliFin K) x) i / (2:ℝ)^K

def hidden (j : Fin d ↪ Fin (n+2)) : Fin d ↪ Coordinates (n+2) where
  toFun i := axis n (j i)
  inj' := by
    intro i k h
    exact j.injective (Sum.inl.inj (PathMonodromy.field_injective n h))

def Blind (j : Fin d ↪ Fin (n+2)) (p : Data (n+2) → Inputs d) : Prop :=
  ∀ x y, (∀ i, i ∉ range (hidden j) → x i=y i) → p x=p y

def close (r : ℝ) (x y : Inputs d) : Prop := ∀ i, |x i - y i| ≤ r

def prediction (j : Fin d ↪ Fin (n+2)) (p : Data (n+2) → Inputs d) (r : ℝ) :=
  {x | ample j x ∧ close r (observe d (n+2) x) (p x)}

theorem prediction_measurable (j : Fin d ↪ Fin (n+2)) {p : Data (n+2) → Inputs d}
    (hp : Measurable p) (r : ℝ) : MeasurableSet (prediction j p r) := by
  have hm : Continuous (spectralEnsembleMatrix (chainPauliFin (n+2))) := by
    unfold spectralEnsembleMatrix
    fun_prop
  have h (i : Fin d) : Continuous (fun x => observe d (n+2) x i) :=
    ((Complex.continuous_re.comp ((hm.pow (2*i.val+1+1)).matrix_trace))).div_const _
  have hd : Continuous (fun x => short n j x) := by
    apply continuous_matrix
    intro i l
    exact ((hm.pow (2*i.val+1)).mul continuous_const).matrix_trace
  have h₁ : MeasurableSet {x | ample j x} :=
    measurableSet_le measurable_const hd.matrix_det.norm.measurable
  have h₂ : MeasurableSet {x | close r (observe d (n+2) x) (p x)} := by
    simp only [close,setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (((h i).measurable.sub ((measurable_pi_apply i).comp hp)).abs) measurable_const
  exact h₁.inter h₂

private theorem slice {J : Type} [Fintype J] (e : Fin d ⊕ J ≃ Coordinates (n+2))
    (j : Fin d ↪ Fin (n+2)) (he : ∀ i, e (.inl i) = hidden j i) (y : J → ℝ) :
    ∃ H : Mat (2^(n+2)), ∀ x : Inputs d,
      affine H (fun i => chainPauliFin (n+2) (hidden j i)) x =
        spectralEnsembleMatrix (chainPauliFin (n+2)) (glue e x y) := by
  refine ⟨∑ i, (y i:ℂ) • chainPauliFin (n+2) (e (.inr i)),?_⟩
  intro x
  unfold spectralEnsembleMatrix
  rw [←Equiv.sum_comp e (fun i => (glue e x y i:ℂ) • chainPauliFin (n+2) i),
    Fintype.sum_sum_type]
  simp only [glue_left,glue_right]
  simp only [he,affine,add_comm]

private def box (K : ℕ) (p : Inputs d) (r : ℝ) :=
  Icc (fun i => (2:ℝ)^K*(p i-r)) (fun i => (2:ℝ)^K*(p i+r))

private theorem box_volume (K : ℕ) (p : Inputs d) {r : ℝ} (hr : 0 ≤ r) :
    volume (box K p r) = ENNReal.ofReal (((2:ℝ)^K*(2*r))^d) := by
  rw [box,Real.volume_Icc_pi]
  have h (i : Fin d) : (2:ℝ)^K*(p i+r)-2^K*(p i-r)=2^K*(2*r) := by ring
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (show 0 ≤ (2:ℝ)^K*(2*r) by positivity)]

def charge (K d : ℕ) (r : ℝ) : ℝ :=
  ((d:ℝ)^2+1)^d*(2*r)^d*((K:ℝ)^6)^(d^2)

private theorem simplify_charge {K : ℕ} (hk : 0 < K) {r : ℝ} (hr : 0 ≤ r)
    (p : Inputs d) {S : Set (Inputs d)}
    (h : ENNReal.ofReal (floorDet K d)*volume S ≤ ((d^2+1)^d:ℕ)*volume (box K p r)) :
    volume S ≤ ENNReal.ofReal (charge K d r) := by
  have hL : 0 < floorDet K d := by unfold floorDet; positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hL).ne'
    ENNReal.ofReal_ne_top).mp
  apply h.trans
  rw [box_volume _ _ hr,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul hL.le]
  apply ENNReal.ofReal_le_ofReal
  unfold charge floorDet
  push_cast
  rw [div_pow,one_pow,mul_pow]
  field_simp
  exact le_rfl

/-- A list of predictions pays only for its length on each conditional
slice. The singular tail is independent of the prediction. -/
theorem conditional (j : Fin d ↪ Fin (n+2))
    {p : Data (n+2) → Inputs d} (hp : Measurable p) (hb : Blind j p)
    {r : ℝ} (hr : 0 ≤ r) :
    law (Coordinates (n+2)) (prediction j p r) ≤ ENNReal.ofReal (charge (n+2) d r) := by
  classical
  let e := splitAt (hidden j)
  have hs := prediction_measurable j hp r
  apply sliced e hs
  intro y
  let u (x : Inputs d) := glue e x y
  let P := p (u 0)
  have hp' (x : Inputs d) : p (u x) = P := by
    apply hb
    intro l hl
    obtain ⟨a,rfl⟩ := e.surjective l
    rcases a with i|i
    · exact (hl ⟨i,rfl⟩).elim
    simp only [u,glue_right]
  let Z := fun i => chainPauliFin (n+2) (hidden j i)
  obtain ⟨H,hH⟩ := slice e j (fun i => rfl) y
  have hh (x) : (affine H Z x).IsHermitian := by
    unfold Z
    rw [hH]
    exact isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian _) _
  let S := {x : Inputs d | u x ∈ prediction j p r}
  have hu : Measurable u := (glue_law e).measurable.comp (measurable_id.prodMk measurable_const)
  have hf : MapsTo (moments H Z) S (box (n+2) P r) := by
    intro x hx
    let D := (2:ℝ)^(n+2)
    have hD : 0 < D := by unfold D; positivity
    have h (i) : |moments H Z x i / D - P i| ≤ r := by
      rw [←hp' x,moments]
      unfold Z
      rw [hH]
      exact hx.2 i
    constructor
    · intro i
      apply (le_div_iff₀' hD).mp
      linarith only [(abs_le.mp (h i)).1]
    intro i
    apply (div_le_iff₀' hD).mp
    linarith only [(abs_le.mp (h i)).2]
  apply simplify_charge (by omega : 0<n+2) hr P
  apply regular_volume H Z hh (fun _ => chainPauliFin_isHermitian ..)
    (hs.preimage hu) measurableSet_Icc hf (by unfold floorDet; positivity)
  intro x hx
  unfold Z
  rw [hH]
  exact hx.1

#print axioms conditional

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
