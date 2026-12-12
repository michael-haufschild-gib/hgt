import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Scale
import GaloisForLFunctions.HTGeometry.HolomorphicRealTaylor
import GaloisForLFunctions.HTGeometry.SampledSmallInterpolation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Averaging
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Slicing

/-! # Gaussian samples near the far end of a calibrated line

Use Cauchy's bound on a fixed disk before separating the sample
nodes. This keeps the cost of their small spacing out of the
interpolation remainder. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open SpectralJets.MomentResponse.LinearSections
open SpectralJets.MomentResponse.LinearSections.Growth
variable {K q N : ℕ}
open MeasureTheory ProbabilityTheory
open SpectralJets.MomentResponse.LinearSections.Disorder

def Tested (q : ℕ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ tiny (q^8) ≤ |(f 0).re| ∧
    ∀ z : ℂ, ‖z‖≤3 → ‖f z‖≤2^(q^24)

private theorem smooth_real {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (f x).re) := by
  have hc : ContDiff ℂ (⊤ : ℕ∞) f := hf.contDiff
  exact Complex.reCLM.contDiff.comp ((hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

theorem tested_bound {f : ℂ → ℂ} (h : Tested q f) (m : ℕ)
    (x : ℝ) (hx : x∈Set.Icc (0:ℝ) (0+1)) :
    |iteratedDeriv m (fun u : ℝ => (f u).re) x| ≤
      m.factorial*2^(q^24)/(2:ℝ)^m := by
  rw [iteratedDeriv_eq_re_of_differentiableOn isOpen_univ h.1.differentiableOn
    isOpen_univ (fun _ _ => Set.mem_univ _) (fun _ _ => rfl) m (Set.mem_univ x)]
  apply (Complex.abs_re_le_norm _).trans
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
    (by norm_num : (0:ℝ)<2) h.1.diffContOnCl
  intro z hz
  apply h.2.2
  have he := Metric.mem_sphere.mp hz
  rw [dist_eq_norm] at he
  have hn : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx.1]
  have ht := norm_add_le (z-(x:ℂ)) (x:ℂ)
  rw [sub_add_cancel,he,hn] at ht
  linarith only [ht,hx.2]

/-- A fixed disk suffices even when the mesh spacing tends to zero. -/
theorem few_nodes (hk : 1≤K) (ht : K≤q^32) (hq : 1024≤q)
    {f : ℂ → ℂ} (h : Tested q f) {s : Finset ℕ}
    (hs : ∀ i∈s, i<K^5) (hb : ∀ i∈s, |(f (node K i)).re|≤tiny (q^28)) :
    s.card≤q^25 := by
  classical
  by_contra! hn
  obtain ⟨t,hts,hc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hn)
  let u := t.image (node K)
  have hu : u.card=q^25+1 := by
    rw [show u=t.image (node K) from rfl,card_image_of_injective _ (node_inj hk),hc]
  have hsub : ↑u ⊆ Set.Icc (0:ℝ) (0+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact node_mem hk (hs i (hts hi))
  have hd (x) (hx : x∈u) (y) (hy : y∈u) (hne : x≠y) : sep K≤|x-y| := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact separated_nodes hk (fun he => hne (by rw [he]))
  have hp : 0<(K:ℝ) := by exact_mod_cast hk
  have he (x : ℝ) (hx : x∈u) : |(f x).re|≤tiny (q^28) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hb i (hts hi)
  have ha := _root_.HTGeometry.abs_le_of_sampled_small (smooth_real h.1) hu hsub
    (show 0<sep K by unfold sep;positivity) hd (tested_bound h _) he
    (show (0:ℝ)∈Set.Icc 0 (0+1) by simp)
  rw [Complex.ofReal_zero] at ha
  exact (grid_price hk ht hq rfl).not_ge (h.2.1.trans ha)

variable {I : Type} [Fintype I]

open scoped Classical in
theorem extrapolate (hk : 2≤K) (hn : Fintype.card I ≤ 12*K)
    (hl : q^31≤K) (ht : K≤q^32) (hq : 1024≤q) (w : I → ℝ)
    (hw : energy w ≤ (K:ℝ)^21) (E : Set (I → ℝ)) (hE : MeasurableSet E)
    (h : ∀ g, energy g ≤ 64*(K:ℝ) → ∃ f, Tested q f ∧
      ∀ j : ℕ, j<K^5 → step (mesh K j) w g ∈ E →
        |(f (node K j)).re| ≤ tiny (q^28)) :
    (law I).real E ≤ Real.exp 2 * (2/(K:ℝ)^2) := by
  apply average hk hn w hw E hE
  intro g hg
  obtain ⟨f,hf,hs⟩ := h g hg
  have hp : 0<q := by omega
  refine le_trans (b:=q^25) ?_ ((Nat.pow_le_pow_right hp (by norm_num : 25≤31)).trans
    (hl.trans (Nat.le_self_pow (by norm_num) _)))
  exact few_nodes (by omega) ht hq hf (fun _ h => mem_range.mp (mem_filter.mp h).1)
    fun j h => hs j (mem_range.mp (mem_filter.mp h).1) (mem_filter.mp h).2

/-- Refresh just the chosen coordinates. Their complements stay
fixed throughout each extrapolation and may be arbitrary. -/
theorem refresh (hk : 2≤K) (hn : Fintype.card I ≤ 12*K)
    (hl : q^31≤K) (ht : K≤q^32) (hq : 1024≤q) (w : I → ℝ)
    (hw : energy w ≤ (K:ℝ)^21) (D : I → Prop) [DecidablePred D]
    (E : Set (I → ℝ)) (hE : MeasurableSet E)
    (h : ∀ x g : I → ℝ, energy g ≤ 64*(K:ℝ) → ∃ f, Tested q f ∧
      ∀ j : ℕ, j<K^5 → (fun i => if D i then step (mesh K j) w g i else x i) ∈ E →
        |(f (node K j)).re| ≤ tiny (q^28)) :
    law I E ≤ ENNReal.ofReal (Real.exp 2*(2/(K:ℝ)^2)) := by
  let a (i : I) : ℝ := if D i then 0 else 1
  let b (i : I) : ℝ := if D i then 1 else 0
  have hm := mix_law a b (fun i => by by_cases h : D i <;> simp [a,b,h])
  have he : MeasurableSet (mix a b ⁻¹' E) := hE.preimage hm.measurable
  rw [←hm.measure_preimage hE.nullMeasurableSet,Measure.prod_apply he]
  apply le_trans (lintegral_mono (g:=fun _ => ENNReal.ofReal (Real.exp 2*(2/(K:ℝ)^2))) ?_)
  · rw [lintegral_const,IsProbabilityMeasure.measure_univ,mul_one]
  intro x
  let S := Prod.mk x ⁻¹' (mix a b ⁻¹' E)
  have hs : MeasurableSet S := he.preimage (measurable_const.prodMk measurable_id)
  rw [←ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply extrapolate hk hn hl ht hq w hw S hs
  intro g hg
  obtain ⟨f,hf,hg'⟩ := h x g hg
  refine ⟨f,hf,fun j hj hu => hg' j hj ?_⟩
  have heq : (fun i => if D i then step (mesh K j) w g i else x i)=
      mix a b (x,step (mesh K j) w g) := by
    funext i
    by_cases h : D i <;> simp [mix,a,b,h]
  rw [heq]
  exact hu

#print axioms refresh
#print axioms extrapolate

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
