import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.EigenlineTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.RecordBound
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.VisitIndices.Counting

/-! # Long records of circuit powers with varying frames and initial alignments -/

open Matrix Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Classical
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open EntrySensitivity.PrescribedCharacters.VisitIndices
noncomputable section
variable {J I : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (J : Type) := Matrix J J ℂ
private abbrev Rel (r : I) := {i : I // i ≠ r}

/-- Frequency in the first M+1 physical observations of one power simulator. -/
def powerFrequency (H : selfAdjoint (Mat J)) (a t : ℝ) (W B : unitary (Mat J)) (e : ℝ) (M : ℕ) : ℝ :=
  (Nat.count (fun j : ℕ => ∃ c : ℂ, ‖c‖=1 ∧
    ‖unitaryEvolution H.val (a+(j:ℝ)*t)-c • (W.val^j*B.val)‖≤e) (M+1):ℝ)/(M+1)

omit [Nonempty J] [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem relative_reading (H : selfAdjoint (Mat J)) (ρ : I → J) (r : I)
    (t : ℝ) (i : Rel r) :
    (((energyTurn H.2.isHermitian.eigenvalues (ρ i) t -
      energyTurn H.2.isHermitian.eigenvalues (ρ r) t).toCircle):ℂ) =
      anchorPhase H.2.isHermitian.eigenvalues (ρ i) t / anchorPhase H.2.isHermitian.eigenvalues (ρ r) t := by
  rw [sub_eq_add_neg (energyTurn _ _ _) (energyTurn _ _ _),AddCircle.toCircle_add,AddCircle.toCircle_neg,Circle.coe_mul,Circle.coe_inv,
    energyTurn_spec,energyTurn_spec,div_eq_mul_inv]

private theorem norm_sub_limit {E : Type*} [NormedRing E] [StarRing E]
    {V : ℕ → unitary E} {U : unitary E} (h : Tendsto V atTop (𝓝 U)) :
    Tendsto (fun k => ‖(V k).val-U.val‖) atTop (𝓝 0) := by
  have hc : Continuous (fun W : unitary E => ‖W.val-U.val‖) :=
    (continuous_subtype_val.sub continuous_const).norm
  have hh := (hc.tendsto U).comp h
  change Tendsto (fun k => ‖(V k).val-U.val‖) atTop (𝓝 ‖U.val-U.val‖) at hh
  rwa [sub_self,norm_zero] at hh

/-- If the limiting physical clock leaves the selected relative phases free
over the limiting step spectrum, a simulator cannot fit more than their Haar
arc fraction. Origins can vary independently of all step and frame data. -/
theorem observed_power_bound (H : selfAdjoint (Mat J)) (ρ : I → J) (r : I)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (a t : ℕ → ℝ) {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (W B Q : ℕ → unitary (Mat J)) (y : ℕ → UnitAddTorus J)
    (hdiag : ∀ k, star (Q k).val*(W k).val*(Q k).val=diagonal fun j => ((y k j).toCircle:ℂ))
    {B₀ Q₀ : unitary (Mat J)} {y₀ : UnitAddTorus J}
    (hB : Tendsto B atTop (𝓝 B₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (F : IntermediateField ℚ ℂ) (hs : ∀ j, ((y₀ j).toCircle : ℂ) ∈ F)
    (hi : AlgebraicIndependent F (fun i : Rel r => anchorPhase H.2.isHermitian.eigenvalues (ρ i) t₀ /
      anchorPhase H.2.isHermitian.eigenvalues (ρ r) t₀))
    {e e' b : ℝ} (hee : e<e') (he' : e'∈Ioo (0:ℝ) (Real.sqrt 2))
    (hb : (Fintype.card I:ℝ)*SharpOccupation.physicalArc e'^(Fintype.card I-1)<b) :
    ∀ᶠ k in atTop, powerFrequency H (a k) (t k) (W k) (B k) e (N k) < b := by
  classical
  let E := H.2.isHermitian.eigenvalues
  let u (i : I) := H.2.isHermitian.eigenvectorBasis (ρ i)
  let θ (v : ℝ) (i : Rel r) := energyTurn E (ρ i) v-energyTurn E (ρ r) v
  let z (k : ℕ) := Sum.elim (θ (t k)) (y k)
  let v := Sum.elim (θ t₀) y₀
  let o (k : ℕ) := Sum.elim (θ (a k)) (0 : UnitAddTorus J)
  let f (k j : ℕ) := o k + j • z k
  let A := jointTube r u (frameColumns u Q₀ B₀) e'
  have hu (i : I) : ‖u i‖=1 := H.2.isHermitian.eigenvectorBasis.orthonormal.1 _
  have hz : Tendsto z atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    rintro (i|j)
    · exact (((continuous_energyTurn E (ρ i)).sub (continuous_energyTurn E (ρ r))).continuousAt.tendsto).comp ht
    · exact (tendsto_pi_nhds.mp hy) j
  have hfree : AlgebraicIndependent F (fun i : Rel r => ((v (Sum.inl i)).toCircle : ℂ)) := by
    simpa only [v,Sum.elim_inl,θ,E,relative_reading] using hi
  have hmass := record_tube_bound r u hu (frameColumns u Q₀ B₀) (continuous_frameColumns ..)
    (norm_frameColumns u hu Q₀ B₀) N hN o z hz F hfree hs he' hb
  have hq := norm_sub_limit (E:=Mat J) hQ
  have hb' := norm_sub_limit (E:=Mat J) hB
  have hδ := ((tendsto_const_nhds (x:=(2:ℝ))).mul hq).add hb'
  rw [mul_zero,add_zero] at hδ
  filter_upwards [hmass,hδ.eventually_lt_const (sub_pos.mpr hee)] with k hk hmargin
  apply lt_of_le_of_lt _ hk
  change powerFrequency H _ _ _ _ _ _ ≤ (integerClockPrefixLaw (f k) (N k) : Measure _).real A
  rw [prefix_count _ _ (isClosed_jointTube r u _ (continuous_frameColumns ..) e').measurableSet]
  unfold powerFrequency
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Nat.count_mono_left
  rintro j _ ⟨c,hc,hfit⟩
  let Y := j • y k
  have hW : (W k).val^j*(B k).val=frameMatrix (Q k) (B k) Y := by
    rw [basis_power (Q k) (W k) _ (hdiag k) j]
    simp only [Y,frameMatrix,Pi.smul_apply,AddCircle.toCircle_nsmul,Circle.coe_pow]
  rw [hW] at hfit
  let U := unitaryEvolution H.val (a k+(j:ℝ)*t k)
  have hnear : ‖U-c • frameMatrix Q₀ B₀ Y‖≤e' := by
    have h := dist_triangle U (c • frameMatrix (Q k) (B k) Y) (c • frameMatrix Q₀ B₀ Y)
    simp only [dist_eq_norm,←smul_sub,norm_smul,hc,one_mul] at h
    exact h.trans ((add_le_add hfit (frameMatrix_distance (Q k) Q₀ (B k) B₀ Y)).trans (by linarith only [hmargin]))
  have hh := fits_eigenlines H ρ r (a k+(j:ℝ)*t k) (frameMatrix Q₀ B₀ Y) ⟨c,hc,hnear⟩
  have hθ : f k j ∘ Sum.inl=θ (a k+(j:ℝ)*t k) := by
    funext i
    change θ (a k) i+j • θ (t k) i=_
    simp only [θ,energyTurn_record,nsmul_sub]
    abel
  have hY : f k j ∘ Sum.inr=Y := by funext l; exact zero_add _
  change columnFits u (frameColumns u Q₀ B₀ (f k j ∘ Sum.inr))
    (relativeUnitPhasePacket r (f k j ∘ Sum.inl)) e'
  rw [hθ,hY]
  exact hh

#print axioms observed_power_bound
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
