import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FieldProjection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.FieldActions
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.ConditionalLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.JointHaar

/-! # Exclusion of algebraic phase relations over prescribed null date sets -/

open Set Filter Topology Matrix MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes
noncomputable section

/-- Each frequency is measured relative to the chosen ordered energy. -/
def fieldGaps (ω : PathPauliDisorder) (k : ℕ) (r : Config k) (i : {i : Config k // i≠r}) (y : ℝ) :=
  orderedBoundaryEnergy ω k y i.val-orderedBoundaryEnergy ω k y r

private theorem scaled_gap_germ {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (ha : IsAlgebraic (RatFunc ℂ) (ofMero f hf.meromorphicAt))
    (hb : IsAlgebraic (RatFunc ℂ) (ofMero g hg.meromorphicAt)) (c : ℂ)
    (hm : MeromorphicAt (fun z => c*(f z-g z)) 0) :
    IsAlgebraic (RatFunc ℂ) (ofMero _ hm) := by
  let K := (algebraicClosure (RatFunc ℂ) MeroGerm).restrictScalars ℂ
  have h := K.mul_mem (K.algebraMap_mem c) (K.sub_mem
    (show ofMero f hf.meromorphicAt∈K from mem_algebraicClosure_iff.mpr ha)
    (show ofMero g hg.meromorphicAt∈K from mem_algebraicClosure_iff.mpr hb))
  rw [algebraMap_complex_meroGerm,ofMero_sub,ofMero_mul] at h
  exact mem_algebraicClosure_iff.mp h

/-- Over any null set of nonzero dates, a nonzero polynomial in the field
and relative phases can vanish only on a null set of terminal fields. -/
theorem gaussian_null_date_polynomial :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r : Config k) (S : Set ℝ), volume S=0 →
      ∀ p : MvPolynomial {i : Config k // i≠r} ℂ[X], p≠0 →
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ t∈S, t≠0 →
        p.eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue (fieldGaps ω k r) t y)≠0 := by
  filter_upwards [gaussian_ordered_null_frequencies,gaussian_boundary_projective_slopes] with ω hnull hs k r S hS p hp
  apply null_times_phase_test _ S hS _ p hp
  obtain ⟨B,hB,hreg⟩ := hs k
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero volume)] with y hy
  obtain ⟨hi,hana,_⟩ := hreg y hy
  refine ⟨fun i => (hana i.val).sub (hana r),?_⟩
  intro t ht
  let c := -Complex.I*(t:ℂ)
  have hc : c≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)
  let e := Fintype.equivFin (Config k)
  let perm := (e.trans (Tuple.sort ((boundaryHermitian ω k y).eigenvalues ∘ e.symm))).trans e.symm
  have hin : Function.Injective (boundaryHermitian ω k y).eigenvalues := by
    intro u v huv
    apply perm.symm.injective
    apply hi.injective
    change (boundaryHermitian ω k y).eigenvalues (perm (perm.symm u)) =
      (boundaryHermitian ω k y).eigenvalues (perm (perm.symm v))
    simpa only [Equiv.apply_symm_apply] using huv
  have hZ : (SpinExtension.lastPauli (k+2) 2).IsHermitian := by
    rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
  choose f hf halg hval using fun i : Config k => sorted_field_germ
    (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian
    hZ (boundaryHermitian ω k) hin (e i)
  let g (i : {i : Config k // i≠r}) (z : ℂ) := c*(f i.val z-f r z)
  have hg i : AnalyticAt ℂ (g i) 0 := analyticAt_const.mul ((hf i.val).sub (hf r))
  have hag (i : {i : Config k // i≠r}) := scaled_gap_germ (hf i.val) (hf r) (halg i.val) (halg r) c (hg i).meromorphicAt
  have hlevels (i : Config k) : ∀ᶠ v : ℝ in 𝓝 0,
      f i v=(orderedBoundaryEnergy ω k (y+v) i:ℂ) := hval i
  have hr : ∀ᶠ v : ℝ in 𝓝 0, ∀ i, g i v=c*(fieldGaps ω k r i (y+v):ℂ) := by
    filter_upwards [Filter.eventually_all.mpr hlevels] with v hv i
    simp only [g,fieldGaps,Complex.ofReal_sub,hv]
  refine ⟨g,hg,hag,?_,hr⟩
  intro m hm C
  refine nonconstant_action_germ g _ hg hc hr m ?_ C
  intro a
  have hne : liftPacket r m≠0 := by
    intro hz
    apply hm
    funext i
    simpa only [liftPacket,dif_neg i.property,Pi.zero_apply] using congrFun hz i.val
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hnull k {a} (measure_singleton a)] with z hz h
  apply hz (liftPacket r m) hne (lift_sum r m)
  rw [lift_energy]
  exact h

#print axioms gaussian_null_date_polynomial
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
