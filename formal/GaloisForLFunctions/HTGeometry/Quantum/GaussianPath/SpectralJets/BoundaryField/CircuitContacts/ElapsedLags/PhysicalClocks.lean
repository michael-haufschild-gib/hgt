import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.FieldClocks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.PhysicalTests

/-! # Relative phases at lags from a closing pair of a physical Gaussian prefix -/

open Matrix Filter Topology Set MeasureTheory Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes
noncomputable section

private theorem difference_algebraic {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (ha : IsAlgebraic (RatFunc ℂ) (ofMero f hf.meromorphicAt))
    (hb : IsAlgebraic (RatFunc ℂ) (ofMero g hg.meromorphicAt)) :
    IsAlgebraic (RatFunc ℂ) (ofMero (fun z => f z-g z) (hf.sub hg).meromorphicAt) := by
  let L := algebraicClosure (RatFunc ℂ) MeroGerm
  have h := L.sub_mem (show ofMero f hf.meromorphicAt∈L from mem_algebraicClosure_iff.mpr ha)
    (show ofMero g hg.meromorphicAt∈L from mem_algebraicClosure_iff.mpr hb)
  rw [ofMero_sub] at h
  exact mem_algebraicClosure_iff.mp h

/-- A balanced sum of ordered energy gaps takes a prescribed value at
only finitely many settings of the terminal field. -/
theorem gaussian_finite_anchored_levels :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r : Config k) (m : {i : Config k // i≠r}→ℤ),
      m≠0 → ∀ c : ℝ, {y : ℝ | (∑ i, (m i:ℝ)*fieldGaps ω k r i y)=c}.Finite := by
  filter_upwards [gaussian_integer_action_levels] with ω hfin k r m hm c
  let e := Fintype.equivFin (Config k)
  let E (y : ℝ) := (boundaryHermitian ω k y).eigenvalues
  let b (y : ℝ) := (e.trans (Tuple.sort (E y ∘ e.symm))).trans e.symm
  have hn : liftPacket r m≠0 := by
    intro hz
    apply hm
    funext l
    simpa only [liftPacket,dif_neg l.property,Pi.zero_apply] using congrFun hz l.val
  apply (hfin k _ hn (lift_sum r m) c).subset
  intro y hy
  refine Or.inr ⟨b y,?_⟩
  change (∑ l, (liftPacket r m l:ℝ)*orderedBoundaryEnergy ω k y l)=c
  rw [lift_energy]
  exact hy

/-- For an ordered closing pair, a null set of elapsed lags misses the
zeros of each spectral test apart from the countable rational secants. -/
theorem gaussian_closing_clock_tests :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (r i j : Config k), i≠j →
      ∀ (κ : ℝ) (S : Set ℝ), volume S=0 →
      let a y := orderedBoundaryEnergy ω k y i-orderedBoundaryEnergy ω k y j
      let w := fieldGaps ω k r
      ∀ p : MvPolynomial {i : Config k // i≠r} ℂ[X], p≠0 →
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), ∀ d∈S \ exceptionalLags κ a w,
        p.eval₂ (Polynomial.evalRingHom (y:ℂ)) (fieldPhaseValue w (κ/a y-d) y)≠0 := by
  filter_upwards [gaussian_finite_anchored_levels,gaussian_boundary_projective_slopes] with ω hfin hreg k r i j hij κ S hS
  intro a w p hp
  let e := Fintype.equivFin (Config k)
  let E (y : ℝ) := (boundaryHermitian ω k y).eigenvalues
  let b (y : ℝ) := (e.trans (Tuple.sort (E y ∘ e.symm))).trans e.symm
  refine closing_clock_tests κ a w ?_ ?_ S hS p hp
  · exact hfin k r
  · obtain ⟨B,hB,hreg'⟩ := hreg k
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero volume)] with y hy
    obtain ⟨hi,han,_⟩ := hreg' y hy
    have hZ : (SpinExtension.lastPauli (k+2) 2).IsHermitian := by
      rw [SpinExtension.lastPauli_word]; exact finitePauliMatrix_isHermitian _
    have hin : Function.Injective (E y) := by
      intro u v huv
      apply (b y).symm.injective
      apply hi.injective
      change E y (b y ((b y).symm u))=E y (b y ((b y).symm v))
      simpa only [Equiv.apply_symm_apply] using huv
    choose f hf halg he using fun l : Config k => sorted_field_germ
      (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian hZ (boundaryHermitian ω k) hin (e l)
    have hval (l : Config k) : ∀ᶠ v : ℝ in 𝓝 0, f l v=(orderedBoundaryEnergy ω k (y+v) l:ℂ) := he l
    refine ⟨sub_ne_zero.mpr (hi.injective.ne hij),(han i).sub (han j),fun l => (han l.val).sub (han r),
      fun z => f i z-f j z,(hf i).sub (hf j),difference_algebraic (hf i) (hf j) (halg i) (halg j),?_,
      fun l z => f l.val z-f r z,fun l => (hf l.val).sub (hf r),
      fun l => difference_algebraic (hf l.val) (hf r) (halg l.val) (halg r),?_⟩
    · filter_upwards [hval i,hval j] with v hi' hj'
      simp only [a,hi',hj',Complex.ofReal_sub]
    · filter_upwards [Filter.eventually_all.mpr hval] with v hv l
      simp only [w,fieldGaps,hv,Complex.ofReal_sub]

#print axioms gaussian_closing_clock_tests
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
