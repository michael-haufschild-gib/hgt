import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Packet
import GaloisForLFunctions.HTGeometry.AnalyticEscapeGenericityTransfer
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Elimination.DistinctLabels

/-! # Analytic tests on local enumerations of all simple roots -/

open Matrix Filter Topology MvPolynomial Metric
open scoped Matrix.Norms.Elementwise
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets
variable {n D : ℕ} {A : Pencil (Fin n) D} {x : Fin n → ℂ} {v : Fin D → ℂ}

abbrev Test (n D : ℕ) := MvPolynomial (RootVariables (Fin n) D) ℂ

def reading (q : Test n D) (u : (Fin n → ℂ) → Fin D → ℂ) (p : Fin n → ℂ) :=
  eval (assignRoots p D (u p)) q

private theorem analytic_assignment (k : ℕ) (u : (Fin n → ℂ) → Fin k → ℂ)
    (hu : ∀ i, AnalyticAt ℂ (fun p => u p i) x) (l : RootVariables (Fin n) k) :
    AnalyticAt ℂ (fun p => assignRoots p k (u p) l) x := by
  induction k with
  | zero =>
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) l).analyticAt x
  | succ k ih =>
    cases l with
    | none => exact hu 0
    | some j => exact ih (fun p i => u p i.succ) (fun i => hu i.succ) j

theorem analytic_reading (q : Test n D) (u : (Fin n → ℂ) → Fin D → ℂ)
    (hu : ∀ i, AnalyticAt ℂ (fun p => u p i) x) : AnalyticAt ℂ (reading q u) x := by
  have h := AnalyticAt.aeval_mvPolynomial (f := fun p => assignRoots p D (u p))
    (z := x) (analytic_assignment D u hu) q
  simp [MvPolynomial.aeval_def] at h
  exact h

variable [NeZero D]

/-- The chart includes complex parameters. No self-adjointness is
needed to continue a labeling through a simple point. -/
theorem root_chart (hv : packet A x v) :
    ∃ (r : ℝ) (u : (Fin n → ℂ) → Fin D → ℂ), 0 < r ∧ u x = v ∧
      (∀ p ∈ ball x r, packet A p (u p)) ∧
      (∀ i, AnalyticOnNhd ℂ (fun p => u p i) (ball x r)) := by
  have hsep := matrixCharpoly_separable_of_resultant_eval_ne_zero A x hv.resultant
  have hA : AnalyticAt ℂ (atPoint A) x := analyticAt_polynomialMatrixFamily A x
  have hex (i : Fin D) : ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f x ∧ f x = v i ∧
      ∀ᶠ p in 𝓝 x, (atPoint A p).charpoly.eval (f p) = 0 := by
    let H := atPoint A x
    have h0 : matrixCharpolyRelation (H,v i) = 0 := by
      rw [matrixCharpolyRelation,←Matrix.eval_charpoly]
      exact hv.2 i
    have hn : (fderiv ℂ (matrixCharpolyRelation (ι := Fin D)) (H,v i)) (0,1) ≠ 0 := by
      rw [matrixCharpolyRelation_partial_w]
      exact hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (hv.2 i)
    obtain ⟨g,hg,hgx,hr⟩ := parametric_holo_implicit
      (matrixCharpolyRelation_analyticAt (H,v i)) h0 hn
    refine ⟨g ∘ atPoint A,hg.comp hA,hgx,?_⟩
    filter_upwards [hA.continuousAt.tendsto.eventually hr] with p hp
    rw [Matrix.eval_charpoly]
    exact hp
  choose f hf he hr using hex
  have hi (i j) : ∀ᶠ p in 𝓝 x, f i p = f j p → i = j := by
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    have hn : f i x - f j x ≠ 0 := by
      rw [he i,he j]
      exact sub_ne_zero.mpr (hv.1.ne hij)
    exact (((hf i).continuousAt.sub (hf j).continuousAt).eventually_ne hn).mono
      fun _ hp h => (hp (sub_eq_zero.mpr h)).elim
  have hnear := (eventually_all.mpr fun i => (hf i).eventually_analyticAt.and (hr i)).and
    (eventually_all.mpr fun i => eventually_all.mpr (hi i))
  obtain ⟨r,hpos,hball⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨r,fun p i => f i p,hpos,funext he,
    fun _ hp => ⟨fun {i j} => (hball hp).2 i j,fun i => ((hball hp).1 i).2⟩,
    fun i _ hp => ((hball hp).1 i).1⟩

#print axioms root_chart
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
