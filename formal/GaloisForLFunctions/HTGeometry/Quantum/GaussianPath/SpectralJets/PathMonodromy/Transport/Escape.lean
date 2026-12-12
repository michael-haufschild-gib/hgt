import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Connector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Germ
import GaloisForLFunctions.HTGeometry.FiniteAnalyticEscape
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.RealWitness

/-! # Gaussian transfer of an arbitrary labeled polynomial witness -/

open MvPolynomial Filter Metric MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets
variable {n D : ℕ} [NeZero D] {A : Pencil (Fin n) D}
  {x y : Fin n → ℂ} {v w : Fin D → ℂ}

def symmetric (A : Pencil (Fin n) D) : Prop :=
  ∃ x v, packet A x v ∧ fullLoops A x v

/-- One nonzero value gives a complex specialization escaping the test
for every labeling at once. Vanishing on any one germ at the common
base would continue to the chosen witness. -/
theorem escape (ha : symmetric A) (hw : packet A y w) (q : Test n D)
    (hne : eval (assignRoots y D w) q ≠ 0) :
    ∃ z, eval z (eliminateLabels A q) ≠ 0 := by
  obtain ⟨x,v,hv,hl⟩ := ha
  obtain ⟨r,u,hr,hu,hs,han⟩ := root_chart hv
  let F (σ : Equiv.Perm (Fin D)) (p) := u p ∘ σ
  let f (σ) := reading q (F σ)
  have hsp (σ) (p) (hp : p ∈ ball x r) : packet A p (F σ p) := (hs _ hp).relabel σ
  have hap (σ) (i) : AnalyticOnNhd ℂ (fun p => F σ p i) (ball x r) := han (σ i)
  have he (σ) : ∃ p ∈ ball x r, f σ p ≠ 0 := by
    by_contra h
    push Not at h
    have hg := (vanishes_iff q (hsp σ) (hap σ) (mem_ball_self hr)).mpr h
    have h₀ : F σ x = v ∘ σ := congrArg (fun w => w ∘ σ) hu
    rw [h₀] at hg
    obtain ⟨L⟩ := reach_all hv hw hl σ
    exact hne ((transport q L).mp hg).value
  have hf (σ) : AnalyticOnNhd ℂ (f σ) (ball x r) :=
    fun _ hp => analytic_reading q _ (fun i => hap σ i _ hp)
  obtain ⟨z,hz,ht⟩ := exists_forall_neZero_of_finite_analyticOnNhd_complex_local
    f _ isOpen_ball (convex_ball x r).isPreconnected ⟨x,mem_ball_self hr⟩ hf he
  refine ⟨z,fun h => ?_⟩
  obtain ⟨σ,hσ⟩ := (eval_eliminateLabels_eq_zero_iff A z _ (hs z hz).1 (hs z hz).trace q).mp h
  exact ht σ hσ

/-- One labeling at one simple point suffices for all labelings on
almost every real Gaussian parameter vector. -/
theorem gaussian_transfer (ha : symmetric A) (hw : packet A y w) (q : Test n D)
    (hne : eval (assignRoots y D w) q ≠ 0) :
    ∀ᵐ p ∂centredProductGaussian (Fin n) 1, ∀ u, packet A (fun i => (p i : ℂ)) u →
      eval (assignRoots (fun i => (p i : ℂ)) D u) q ≠ 0 := by
  obtain ⟨z,hz⟩ := escape ha hw q hne
  obtain ⟨a,ha'⟩ := exists_real_eval_ne_zero_of_complex (eliminateLabels A q) (z := z) hz
  filter_upwards [gaussian_ae_of_real_witness (RingHom.id ℂ) (eliminateLabels A q)
    (v := 1) one_ne_zero ⟨a,ha'⟩] with p hp u hu he
  apply hp
  exact (eval_eliminateLabels_eq_zero_iff A _ _ hu.1 hu.trace q).mpr ⟨1,he⟩

#print axioms gaussian_transfer
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
