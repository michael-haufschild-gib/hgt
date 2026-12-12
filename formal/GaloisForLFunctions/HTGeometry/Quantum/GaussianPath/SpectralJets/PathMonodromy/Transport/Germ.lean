import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Chart
import Mathlib.Topology.LocallyConstant.Basic

/-! # Continuation of polynomial identities in labeled roots -/

open Filter Topology Metric unitInterval
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {n D : ℕ} {A : Pencil (Fin n) D} {x y : Fin n → ℂ} {v w : Fin D → ℂ}

/-- Vanishing on a germ of a given simple enumeration. -/
def vanishes (A : Pencil (Fin n) D) (q : Test n D) (x : Fin n → ℂ) (v : Fin D → ℂ) : Prop :=
  ∃ f : (Fin n → ℂ) → Fin D → ℂ, f x = v ∧
    (∀ i, ContinuousAt (fun p => f p i) x) ∧ (∀ᶠ p in 𝓝 x, packet A p (f p)) ∧
    reading q f =ᶠ[𝓝 x] 0

theorem vanishes.value {q : Test n D} (h : vanishes A q x v) :
    MvPolynomial.eval (SpectralJets.assignRoots x D v) q = 0 := by
  obtain ⟨f,rfl,_,_,hf⟩ := h
  exact hf.self_of_nhds

/-- On a connected chart the germ vanishes at any point precisely
when the same labeling has zero reading throughout the chart. -/
theorem vanishes_iff (q : Test n D) {r : ℝ} {f : (Fin n → ℂ) → Fin D → ℂ}
    (hf : ∀ p ∈ ball x r, packet A p (f p))
    (ha : ∀ i, AnalyticOnNhd ℂ (fun p => f p i) (ball x r)) (hy : y ∈ ball x r) :
    vanishes A q y (f y) ↔ ∀ z ∈ ball x r, reading q f z = 0 := by
  have hm := isOpen_ball.mem_nhds hy
  have hcf (i) := (ha i y hy).continuousAt
  have hnf : ∀ᶠ p in 𝓝 y, packet A p (f p) := Filter.mem_of_superset hm fun _ h => hf _ h
  constructor
  · rintro ⟨g,hg,hc,hr,hq⟩
    have h0 : reading q f =ᶠ[𝓝 y] 0 := by
      filter_upwards [match_near hr hnf hc hcf hg,hq] with p he h
      simpa only [reading,he] using h
    have hA : AnalyticOnNhd ℂ (reading q f) (ball x r) :=
      fun p hp => analytic_reading q f (fun i => ha i p hp)
    exact fun _ hz => hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball x r).isPreconnected hy h0 hz
  · intro h
    exact ⟨f,rfl,hcf,hnf,Filter.mem_of_superset hm fun p hp => h p hp⟩

variable [NeZero D]

/-- Even though the parameter path may be only continuous, zero germs
are transported by uniqueness on overlapping complex root charts. -/
theorem transport (q : Test n D) (L : LabeledPolynomialMatrixPath A x y v w) :
    vanishes A q x v ↔ vanishes A q y w := by
  let p := fun s : I => L.parameterPath s
  let f := fun s : I => fun i => L.rootPath i s
  let b := fun s : I => vanishes A q (p s) (f s)
  have hf (s) : packet A (p s) (f s) := ⟨L.root_injective s,fun i => L.root_is i s⟩
  have hc : IsLocallyConstant b := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨r,u,hr,hu,hs,ha⟩ := root_chart (hf t)
    have ht : p t ∈ ball (p t) r := mem_ball_self hr
    have hm : ∀ᶠ s in 𝓝 t, p s ∈ ball (p t) r :=
      L.parameterPath.continuous.continuousAt (isOpen_ball.mem_nhds ht)
    have he : f =ᶠ[𝓝 t] u ∘ p := match_near (p := p) (Filter.Eventually.of_forall hf)
      (hm.mono fun _ h => hs _ h) (fun i => (L.rootPath i).continuous.continuousAt)
      (fun i => (ha i _ ht).continuousAt.comp L.parameterPath.continuous.continuousAt) hu.symm
    filter_upwards [hm,he] with s h h'
    change vanishes A q (p s) (f s) = vanishes A q (p t) (f t)
    rw [h',Function.comp_apply,←hu]
    exact propext ((vanishes_iff q hs ha h).trans (vanishes_iff q hs ha ht).symm)
  have he := hc.apply_eq_of_preconnectedSpace 0 1
  simpa only [b,p,f,Path.source,Path.target] using Iff.of_eq he

#print axioms transport
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
