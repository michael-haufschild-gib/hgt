import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.CharacterPolynomials
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.HorizontalZeros
import Mathlib.Algebra.Polynomial.Taylor

/-! # Polynomial phase tests over a null set of positive dates -/

open Polynomial Set Filter MeasureTheory Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
noncomputable section

/-- Polynomial coefficients in the absolute field coordinate become Taylor
translates when the algebraic eigenvalue germ is centered at a regular field. -/
theorem translated_phase_escape {J : Type*} [Fintype J] (g : J→ℂ→ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) 0)
    (ha : ∀ i, IsAlgebraic (RatFunc ℂ) (ofMero (g i) (hg i).meromorphicAt))
    (hd : ∀ m : J→ℤ, m≠0 → ∀ c : ℂ, ¬((fun z => ∑ i, (m i:ℂ)*g i z) =ᶠ[𝓝[≠] 0] fun _ => c))
    (p : MvPolynomial J ℂ[X]) (hp : p≠0) (y : ℝ) :
    ∃ᶠ v : ℝ in 𝓝 0, p.eval₂ (Polynomial.evalRingHom ((y+v:ℝ):ℂ)) (fun i => Complex.exp (g i v))≠0 := by
  let τ := (Polynomial.taylorAlgHom (y:ℂ)).toRingHom
  have hτ : Function.Injective τ := Polynomial.taylor_injective _
  have hmap : p.map τ≠0 := (MvPolynomial.map_injective τ hτ).ne hp |>.trans_eq (map_zero _)
  apply (phase_polynomial_escape g hg ha hd (p.map τ) hmap).mono
  intro v hv
  have he : (Polynomial.evalRingHom (v:ℂ)).comp τ=Polynomial.evalRingHom ((y+v:ℝ):ℂ) := by
    apply RingHom.ext
    intro q
    change (Polynomial.taylor (y:ℂ) q).eval (v:ℂ)=q.eval ((y+v:ℝ):ℂ)
    rw [Polynomial.taylor_eval,Complex.ofReal_add,add_comm]
  rwa [MvPolynomial.eval₂_map,he] at hv

/-- A complex analytic test which is nontrivial in the field at every
candidate zero over a null date set eliminates only a null set of fields.
The field derivative may vanish to any finite order. -/
theorem complex_test_null_dates (f : ℝ×ℝ→ℂ) (S : Set ℝ) (hS : volume S=0) :
    volume (Prod.snd '' {p : ℝ×ℝ | p.1∈S ∧ AnalyticAt ℝ f p ∧ f p=0 ∧
      ∃ᶠ y in 𝓝 p.2, f (p.1,y)≠0})=0 := by
  let F (p : ℝ×ℝ) := Complex.normSq (f p)
  apply measure_mono_null _ (horizontal_zero_projection F S hS)
  rintro y ⟨p,⟨hp,hf,hz,hn⟩,rfl⟩
  have h₁ := (Complex.reCLM.analyticAt (f p)).comp hf
  have h₂ := (Complex.imCLM.analyticAt (f p)).comp hf
  have hF : AnalyticAt ℝ F p := (h₁.mul h₁).add (h₂.mul h₂)
  exact ⟨p,⟨hp,hF,Complex.normSq_eq_zero.mpr hz,hn.mono fun _ h => mt Complex.normSq_eq_zero.mp h⟩,rfl⟩

#print axioms translated_phase_escape
#print axioms complex_test_null_dates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
