import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.PhaseFunctions
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.DistanceGraph

/-! # Finite graph equations with nonzero threshold specializations -/

open MvPolynomial
open scoped Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open PhaseBoundary.FiniteCertificates.SpectralCoordinates
noncomputable section

variable {A F I : Type*} [CommRing A] [Field F] [Algebra F ℂ]
variable (K : IntermediateField F ℂ) (z : ℝ → I → ℂ)
variable (ρ : ℝ → A →+* ℝ)

/-- Clear all phase denominators while translating the height by a fixed real error. -/
private theorem clear_height (hc : ∀ a, (fun t => (ρ t a : ℂ)) ∈ phaseFunctionRing K z)
    (c : K) (e : ℝ) (he : (c:ℂ) = e) (P : Polynomial A) :
    ∃ (Q : Polynomial (MvPolynomial I K)) (b : MvPolynomial I K), ∀ t,
      aeval (z t) b ≠ 0 ∧ ∀ y : ℝ,
        Q.eval₂ (aeval (z t)).toRingHom (y:ℂ) =
          aeval (z t) b * ((P.eval₂ (ρ t) (y+e) : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | monomial i a =>
    obtain ⟨p,b,h⟩ := hc a
    refine ⟨Polynomial.C p * (Polynomial.X + Polynomial.C (MvPolynomial.C c))^i,b,fun t => ⟨(h t).1,?_⟩⟩
    intro y
    simp only [Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_add,Polynomial.eval₂_C,
      Polynomial.eval₂_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
      Polynomial.eval₂_monomial,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add]
    rw [show algebraMap K ℂ c=(e:ℂ) from he,←(h t).2]
    ring
  | add a b ha hb =>
    obtain ⟨U,r,hr⟩ := ha
    obtain ⟨V,s,hs⟩ := hb
    refine ⟨Polynomial.C s*U + Polynomial.C r*V,r*s,fun t => ⟨?_,?_⟩⟩
    · rw [map_mul]
      exact mul_ne_zero (hr t).1 (hs t).1
    · intro y
      simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
        (hr t).2 y,(hs t).2 y,map_mul,Complex.ofReal_add]
      simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
      ring

/-- Remove pure height factors before clearing denominators. Every remaining
threshold specialization is nonzero somewhere on the orbit. The same finite
family covers every graph point away from the threshold. -/
theorem reduced_height_family (hc : ∀ a, (fun t => (ρ t a : ℂ)) ∈ phaseFunctionRing K z)
    (hfaith : ∀ a : A, a ≠ 0 → ∃ t, ρ t a ≠ 0) (a : A) (c : K) (e : ℝ)
    (ha : ∀ t, ρ t a=e) (he : (c:ℂ)=e) (d : ℝ→ℝ)
    (T : Finset (Polynomial A)) (hT : 0∉T) (hd : ∀ t, ∃ P∈T, P.eval₂ (ρ t) (d t)=0) :
    ∃ S : Finset (Polynomial (MvPolynomial I K)),
      (∀ Q∈S, ∃ u, aeval (z u) (Q.coeff 0)≠0) ∧
      ∀ t, d t≠e → ∃ Q∈S, Q.eval₂ (aeval (z t)).toRingHom ((d t-e:ℝ):ℂ)=0 := by
  classical
  let R (P : Polynomial A) := P /ₘ (Polynomial.X-Polynomial.C a)^P.rootMultiplicity a
  choose Q b hQ using fun P => clear_height K z ρ hc c e he (R P)
  refine ⟨T.image Q,?_,?_⟩
  · intro q hq
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨u,hu⟩ := hfaith _ (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero a
      (show P≠0 from fun h => hT (h ▸ hP)))
    have hspec : (R P).eval₂ (ρ u) e = ρ u ((R P).eval a) := by
      rw [←ha u,Polynomial.eval₂_at_apply]
    have h := (hQ P u).2 0
    rw [Complex.ofReal_zero,Polynomial.eval₂_at_zero,zero_add,hspec] at h
    exact ⟨u,fun hz => (mul_ne_zero (hQ P u).1 (Complex.ofReal_ne_zero.mpr hu)) (h.symm.trans hz)⟩
  · intro t ht
    obtain ⟨P,hP,hzero⟩ := hd t
    have hprod := congrArg (Polynomial.eval₂RingHom (ρ t) (d t))
      (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P a)
    change ((Polynomial.X-Polynomial.C a)^P.rootMultiplicity a * R P).eval₂ (ρ t) (d t)=_ at hprod
    rw [Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_X,
      Polynomial.eval₂_C,ha] at hprod
    have hroot := (mul_eq_zero.mp (hprod.trans hzero)).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr ht))
    refine ⟨Q P,Finset.mem_image_of_mem Q hP,?_⟩
    simpa only [sub_add_cancel,hroot,Complex.ofReal_zero,mul_zero] using (hQ P t).2 (d t-e)

end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
