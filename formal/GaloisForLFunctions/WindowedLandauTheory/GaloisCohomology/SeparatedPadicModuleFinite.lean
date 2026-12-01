import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Module.Projective

/-! A separated p-adic module with finite reduction modulo the prime
is finitely generated. Lift generators to a precomplete free module. -/

namespace GlobalTheory

private theorem precomplete_fin_free {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (n : ℕ) : IsPrecomplete I (Fin n → R) := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  choose r hr using fun j : Fin n =>
    AdicCompletion.of_surjective I R (AdicCompletion.pi I (fun _ : Fin n => R) y j)
  let E := AdicCompletion.piEquivOfFintype I (fun _ : Fin n => R)
  refine ⟨r, E.injective ?_⟩
  simp only [E, AdicCompletion.piEquivOfFintype_apply]
  funext j
  rw [← hr j]
  exact AdicCompletion.map_of I (LinearMap.proj (R := R) (φ := fun _ : Fin n => R) j) r

theorem padicInt_module_finite_of_separated_of_finite_quotient (l : ℕ) [Fact l.Prime] (X : Type)
    [AddCommGroup X] [Module ℤ_[l] X]
    (hfin : Finite (X ⧸ LinearMap.range (LinearMap.lsmul ℤ_[l] X ((l : ℤ_[l]) ^ 1))))
    (hsep : ∀ x : X, (∀ r : ℕ, ∃ y, (l : ℤ_[l]) ^ r • y = x) → x = 0) :
    Module.Finite ℤ_[l] X := by
  let I := IsLocalRing.maximalIdeal ℤ_[l]
  have hI : I = Ideal.span {(l : ℤ_[l])} := PadicInt.maximalIdeal_eq_span_p
  letI : IsHausdorff I X := by
    refine ⟨fun x hx => hsep x fun r => ?_⟩
    have h := hx r
    rw [SModEq.zero, hI, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨y, -, hy⟩ := h
    exact ⟨y, hy⟩
  let P : Submodule ℤ_[l] X := I • ⊤
  have hP : P = LinearMap.range (LinearMap.lsmul ℤ_[l] X ((l : ℤ_[l]) ^ 1)) := by
    ext x
    change x ∈ (I • ⊤ : Submodule ℤ_[l] X) ↔ _
    rw [hI, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [LinearMap.mem_range]
  letI : Finite (X ⧸ P) := hP.symm ▸ hfin
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' ℤ_[l] (X ⧸ P)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property P.mkQ g (Submodule.mkQ_surjective _)
  letI := precomplete_fin_free I n
  exact Module.Finite.of_surjective f
    (surjective_of_mkQ_comp_surjective (I := I) (by rw [hf]; exact hg))

end GlobalTheory

#print axioms GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient
