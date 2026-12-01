import Mathlib

/-! Surjections from free modules record generator bounds. -/

namespace UpperTheory.V.Tower

def GenLE (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∃ π : (Fin n → R) →ₗ[R] M, Function.Surjective π

theorem GenLE.finite {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (h : GenLE R M n) : Module.Finite R M := by
  obtain ⟨π, hπ⟩ := h
  exact Module.Finite.of_surjective π hπ

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.GenLE.finite
