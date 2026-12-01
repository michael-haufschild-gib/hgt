import GaloisForLFunctions.HTGeometry.MonicRootDiscriminant

/-! A complex specialization of a monic polynomial admits a
labelled list of its roots, including their multiplicities. -/

noncomputable section

open Polynomial

namespace GlobalTheory.RootSumWeights

theorem exists_root_enum {F : Type} [Field F] (τ : F →+* ℂ) (n : ℕ) :
    ∃ sel : Fin n → Polynomial F → ℂ, ∀ P : Polynomial F, P.Monic → P.natDegree = n →
      (P.map τ).roots = Finset.univ.val.map (fun i => sel i P) := by
  classical
  have h (P : Polynomial F) : ∃ r : Fin n → ℂ, P.Monic → P.natDegree = n →
      (P.map τ).roots = Finset.univ.val.map r := by
    by_cases hp : P.Monic ∧ P.natDegree = n
    · obtain ⟨r, hr⟩ := GaloisForLFunctions.HTGeometry.exists_root_tuple_of_monic_splits
        (hp.1.map τ) (IsAlgClosed.splits (P.map τ)) (by rw [natDegree_map, hp.2])
      refine ⟨r, fun _ _ => ?_⟩
      rw [hr, roots_prod (fun i => X - C (r i)) Finset.univ
        (Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero (r i))]
      simp only [roots_X_sub_C, Multiset.bind_singleton]
    · exact ⟨0, fun h₁ h₂ => (hp ⟨h₁, h₂⟩).elim⟩
  choose r hr using h
  exact ⟨fun i P => r P i, hr⟩

end GlobalTheory.RootSumWeights

#print axioms GlobalTheory.RootSumWeights.exists_root_enum
