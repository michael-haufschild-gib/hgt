import GaloisForLFunctions.HTGeometry.Distinctions.MixingDefaults

/-!
# Recovering a random erasure from one output

Preservation of a point input concentrates all outputs over
the retained record. Locality fixes the exterior distribution.
These two statements determine the full column of the matrix.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [CommRing R] {w v μ ν : Set I → R}
  {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem mix_positive (t : Positive μ) (a : Positive w) (A : Set I) :
    Positive (mix μ A w) :=
  fun T => Finset.sum_nonneg fun o _ => mul_nonneg (t o) (a.send (patch A o) T)

omit [IsStrictOrderedRing R] in
theorem PositiveErase.exterior (a : PositiveErase C A p)
    (s : Supported C w) (t : Supported C v) (h : Positive w) (k : Positive v)
    (m : moment w ∅ = moment v ∅) : Agree (p w) (p v) Aᶜ := by
  apply a.2 Aᶜ _ _ s t h k
  intro T
  change mass w (A ∩ Aᶜ) T = mass v (A ∩ Aᶜ) T
  rw [Set.inter_compl_self,mass_empty,mass_empty,m]

theorem fixed_point_column (s : Positive w) (a : Agree w (pointMass S 1) A)
    (u : Agree w μ Aᶜ) : w = mix μ A (pointMass S 1) := by
  funext T
  rw [mix_at,mass,mass,point_total,← u T]
  by_cases t : S ∈ block entry A T
  · rw [if_pos t,mul_one]
    symm
    unfold total
    rw [Finset.sum_eq_single T]
    · rw [if_pos (show T ∈ block entry Aᶜ T from fun _ _ => (entry _).refl _)]
    · intro U _ n
      split
      · next h =>
          exact by_contra fun l => n (patch_eq (s.concentrated a l) h |>.trans
            (patch_eq (T := T) (S := S) (A := A) (fun _ p => (entry _).symm (t _ p))
              (fun _ _ => (entry _).refl _)).symm)
      rfl
    exact fun h => (h (Finset.mem_univ _)).elim
  rw [if_neg t,mul_zero]
  exact by_contra fun l => t (fun _ b => (entry _).symm (s.concentrated a l _ b))

theorem PositiveErase.row (a : PositiveErase C A p)
    (s : S ∈ C) (t : Supported C v) (k : Positive v) (m : moment v ∅ = 1) :
    p (pointMass S 1) = mix (p v) A (pointMass S 1) := by
  have d := point_supported s (1 : R)
  have b := point_positive S (zero_le_one (α := R))
  have u := a.1 _ d b
  exact fixed_point_column u.2.1 u.2.2 (a.exterior d t b k ((point_empty _ _).trans m.symm))

theorem PositiveErase.noise (a : PositiveErase C A p) (s : S ∈ C) :
    let μ := p (pointMass S 1)
    Positive μ ∧ moment μ ∅ = 1 ∧ ∀ o, μ o ≠ 0 → Allowed C A o := by
  have d := a.1 _ (point_supported s 1) (point_positive S zero_le_one)
  exact ⟨d.2.1,(d.2.2.sample (Set.empty_subset _)).trans (point_empty _ _),
    fun _ k => a.default s zero_le_one k⟩

#print axioms mix_positive
#print axioms PositiveErase.exterior
#print axioms fixed_point_column
#print axioms PositiveErase.row
#print axioms PositiveErase.noise

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
