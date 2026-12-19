import GaloisForLFunctions.HTGeometry.Distinctions.TwoQuantifiers

/-!
# Quantifier order detected by the geometry of a single face

To vary A universally with a witness on B for each assignment
is to shatter A in a face. One witness on B working for the
whole variation is a parallel cube in exactly the same face.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

theorem adaptive (h : Disjoint A B) :
    S ∈ rooms (possible C B) A ↔ A ∈ shattered (face C (A ∪ B)ᶜ S) := by
  constructor
  · intro s T
    obtain ⟨U,u,k⟩ := possible_iff.mp (s (patch_out A S T))
    refine ⟨U,⟨u,?_⟩,?_⟩
    · exact fun _ i => (entry _).trans (patch_out A S T _ (fun v => i (.inl v)))
        (k _ (fun v => i (.inr v)))
    exact fun _ i => (entry _).trans (patch_in A S T _ i) (k _ (Set.disjoint_left.mp h i))
  intro t V r
  obtain ⟨U,⟨u,k⟩,m⟩ := t V
  apply possible_iff.mpr
  refine ⟨U,u,?_⟩
  intro i n
  by_cases a : i ∈ A
  · exact m i a
  exact (entry i).trans ((entry i).symm (r _ a)) (k _ (fun l => l.elim a n))

theorem uniform :
    S ∈ possible (rooms C A) B ↔ A ∈ fixedOutside (face C (A ∪ B)ᶜ S) := by
  rw [possible_iff]
  constructor
  · rintro ⟨T,t,k⟩
    refine ⟨T,fun U e => ⟨t e,?_⟩⟩
    exact fun _ i => (entry _).trans (k _ (fun v => i (.inr v))) (e _ (fun v => i (.inl v)))
  rintro ⟨T,t⟩
  have a : T ∈ rooms C A := fun _ h => (t h).1
  have b := (contains (show T ∈ rooms (face C (A ∪ B)ᶜ S) A from t)).2
  refine ⟨_,anchor a (patch_out A T S),?_⟩
  intro i n
  by_cases p : i ∈ A
  · exact patch_in _ _ _ i p
  exact (entry i).trans (b _ (fun l => l.elim p n)) (patch_out _ _ _ _ p)

theorem minmax (h : Disjoint A B) :
    possible (rooms C A) B ⊆ rooms (possible C B) A :=
  fun _ t => (adaptive h).mpr (fixed_shatters (uniform.mp t))

theorem order_at (h : Disjoint A B) :
    rooms (possible C B) A = possible (rooms C A) B ↔
    ∀ S, A ∈ shattered (face C (A ∪ B)ᶜ S) → A ∈ fixedOutside (face C (A ∪ B)ᶜ S) := by
  refine ⟨fun e _ p => uniform.mp (e.le ((adaptive h).mpr p)),fun k => ?_⟩
  exact Set.Subset.antisymm (fun _ t => uniform.mpr (k _ ((adaptive h).mp t))) (minmax h)

#print axioms adaptive
#print axioms uniform
#print axioms minmax
#print axioms order_at

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
