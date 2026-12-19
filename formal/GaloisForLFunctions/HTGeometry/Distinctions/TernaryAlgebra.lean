import GaloisForLFunctions.HTGeometry.Distinctions.ProductFromRecovery

/-!
# The ternary test and reflection determine one another

A pair recovers exactly when distinct and fixed under
reflection. A triple recovers when a pair does or when
the third member is the nontrivial result of reflection.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

variable {f : Step B ≃ Step C} {e : Point B ≃ Point C}

theorem pair_reflect : Adequate {u,v} ↔ u ≠ v ∧ reflect u v = v := by
  refine ⟨fun k => ⟨?_,fixed_iff.mpr (.inr k)⟩,fun ⟨n,t⟩ => (fixed_iff.mp t).resolve_left n⟩
  intro e
  obtain ⟨p,m⟩ := has_endpoint u
  exact share_end m (e ▸ m) k

theorem repeat_pair : Adequate {u,u,v} ↔ Adequate {u,v} := by
  have t : ({u,u,v} : Set (Step B)) = {u,v} := by
    ext x
    exact ⟨fun h => h.elim Or.inl id,fun h => .inr h⟩
  rw [t]

theorem triple_reflect :
    Adequate {u,v,w} ↔ Adequate {u,v} ∨ Adequate {u,w} ∨ Adequate {v,w} ∨
      (reflect u v ≠ v ∧ w = reflect u v) := by
  constructor
  · intro h
    by_cases k : Adequate {u,v}
    · exact .inl k
    by_cases l : Adequate {u,w}
    · exact .inr (.inl l)
    by_cases m : Adequate {v,w}
    · exact .inr (.inr (.inl m))
    have n : ¬(u = v ∨ Adequate {u,v}) := by
      rintro (rfl|b)
      · exact l (repeat_pair.mp h)
      exact k b
    refine .inr (.inr (.inr ⟨mt fixed_iff.mp n,result_iff.mp ?_⟩))
    rw [Result,if_neg n]
    exact ⟨h,l,m⟩
  rintro (k|k|k|⟨n,t⟩)
  · apply k.mono
    rintro _ (rfl|rfl)
    · exact .inl rfl
    exact .inr (.inl rfl)
  · apply k.mono
    rintro _ (rfl|rfl)
    · exact .inl rfl
    exact .inr (.inr rfl)
  · exact k.mono fun _ b => .inr b
  have z := result_iff.mpr t
  rw [Result,if_neg (mt fixed_iff.mpr n)] at z
  exact z.1

def PreservesReflection (f : Step B ≃ Step C) :=
  ∀ u v, f (reflect u v) = reflect (f u) (f v)

theorem Triples.pair (h : Triples f) (u v : Step B) :
    Adequate {f u,f v} ↔ Adequate {u,v} := by
  rw [← repeat_pair,← repeat_pair (u := u),h]

theorem Triples.result (h : Triples f) :
    Result (f u) (f v) (f w) ↔ Result u v w := by
  simp only [Result,f.injective.eq_iff,h.pair,h _ _ _]

theorem PreservesReflection.pair (h : PreservesReflection f) (u v : Step B) :
    Adequate {f u,f v} ↔ Adequate {u,v} := by
  rw [pair_reflect,pair_reflect,← h]
  simp only [Ne,f.injective.eq_iff]

theorem ternary_algebra : Triples f ↔ PreservesReflection f := by
  refine ⟨fun h u v => result_iff.mp (h.result.mpr (result_iff.mpr rfl)),fun h u v w => ?_⟩
  rw [triple_reflect,triple_reflect,h.pair,h.pair,h.pair,← h]
  simp only [Ne,f.injective.eq_iff]

theorem algebra_iff (a : AtLeastThree (Point B)) (b : AtLeastThree (Point C)) :
    PreservesReflection f ↔ ∃! e : Point B ≃ Point C, f = transport e := by
  rw [← ternary_algebra,rigid a b]

#print axioms pair_reflect
#print axioms triple_reflect
#print axioms Triples.result
#print axioms ternary_algebra
#print axioms algebra_iff

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
