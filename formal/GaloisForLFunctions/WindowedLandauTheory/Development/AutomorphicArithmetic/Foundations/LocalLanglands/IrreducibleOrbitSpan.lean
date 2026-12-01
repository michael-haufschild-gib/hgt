import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! The orbit of a nonzero vector spans a simple representation. -/

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem orbit_span_eq_top {G : Type*} [Group G]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] {v : V} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun g => ρ g v)
  let U : Subrepresentation ρ := ⟨S, fun g {w} hw => by
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hw
    · rintro _ ⟨g', rfl⟩
      exact Submodule.subset_span ⟨g * g', by change ρ (g * g') v = ρ g (ρ g' v); rw [map_mul, Module.End.mul_apply]⟩
    · intro a b _ _ ha hb
      rw [map_add]
      exact S.add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact S.smul_mem c ha⟩
  have hU : U ≠ ⊥ := fun h => hv (by
    have hmem : v ∈ U := Submodule.subset_span ⟨1, by change ρ 1 v = v; rw [map_one, Module.End.one_apply]⟩
    rwa [h] at hmem)
  exact congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top U).resolve_left hU)

end Representation

#print axioms Representation.orbit_span_eq_top
