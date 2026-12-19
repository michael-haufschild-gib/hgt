import GaloisForLFunctions.HTGeometry.Distinctions.SupportSaturation

/-!
# Recovery that is forced, optional or impossible

A common atom forbids recovery. Empty common support forces it.
Every intervening case has both outcomes with exactly the same
set of supports. Optional recovery requires an infinite family.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

variable {S T : Set (Loss B)}

theorem bad_selection (n : common S ≠ ⊥) :
    ∃ T : Set (Loss B), extent '' T = extent '' S ∧ ¬Recovers T := by
  by_cases h : Recovers S
  · obtain ⟨x,k,l⟩ := contains n
    have a : Wide x := ⟨k,fun t => no_common_atom h x t l⟩
    obtain ⟨y,z,b,c,d,e⟩ := divisible.mp a
    have m : y < x := lt_of_le_of_ne (le_sup_left.trans e.le)
      (fun g => c (d.eq_bot_of_ge (le_sup_right.trans (e.le.trans g.ge))))
    let T : Set (Loss B) := {v | v ∈ saturation S ∧ v.must y = ⊥}
    refine ⟨T,?_,fun g => b (recovery_iff.mp g _ (fun _ w => w.2))⟩
    ext P
    constructor
    · rintro ⟨v,⟨⟨u,f,t⟩,_⟩,w⟩
      exact ⟨u,f,t.symm.trans w⟩
    rintro ⟨u,f,rfl⟩
    obtain ⟨v,w,j⟩ := discard_inside m (l.trans (common_le f)) b
    exact ⟨v,⟨⟨u,f,w⟩,j⟩,w⟩
  exact ⟨S,rfl,h⟩

theorem forced :
    (∀ T : Set (Loss B), extent '' T = extent '' S → Recovers T) ↔ common S = ⊥ := by
  refine ⟨fun h => ?_,fun n _ k => recover_zero ((same_common k).trans n)⟩
  by_contra n
  obtain ⟨T,e,k⟩ := bad_selection n
  exact k (h T e)

theorem both_outcomes (t : S.Nonempty) :
    ((∃ T : Set (Loss B), extent '' T = extent '' S ∧ Recovers T) ∧
      ∃ T : Set (Loss B), extent '' T = extent '' S ∧ ¬Recovers T) ↔
      Diffuse (common S) ∧ common S ≠ ⊥ := by
  rw [can_recover t]
  exact and_congr_right fun _ => ⟨fun ⟨T,e,h⟩ k => h (forced.mpr k _ e),bad_selection⟩

theorem invariant_iff :
    (∀ S T : Set (Loss B), extent '' T = extent '' S → (Recovers S ↔ Recovers T)) ↔
      IsAtomic B := by
  refine ⟨fun h => every_family.mp fun S => ⟨fun k => forced.mp (fun T e =>
    (h S T e).mp k),recover_zero⟩,fun _ S T e => ?_⟩
  rw [recovery_on_atoms,recovery_on_atoms,same_common e]

theorem infinite_necessary (n : common S ≠ ⊥) (e : extent '' T = extent '' S)
    (k : Recovers T) : ¬T.Finite :=
  fun h => n ((same_common e).symm.trans ((finite_recovery h).mp k))

#print axioms bad_selection
#print axioms forced
#print axioms both_outcomes
#print axioms invariant_iff
#print axioms infinite_necessary

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
