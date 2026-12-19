import GaloisForLFunctions.HTGeometry.Distinctions.ReplacingTheLanguage

/-!
# Which sets of supports admit recovery?

Allow every possible labelling of a nonempty set of supports.
Recovery is possible precisely when they have no atom in common.
The number of languages at a given support is unrestricted.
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

theorem salvage (u : Loss B) (n : x ≠ ⊥) (k : Diffuse (principal x)) :
    ∃ v : Loss B, extent v = extent u ∧ ∃ y : B, y ≠ ⊥ ∧ y ≤ x ∧ v.Keeps y := by
  have g : Wide x := ⟨n,fun a => k x a le_rfl⟩
  obtain ⟨y,z,b,c,d,e⟩ := divisible.mp g
  have l := le_sup_left.trans e.le
  have m := le_sup_right.trans e.le
  by_cases t : principal x ≤ extent u
  · have p : Wide y := ⟨b,fun h => k _ h (principal_le_principal.mpr l)⟩
    have q : Wide z := ⟨c,fun h => k _ h (principal_le_principal.mpr m)⟩
    have w := l.trans (u.above _)
    have f := full_split w p (q.up (le_inf (m.trans (u.above _)) d.le_compl_left))
    obtain ⟨v,j,r⟩ := replace_inside (u.keeps_may _) (within_may t) f
    exact ⟨v,j,y,b,l,(r y w).mpr (retain_keeps _ _)⟩
  exact ⟨u,rfl,_,mt (fun h => erased_below (u := u) h) t,u.below x,u.keeps_must x⟩

def saturation (S : Set (Loss B)) := {v : Loss B | ∃ u ∈ S, extent v = extent u}

theorem same_extents : extent '' saturation S = extent '' S := by
  ext P
  exact ⟨fun ⟨v,⟨u,k,t⟩,h⟩ => ⟨u,k,t.symm.trans h⟩,fun ⟨u,k,t⟩ =>
    ⟨u,⟨u,k,rfl⟩,t⟩⟩

theorem depends (h : extent '' T ⊆ extent '' S) : common S ≤ common T := by
  apply below_common.mpr
  intro u a
  obtain ⟨v,k,t⟩ := h ⟨u,a,rfl⟩
  exact (common_le k).trans t.le

theorem same_common (h : extent '' T = extent '' S) : common T = common S :=
  le_antisymm (depends h.ge) (depends h.le)

theorem attainable (t : S.Nonempty) (b : Diffuse (common S)) : Recovers (saturation S) := by
  intro x n
  by_cases k : Diffuse (principal x)
  · obtain ⟨u,g⟩ := t
    obtain ⟨v,j,h⟩ := salvage u n k
    exact ⟨v,⟨u,g,j⟩,h⟩
  by_contra h
  apply k
  intro y a l
  obtain ⟨u,g,j⟩ := diffuse_iff.mp b y a
  exact h ⟨u,⟨u,g,rfl⟩,y,a.1,principal_le_principal.mp l,j⟩

theorem can_recover (t : S.Nonempty) :
    (∃ T : Set (Loss B), extent '' T = extent '' S ∧ Recovers T) ↔ Diffuse (common S) := by
  refine ⟨?_,fun b => ⟨_,same_extents,attainable t b⟩⟩
  rintro ⟨T,e,h⟩
  rw [← same_common e]
  exact no_common_atom h

#print axioms salvage
#print axioms same_extents
#print axioms same_common
#print axioms attainable
#print axioms can_recover

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
