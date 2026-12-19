import GaloisForLFunctions.HTGeometry.Distinctions.ExperimentSymmetry
import GaloisForLFunctions.HTGeometry.Distinctions.AdditiveMaps

/-!
# The extra information in retaining the least changes

A nonzero change is elementary if and only if its visibility is
determined by least changes alone. Hence merely retaining which
experiments agree on their least changes marks exactly the
two-place directions inside the space of all changes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

variable (h : Completes C) (a : C.Nonempty) (b : Completes B) (u : B.Nonempty)
  (f : FamilyOrder C ≃o FamilyOrder B)

def Respects (f : FamilyOrder C ≃o FamilyOrder B) :=
  ∀ x y, least x.val = least y.val ↔ least (f x).val = least (f y).val

def Local (C : Set (Set I)) (d : Change I) :=
  ∀ x y : FamilyOrder C, least x.val = least y.val → (d.val ∈ x.val ↔ d.val ∈ y.val)

def ShortPreserving (e : Change I ≃+ Change J) :=
  ∀ x, x.val.ncard = 2 ↔ (e x).val.ncard = 2

theorem least_iff (h : Completes C) (a : C.Nonempty) (m : M ∈ Catalog C) :
    D ∈ least M ↔ D.ncard = 2 ∧ D ∈ M := by
  obtain ⟨K,k,_,rfl⟩ := (classification h a).mp m
  constructor
  · intro p
    refine ⟨?_,p.1⟩
    rw [least_eq k] at p
    obtain ⟨i,j,n,rfl⟩ := edges_iff.mp p
    exact Set.ncard_pair (by rintro rfl; exact n ((partition K).refl _))
  rintro ⟨g,t⟩
  obtain ⟨i,j,n,rfl⟩ := Set.ncard_eq_two.mp g
  rw [least_eq k]
  exact edge.mpr (fun e => t.2 (by rw [← Maps.singleton_sum n]; exact (partition_iff k _ _).mp e))

include h a in
theorem local_iff (d : Change I) : Local C d ↔ d = 0 ∨ d.val.ncard = 2 := by
  constructor
  · intro l
    by_cases t : d.val.ncard = 2
    · exact .inr t
    left
    have w : least (zone d.val) = least (zone ∅) := by
      ext T
      rw [least_iff h a (place h a d.property),least_iff h a (place h a (evenLinear _).1)]
      by_cases g : T.ncard = 2
      · have n : T ≠ d.val := fun p => t (p ▸ g)
        simp only [zone,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,n,or_self,or_false]
      exact iff_of_false (fun e => g e.1) (fun e => g e.1)
    have k := l (atChange h a d) (atChange h a 0) w
    apply Subtype.ext
    change d.val = ∅
    by_contra n
    have v : d.val ∈ zone ∅ := ⟨d.property,by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,n,or_self,not_false_eq_true]⟩
    exact (k.mpr v).2 (.inr rfl)
  rintro (rfl|t) x y e
  · exact iff_of_false (in_bounds h a x.property).2 (in_bounds h a y.property).2
  have w := Set.ext_iff.mp e d.val
  rwa [least_iff h a x.property,least_iff h a y.property,and_iff_right t,and_iff_right t] at w

theorem respects_local (k : Respects f) (d : Change I) :
    Local C d ↔ Local B (induced h a b u f d) := by
  constructor
  · intro r y z
    obtain ⟨x,rfl⟩ := f.surjective y
    obtain ⟨w,rfl⟩ := f.surjective z
    intro e
    rw [action,action]
    exact r _ _ ((k _ _).mpr e)
  intro t x y e
  rw [← action h a b u f x,← action h a b u f y]
  exact t _ _ ((k x y).mp e)

theorem elementary_nonzero {d : Change I} (t : d.val.ncard = 2) : d ≠ 0 := by
  rintro rfl
  change (∅ : Set I).ncard = 2 at t
  rw [Set.ncard_empty] at t
  cases t

theorem least_action (k : ShortPreserving (induced h a b u f))
    (x : FamilyOrder C) (d : Change I) :
    (induced h a b u f d).val ∈ least (f x).val ↔ d.val ∈ least x.val := by
  rw [least_iff h a x.property,least_iff b u (f x).property,action,k d]

theorem least_le_iff (k : ShortPreserving (induced h a b u f))
    (x y : FamilyOrder C) :
    least (f x).val ⊆ least (f y).val ↔ least x.val ⊆ least y.val := by
  constructor
  · intro t D m
    let d : Change I := ⟨D,(in_bounds h a x.property).1 m.1⟩
    exact (least_action h a b u f k y d).mp (t ((least_action h a b u f k x d).mpr m))
  intro t D m
  obtain ⟨d,w⟩ := (induced h a b u f).surjective ⟨D,(in_bounds b u (f x).property).1 m.1⟩
  have e : (induced h a b u f d).val = D := congrArg Subtype.val w
  rw [← e,least_action h a b u f k] at m ⊢
  exact t m

theorem respects_iff : Respects f ↔ ShortPreserving (induced h a b u f) := by
  constructor
  · intro k d
    have p := respects_local h a b u f k d
    rw [local_iff h a,local_iff b u] at p
    have i : induced h a b u f d = 0 ↔ d = 0 := by
      rw [← map_zero (induced h a b u f), (induced h a b u f).injective.eq_iff]
    rw [i] at p
    exact ⟨fun t => (p.mp (.inr t)).resolve_left (elementary_nonzero t),
      fun t => (p.mpr (.inr t)).resolve_left (mt i.mpr (elementary_nonzero t))⟩
  intro k x y
  have l := least_le_iff h a b u f k x y
  have r := least_le_iff h a b u f k y x
  exact ⟨fun e => Set.Subset.antisymm (l.mpr e.le) (r.mpr e.ge),
    fun e => Set.Subset.antisymm (l.mp e.le) (r.mp e.ge)⟩

#print axioms least_iff
#print axioms local_iff
#print axioms respects_local
#print axioms least_action
#print axioms least_le_iff
#print axioms respects_iff

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
