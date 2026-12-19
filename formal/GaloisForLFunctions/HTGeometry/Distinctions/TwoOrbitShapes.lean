import GaloisForLFunctions.HTGeometry.Distinctions.EmergentExchange

/-!
# Full and antipodally identified cubes at the first failure

There are only two possible orbits. In one every subset of
directions leads to a different point. In the other exactly
complementary subsets give the same point. Both occur, and
each orbit of the second kind admits coordinates omitting
any one direction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

theorem zero_difference : toggle D E = ∅ ↔ D = E :=
  ⟨fun e => by rw [← return_diff D E,e,zero_toggle],fun e => by rw [e,toggle_same]⟩

theorem as_part (a : A.Finite) (d : D ⊆ A) : D ∈ parts A := ⟨a.subset d,d⟩

theorem orbit_image (a : A.Finite) (F : I → X → X) (x : X) :
    orbit F A x = (fun D => move F D x) '' 𝒫 A :=
  Set.ext fun _ => ⟨fun ⟨D,k,e⟩ => ⟨D,k.2,e⟩,fun ⟨D,d,e⟩ => ⟨D,as_part a d,e⟩⟩

theorem orbit_finite (a : A.Finite) (F : I → X → X) (x : X) : (orbit F A x).Finite := by
  rw [orbit_image a]
  exact a.powerset.image _

theorem orbit_disjoint (h : CommutingInvolutions F A) (n : region F A x ≠ region F A y) :
    Disjoint (orbit F A x) (orbit F A y) := Set.disjoint_left.mpr fun _ s t =>
  n ((h.same_region.mp s).symm.trans (h.same_region.mp t))

theorem stable_along (h : CommutingInvolutions F A) (l : y ∈ orbit F A x) :
    stabilizer F A x = stabilizer F A y := by
  have f (x y : X) (u : y ∈ orbit F A x) : stabilizer F A x ⊆ stabilizer F A y := by
    obtain ⟨E,e,rfl⟩ := u
    rintro D ⟨d,p⟩
    exact ⟨d,(h.commute d e x).trans (congrArg (move F E) p)⟩
  exact Set.Subset.antisymm (f _ _ l) (f _ _ (h.same_region.mpr (h.same_region.mp l).symm))

namespace Obstruction

theorem orbit_law (k : Obstruction F A) (h : CommutingInvolutions F A)
    (d : D ⊆ A) (e : E ⊆ A) (x : X) : move F D x = move F E x ↔
      D = E ∨ toggle D E = A ∧ move F A x = x := by
  rw [h.equal (as_part k.finite d) (as_part k.finite e)]
  constructor
  · rintro ⟨p,q⟩
    rcases k.exact_loop h p q with v|v
    · exact Or.inl (zero_difference.mp v)
    exact Or.inr ⟨v,by rw [← v]; exact q⟩
  rintro (rfl|⟨v,q⟩)
  · rw [toggle_same]; exact (h.stabilizer_linear _).1
  rw [v]
  exact ⟨whole k.finite,q⟩

theorem full_size (k : Obstruction F A) (h : CommutingInvolutions F A) (n : move F A x ≠ x) :
    (orbit F A x).ncard = 2 ^ A.ncard := by
  have e : Set.InjOn (fun D => move F D x) (𝒫 A) :=
    fun _ d _ t l => ((k.orbit_law h d t x).mp l).resolve_right (fun u => n u.2)
  rw [orbit_image k.finite,e.ncard_image,Set.ncard_powerset _ k.finite]

theorem folded_image (k : Obstruction F A) (h : CommutingInvolutions F A)
    (a : i ∈ A) (n : move F A x = x) :
    orbit F A x = (fun D => move F D x) '' 𝒫 (A \ {i}) := by
  ext y
  constructor
  · rintro ⟨D,d,rfl⟩
    by_cases b : i ∈ D
    · have p := (parts_linear A).2 d (whole k.finite)
      have l : toggle D A ⊆ A \ {i} := by
        rintro j t
        refine ⟨p.2 t,?_⟩
        rintro rfl
        exact t (iff_of_true b a)
      exact ⟨_,l,by dsimp only; rw [h.combine d (whole k.finite),Function.comp_apply,n]⟩
    exact ⟨D,fun j l => ⟨d.2 l,fun e => b ((show j = i from e) ▸ l)⟩,rfl⟩
  rintro ⟨D,d,rfl⟩
  exact ⟨D,as_part k.finite (fun _ t => (d t).1),rfl⟩

theorem folded_size (k : Obstruction F A) (h : CommutingInvolutions F A) (n : move F A x = x) :
    (orbit F A x).ncard = 2 ^ (A.ncard - 1) := by
  obtain ⟨i,a⟩ := k.nonempty
  have e : Set.InjOn (fun D => move F D x) (𝒫 (A \ {i})) := by
    intro S s T t l
    apply ((k.orbit_law h (show S ⊆ A from fun _ u => (s u).1)
      (show T ⊆ A from fun _ u => (t u).1) x).mp l).resolve_right
    intro m
    exact (m.1.ge a) (iff_of_false (fun u => (s u).2 rfl) (fun u => (t u).2 rfl))
  rw [k.folded_image h a n,e.ncard_image,
    Set.ncard_powerset _ (k.finite.subset (fun _ t => t.1)),Set.ncard_sdiff_singleton_of_mem a]

theorem size_bound [Finite X] (k : Obstruction F A) (h : CommutingInvolutions F A) :
    2 ^ A.ncard + 2 ^ (A.ncard - 1) ≤ Nat.card X := by
  obtain ⟨x,y,p,q⟩ := k.partial_product h
  have l : region F A y ≠ region F A x := by
    intro e
    have u : A ∈ stabilizer F A y :=
      (stable_along h (h.same_region.mpr e)).le ⟨whole k.finite,p⟩
    exact q u.2
  rw [← k.full_size h q,← k.folded_size h p,← Set.ncard_union_eq (orbit_disjoint h l)]
  exact Set.ncard_le_card _

end Obstruction

#print axioms orbit_image
#print axioms stable_along
#print axioms Obstruction.orbit_law
#print axioms Obstruction.full_size
#print axioms Obstruction.folded_image
#print axioms Obstruction.folded_size
#print axioms Obstruction.size_bound

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
