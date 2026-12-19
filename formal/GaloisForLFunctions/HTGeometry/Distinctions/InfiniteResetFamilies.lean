import GaloisForLFunctions.HTGeometry.Distinctions.CompactResetChoices

/-!
# An infinite selection theorem

The closure of a finite subcollection under common refinement
is finite. If the classes in each requested observation are
finite, there is no limit obstruction. The number of states,
observations and classes can be arbitrary.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

theorem Refines.infimum (m : Refines S) (s : U.Finite) (b : U ⊆ S)
    (p : U.Nonempty) : sInf U ∈ S := by
  induction U,s using Set.Finite.induction_on with
  | empty => obtain ⟨_,h⟩ := p; exact h.elim
  | @insert K U _ _ ih =>
    by_cases h : U.Nonempty
    · rw [sInf_insert]
      exact m _ (b (Or.inl rfl)) _ (ih (fun _ l => b (.inr l)) h)
    have z : U = ∅ := Set.eq_empty_of_forall_notMem fun _ v => h ⟨_,v⟩
    subst U
    have e : insert K (∅ : Set (Setoid X)) = {K} := by ext; simp
    rw [e,sInf_singleton]
    exact b (Or.inl rfl)

theorem Refines.hull (m : Refines S) (s : U.Finite) (l : U ⊆ S) :
    ∃ V, U ⊆ V ∧ V ⊆ S ∧ V.Finite ∧ Refines V := by
  let W := {P : Set (Setoid X) | P ⊆ U ∧ P.Nonempty}
  have t : W.Finite := s.powerset.subset fun _ h => h.1
  refine ⟨sInf '' W,?_,?_,t.image _,?_⟩
  · exact fun K k => ⟨{K},⟨Set.singleton_subset_iff.mpr k,⟨_,rfl⟩⟩,sInf_singleton⟩
  · rintro _ ⟨P,⟨b,d⟩,rfl⟩
    exact m.infimum (s.subset b) (b.trans l) d
  rintro _ ⟨P,⟨b,x,r⟩,rfl⟩ _ ⟨Q,⟨d,_⟩,rfl⟩
  exact ⟨P ∪ Q,⟨Set.union_subset b d,⟨x,.inl r⟩⟩,sInf_union⟩

theorem finite_tests (m : Refines S) (k : ∀ K ∈ S, Splits H K)
    (l : U ⊆ S) (s : U.Finite) : ∃ F, Family H U F := by
  obtain ⟨V,b,d,t,r⟩ := m.hull s l
  obtain ⟨F,p⟩ := (simultaneous t r).mpr (fun _ h => k _ (d h))
  exact ⟨F,fun _ x => p.1 _ (b x),fun _ x _ y => p.2 _ (b x) _ (b y)⟩

theorem finite_classes (m : Refines S) (s : ∀ K ∈ S, ∀ x, {y | K y x}.Finite) :
    (∃ F, Family H S F) ↔ ∀ K ∈ S, Splits H K := by
  refine ⟨fun ⟨_,p⟩ _ h => ⟨_,p.1 _ h⟩,fun k => tight_iff.mpr ?_⟩
  refine ⟨fun K x => {y | K y x},s,fun _ b d => ?_⟩
  obtain ⟨F,p⟩ := finite_tests m k b d
  exact ⟨F,p,fun _ a x => (p.1 _ a).agrees x⟩

#print axioms Refines.infimum
#print axioms Refines.hull
#print axioms finite_tests
#print axioms finite_classes

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
