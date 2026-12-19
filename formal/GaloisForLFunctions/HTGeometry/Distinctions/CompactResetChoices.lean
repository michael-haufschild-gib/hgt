import GaloisForLFunctions.HTGeometry.Distinctions.LimitsOfResets

/-!
# An exact compactness criterion with no bound on states

Global simultaneous selection is equivalent to finite selection
with finite sets of possible outputs at each input and kernel.
The sets must be fixed across all finite subproblems. They can
be taken to be entire classes when those are finite.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

open Filter

def FiniteChoices (H S : Set (Setoid X)) (B : Setoid X → X → Set X) :=
  ∀ U ⊆ S, U.Finite → ∃ F, Family H U F ∧ ∀ K ∈ U, ∀ x, F K x ∈ B K x

theorem compact_choice {B : Setoid X → X → Set X}
    (b : ∀ K ∈ S, ∀ x, (B K x).Finite) (c : FiniteChoices H S B) :
    ∃ F, Family H S F ∧ ∀ K ∈ S, ∀ x, F K x ∈ B K x := by
  let D := Finset (Setoid X)
  choose G a e using fun T : D => c (S ∩ ↑T) Set.inter_subset_left
    (T.finite_toSet.inter_of_right S)
  let u := Ultrafilter.of (atTop : Filter D)
  have n (K : Setoid X) : ∀ᶠ T in u.toFilter, K ∈ T :=
    ((eventually_ge_atTop ({K} : D)).filter_mono (Ultrafilter.of_le _)).mono
      (fun _ m => m (Finset.mem_singleton_self _))
  have value (K : Setoid X) (x : X) : ∃ y, K ∈ S → y ∈ B K x ∧
      ∀ᶠ T in u.toFilter, G T K x = y := by
    by_cases k : K ∈ S
    · obtain ⟨y,t,r⟩ := eventually_one (b K k x) (fun T => G T K x)
        ((n K).mono fun T m => e T K ⟨k,m⟩ x)
      exact ⟨_,fun _ => ⟨t,r⟩⟩
    exact ⟨x,fun h => (k h).elim⟩
  choose F p using value
  have t (K) (k : K ∈ S) : Tracks u (fun T => G T K) (F K) := fun x => (p K x k).2
  refine ⟨F,⟨fun K k => ?_,fun K k L l => ?_⟩,fun K k x => (p K x k).1⟩
  · exact (t K k).lift ((n K).mono fun T m => (a T).1 _ ⟨k,m⟩)
  exact (t K k).commute (t L l) (((n K).and (n L)).mono fun T m =>
    (a T).2 _ ⟨k,m.1⟩ _ ⟨l,m.2⟩)

theorem tight_iff : (∃ F, Family H S F) ↔
    ∃ B, (∀ K ∈ S, ∀ x, (B K x : Set X).Finite) ∧ FiniteChoices H S B := by
  constructor
  · rintro ⟨F,t⟩
    exact ⟨fun K x => {F K x},fun _ _ _ => Set.finite_singleton _,fun _ l _ =>
      ⟨F,⟨fun _ m => t.1 _ (l m),fun _ m _ n => t.2 _ (l m) _ (l n)⟩,fun _ _ _ => rfl⟩⟩
  rintro ⟨_,b,c⟩
  obtain ⟨F,p,_⟩ := compact_choice b c
  exact ⟨F,p⟩

#print axioms compact_choice
#print axioms tight_iff

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
