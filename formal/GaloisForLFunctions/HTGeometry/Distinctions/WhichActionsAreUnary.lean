import GaloisForLFunctions.HTGeometry.Distinctions.NoExtraMovingPoints

/-!
# All tables with prescribed moving points

A collection of transformations is realizable on the given
points with only fixed references added precisely when it is
closed under composition, contains the identity and passes
the one-question closure test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

variable {F : Room X → Room X} {i j : Bool × Set X}

theorem different (x : X) (i : Bool × Set X) (k : Closed M) :
    ∃ D ∈ family M, Sum.inl x ∈ D ∧ Sum.inr i ∉ D := by
  have d : i ≠ (!i.1,Set.univ) := by
    intro h
    have t := congrArg Prod.fst h
    change i.1 = !i.1 at t
    cases e : i.1 <;> rw [e] at t <;> contradiction
  exact ⟨_,here (!i.1,Set.univ) k.1,Set.mem_univ x,fun t => d (reference.mp t)⟩

theorem separated (k : Closed M) : Separates (family M) := by
  rintro (x|i) (y|j) t
  · have e : y = x := (t _ (here (true,{x}) k.1)).mp rfl
    rw [e]
  · obtain ⟨_,m,l,n⟩ := different x j k
    exact (n ((t _ m).mp l)).elim
  · obtain ⟨_,m,l,n⟩ := different y i k
    exact (n ((t _ m).mpr l)).elim
  have e : j = i := (t _ (here i k.1)).mp rfl
  rw [e]

variable {u : X → Y} {K : Set (Set Y)} {r : Y → Y}

def copy (u : X → Y) (f : X → X) (y : Y) :=
  if h : y ∈ Set.range u then u (f h.choose) else y

theorem active (t : Function.Injective u) (f : X → X) (x : X) :
    copy u f (u x) = u (f x) := by
  have h := Set.mem_range_self (f := u) x
  rw [copy,dif_pos h,t h.choose_spec]

theorem inactive {y : Y} (h : y ∉ Set.range u) : copy u f y = y := dif_neg h

theorem copy_injective (t : Function.Injective u) : Function.Injective (copy u) := by
  intro f g e
  funext x
  exact t ((active t f x).symm.trans ((congrFun e (u x)).trans (active t g x)))

theorem copy_one (t : Function.Injective u) : copy u id = id := by
  funext y
  by_cases h : y ∈ Set.range u
  · obtain ⟨x,rfl⟩ := h
    exact active t _ _
  exact inactive h

theorem copy_comp (t : Function.Injective u) (f g : X → X) :
    copy u (f ∘ g) = copy u f ∘ copy u g := by
  funext y
  by_cases h : y ∈ Set.range u
  · obtain ⟨x,rfl⟩ := h
    rw [Function.comp_apply,active t,active t,active t]
    rfl
  rw [Function.comp_apply,inactive h,inactive h,inactive h]

def Models (u : X → Y) (K : Set (Set Y)) (M : Set (X → X)) :=
  Function.Injective u ∧ ∀ r, Within K (Set.range u) r ↔ ∃ f ∈ M, r = copy u f

theorem Models.permitted (t : Models u K M) :
    Within K (Set.range u) (copy u f) ↔ f ∈ M :=
  (t.2 _).trans ⟨fun ⟨_,p,e⟩ => copy_injective t.1 e ▸ p,fun m => ⟨_,m,rfl⟩⟩

theorem Models.closed (t : Models u K M) : Closed M := by
  refine ⟨t.permitted.mp ?_,fun f a g b => t.permitted.mp ?_⟩
  · rw [copy_one t.1]
    exact within_id _ _
  rw [copy_comp t.1]
  exact (t.permitted.mpr a).comp (t.permitted.mpr b)

theorem Models.complete (t : Models u K M) : Complete M := by
  intro f m
  apply t.permitted.mp
  apply necessary
  intro D
  obtain ⟨g,l,p⟩ := same_questions.mp m (u ⁻¹' D)
  refine ⟨_,t.permitted.mpr l,Set.ext fun y => ?_⟩
  by_cases h : y ∈ Set.range u
  · obtain ⟨x,rfl⟩ := h
    rw [Set.mem_preimage,Set.mem_preimage,active t.1,active t.1]
    exact p x
  rw [Set.mem_preimage,Set.mem_preimage,inactive h,inactive h]

theorem extension : copy (Sum.inl : X → Room X) f = extend f := by
  funext z
  cases z with
  | inl x => exact active (fun _ _ e => Sum.inl.inj e) f x
  | inr j => exact inactive (by rintro ⟨_,h⟩; contradiction)

theorem model (c : Closed M) (t : Complete M) :
    Models (Sum.inl : X → Room X) (family M) M := by
  refine ⟨fun _ _ e => Sum.inl.inj e,fun r => ?_⟩
  constructor
  · intro h
    obtain ⟨f,⟨m,rfl⟩,_⟩ := (no_more c).mp h
    exact ⟨_,t m,extension.symm⟩
  rintro ⟨f,m,rfl⟩
  rw [extension]
  exact remains (extensive m) c

theorem realizable (M : Set (X → X)) :
    (∃ K : Set (Set (Room X)), Separates K ∧ Models Sum.inl K M) ↔ Closed M ∧ Complete M :=
  ⟨fun ⟨_,_,t⟩ => ⟨t.closed,t.complete⟩,fun ⟨c,t⟩ => ⟨_,separated c,model c t⟩⟩

#print axioms separated
#print axioms active
#print axioms copy_injective
#print axioms copy_comp
#print axioms Models.permitted
#print axioms Models.closed
#print axioms Models.complete
#print axioms model
#print axioms realizable

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
