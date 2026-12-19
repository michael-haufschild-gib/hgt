import GaloisForLFunctions.HTGeometry.Distinctions.WhyTwoCopiesSuffice
import GaloisForLFunctions.HTGeometry.Distinctions.InversionAtFive

/-!
# The first support of a free action

A faithful realization of a fixed-point-free action has a
minimal support. A transitive regular realization on any
ambient set is subject to the same one-question restriction
as the action with no reference items.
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

variable {G : Type*} [Monoid G] {u : X → Y} {K : Set (Set Y)}
  {ρ : G → X → X} {σ : G → Y → Y} {i : G → Y}

def Acts (ρ : G → X → X) :=
  Function.Injective ρ ∧ ρ 1 = id ∧ (∀ a b, ρ (a * b) = ρ a ∘ ρ b) ∧
    ∀ a x, ρ a x = x → a = 1

omit [Monoid G] in
theorem Models.action (k : Models u K (Set.range ρ)) (r : Y → Y) :
    Within K (Set.range u) r ↔ ∃ a, r = copy u (ρ a) := by
  rw [k.2]
  exact ⟨fun ⟨_,⟨a,rfl⟩,t⟩ => ⟨a,t⟩,fun ⟨a,t⟩ => ⟨_,⟨a,rfl⟩,t⟩⟩

theorem Models.presents (k : Models u K (Set.range ρ)) (p : Acts ρ)
    (n : ∃ a : G, a ≠ 1) :
    Presents G K (Set.range u) (fun a => copy u (ρ a)) := by
  have h := (copy_injective k.1).comp p.1
  have m : copy u (ρ 1) = id := by rw [p.2.1,copy_one k.1]
  refine ⟨recognition.mpr ⟨?_,?_⟩,h,m,?_,k.action⟩
  · obtain ⟨a,t⟩ := n
    exact ⟨_,(k.action _).mpr ⟨a,rfl⟩,fun e => t (h (e.trans m.symm))⟩
  · intro r l
    obtain ⟨a,rfl⟩ := (k.action _).mp l
    rintro _ ⟨x,rfl⟩ e
    rw [active k.1] at e
    rw [p.2.2.2 _ _ (k.1 e),m]
  intro a b
  exact (congrArg (copy u) (p.2.2.1 a b)).trans (copy_comp k.1 _ _)

def Single (G : Type*) [Monoid G] (K : Set (Set Y)) (i : G → Y) (σ : G → Y → Y) :=
  Function.Injective i ∧ Presents G K (Set.range i) σ ∧ ∀ a b, σ a (i b) = i (a * b)

theorem Single.motions (p : Single G K i σ) (a : G) :
    σ a = copy i (fun x => a * x) := by
  funext y
  by_cases h : y ∈ Set.range i
  · obtain ⟨b,rfl⟩ := h
    rw [p.2.2,active p.1]
  rw [(p.2.1.within a).outside h,inactive h]

theorem Single.model (p : Single G K i σ) : Models i K (translations G) := by
  refine ⟨p.1,?_⟩
  intro F
  rw [p.2.1.2.2.2.2]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,p.motions a⟩
  rintro ⟨_,⟨a,rfl⟩,t⟩
  exact ⟨a,t.trans (p.motions _).symm⟩

theorem faithful_regular (G : Type*) [Monoid G] [IsRightCancelMul G] :
    Acts (fun a x : G => a * x) := by
  refine ⟨fun a b t => ?_,funext one_mul,fun _ _ => funext (mul_assoc _ _),
    fun a x t => mul_right_cancel (t.trans (one_mul x).symm)⟩
  exact mul_right_cancel (congrFun t 1)

theorem one_copy [IsRightCancelMul G] (t : Complete (translations G)) (n : ∃ a : G, a ≠ 1) :
    ∃ H : Set (Set (Room G)), ∃ σ, Separates H ∧ Single G H Sum.inl σ := by
  have p := model (mult_closed G) t
  exact ⟨_,_,separated (mult_closed G),p.1,p.presents (faithful_regular G) n,
    fun _ _ => active p.1 _ _⟩

#print axioms Models.action
#print axioms Models.presents
#print axioms Single.motions
#print axioms Single.model
#print axioms faithful_regular
#print axioms one_copy

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
