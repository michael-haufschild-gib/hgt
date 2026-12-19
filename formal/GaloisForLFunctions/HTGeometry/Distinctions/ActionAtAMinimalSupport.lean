import GaloisForLFunctions.HTGeometry.Distinctions.RegularActionsInOneSupport

/-!
# All movements within a first support

A single return anywhere inside a first support forces
the whole composite to be the identity. One-sided inverses
are necessarily two-sided, even on an infinite support.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

def Within (H : Set (Set X)) (S : Set X) (f : X → X) :=
  Admissible H f ∧ moved f ⊆ S

def Site (H : Set (Set X)) (S : Set X) :=
  ∃ f, FirstMove H f ∧ moved f = S

def Reversible (H : Set (Set X)) (S : Set X) (f : X → X) :=
  Within H S f ∧ ∃ g, Within H S g ∧ g ∘ f = id ∧ f ∘ g = id

theorem Within.outside (a : Within H S f) (t : x ∉ S) : f x = x :=
  by_contra fun n => t (a.2 n)

theorem within_id (H : Set (Set X)) (S : Set X) : Within H S id :=
  ⟨(closed H).1,fun _ n => (n rfl).elim⟩

theorem Within.comp (a : Within H S f) (b : Within H S g) : Within H S (f ∘ g) := by
  refine ⟨(closed H).2 _ a.1 _ b.1,fun x h => by_contra fun n => h ?_⟩
  rw [Function.comp_apply,b.outside n,a.outside n]

theorem Site.nonempty (s : Site H S) : S.Nonempty := by
  obtain ⟨f,t,rfl⟩ := s
  by_contra h
  exact t.2.1 (funext fun x => by_contra fun n => h ⟨x,n⟩)

theorem Site.full (s : Site H S) (a : Within H S f) (n : f ≠ id) : moved f = S := by
  obtain ⟨g,t,rfl⟩ := s
  exact Set.Subset.antisymm a.2 (t.2.2 _ a.1 n a.2)

theorem Site.first (s : Site H S) (a : Within H S f) (n : f ≠ id) : FirstMove H f := by
  refine ⟨a.1,n,fun g t h l => ?_⟩
  rw [s.full a n,s.full ⟨t,l.trans a.2⟩ h]

theorem Site.fixed (s : Site H S) (a : Within H S f) (p : x ∈ S) (h : f x = x) :
    f = id := by_contra fun n => (show x ∈ moved f from (s.full a n).ge p) h

theorem recognition :
    Site H S ↔ (∃ f, Within H S f ∧ f ≠ id) ∧
      ∀ f, Within H S f → ∀ x ∈ S, f x = x → f = id := by
  constructor
  · intro s
    have b := s
    obtain ⟨f,h,e⟩ := b
    exact ⟨⟨_,⟨h.1,e.le⟩,h.2.1⟩,fun _ t _ => s.fixed t⟩
  rintro ⟨⟨f,a,n⟩,t⟩
  have k (g) (b : Within H S g) (m : g ≠ id) : S ⊆ moved g :=
    fun x p l => m (t _ b x p l)
  exact ⟨_,⟨a.1,n,fun g m h l => a.2.trans (k g ⟨m,l.trans a.2⟩ h)⟩,
    Set.Subset.antisymm a.2 (k f a n)⟩

theorem Site.reverse (s : Site H S) (a : Within H S f) (b : Within H S g)
    (p : x ∈ S) (t : g (f x) = x) : g ∘ f = id ∧ f ∘ g = id := by
  have l : f x ∈ S := by
    by_contra n
    apply n
    rw [(b.outside n).symm.trans t]
    exact p
  exact ⟨s.fixed (b.comp a) p t,s.fixed (a.comp b) l (congrArg f t)⟩

theorem Site.invertible (s : Site H S) (a : Within H S f) (p : x ∈ S) :
    Reversible H S f ↔ ∃ g, Within H S g ∧ g (f x) = x :=
  ⟨fun ⟨_,_,b,l,_⟩ => ⟨_,b,congrFun l x⟩,fun ⟨g,b,t⟩ => ⟨a,g,b,s.reverse a b p t⟩⟩

theorem Site.free (s : Site H S) (a : Reversible H S f) (b : Within H S g)
    (p : x ∈ S) (t : f x = g x) : f = g := by
  obtain ⟨_,k,l,m,n⟩ := a
  have e : k ∘ g = id := s.fixed (l.comp b) p
    ((congrArg k t.symm).trans (congrFun m x))
  exact funext fun y => (congrArg f (congrFun e y).symm).trans (congrFun n _)

#print axioms Within.comp
#print axioms Site.nonempty
#print axioms Site.full
#print axioms Site.first
#print axioms Site.fixed
#print axioms recognition
#print axioms Site.reverse
#print axioms Site.invertible
#print axioms Site.free

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
