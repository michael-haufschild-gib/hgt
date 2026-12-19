import GaloisForLFunctions.HTGeometry.Distinctions.ActionAtAMinimalSupport

/-!
# The future of an item

Compare reachable sets inside a minimal support. Every
allowed action shrinks them weakly. Irreversible actions
are precisely those shrinking one, hence every, future
strictly. A composite is reversible only when both parts are.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

def future (H : Set (Set X)) (S : Set X) (x : X) :=
  {y ∈ S | ∃ g, Within H S g ∧ g x = y}

theorem future_self (H : Set (Set X)) (p : x ∈ S) : x ∈ future H S x :=
  ⟨p,id,within_id _ _,rfl⟩

theorem future_subset (H : Set (Set X)) (S : Set X) (x : X) : future H S x ⊆ S :=
  fun _ t => t.1

theorem future_exterior (h : x ∉ S) : future H S x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨t,_,k,rfl⟩
  exact h (k.outside h ▸ t)

theorem Within.future_le (a : Within H S f) (x : X) :
    future H S (f x) ⊆ future H S x := by
  rintro _ ⟨t,_,b,rfl⟩
  exact ⟨t,_,b.comp a,rfl⟩

theorem Reversible.future_eq (a : Reversible H S f) (x : X) :
    future H S (f x) = future H S x := by
  obtain ⟨a,g,b,m,_⟩ := a
  refine Set.Subset.antisymm (a.future_le _) ?_
  have h := b.future_le (f x)
  rwa [show g (f x) = x from congrFun m x] at h

theorem Site.decrease (s : Site H S) (a : Within H S f) (p : x ∈ S) :
    ¬ Reversible H S f ↔ future H S (f x) ⊂ future H S x := by
  refine ⟨fun k => ⟨a.future_le _,fun b => k ?_⟩,fun t h => t.2 (h.future_eq x).ge⟩
  exact (s.invertible a p).mpr (b (future_self _ p)).2

theorem reversible_id (H : Set (Set X)) (S : Set X) : Reversible H S id :=
  ⟨within_id _ _,_,within_id _ _,rfl,rfl⟩

theorem Reversible.inside (a : Reversible H S f) (p : x ∈ S) : f x ∈ S := by
  obtain ⟨_,_,k,t,_⟩ := a
  by_contra d
  apply d
  rw [(k.outside d).symm.trans (congrFun t x)]
  exact p

theorem Site.equal_future (s : Site H S) (a : Within H S f) (p : x ∈ S) :
    Reversible H S f ↔ future H S (f x) = future H S x :=
  ⟨fun h => h.future_eq _,fun e => (s.invertible a p).mpr (e.ge (future_self _ p)).2⟩

theorem Site.same_class (s : Site H S) (p : x ∈ S) (q : y ∈ S) :
    future H S x = future H S y ↔ ∃! f, Reversible H S f ∧ f x = y := by
  constructor
  · intro e
    obtain ⟨f,a,rfl⟩ := (e.ge (future_self _ q)).2
    have k := (s.equal_future a p).mpr e.symm
    exact ⟨f,⟨k,rfl⟩,fun _ m => (s.free k m.1.1 p m.2.symm).symm⟩
  rintro ⟨_,⟨b,rfl⟩,_⟩
  exact (b.future_eq _).symm

theorem Site.product (s : Site H S) (a : Within H S f) (b : Within H S g) :
    Reversible H S (f ∘ g) ↔ Reversible H S f ∧ Reversible H S g := by
  obtain ⟨x,p⟩ := s.nonempty
  rw [s.equal_future (a.comp b) p,Function.comp_apply]
  constructor
  · intro h
    have t := (s.equal_future b p).mpr (Set.Subset.antisymm (b.future_le _)
      (h.ge.trans (a.future_le _)))
    exact ⟨(s.equal_future a (t.inside p)).mpr (h.trans (t.future_eq _).symm),t⟩
  rintro ⟨m,n⟩
  rw [m.future_eq,n.future_eq]

#print axioms future_exterior
#print axioms Within.future_le
#print axioms Reversible.future_eq
#print axioms Site.decrease
#print axioms Reversible.inside
#print axioms Site.equal_future
#print axioms Site.same_class
#print axioms Site.product

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
