import GaloisForLFunctions.HTGeometry.Distinctions.TransversalsAndCuts

/-!
# Eliminating all partial transversals for three answers

Here the uncut condition need be tested only once.
Every answer on the pairs needs at least two endpoints.
No set with at most one input per answer can meet them all.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

variable {P Q : I → X}

def Endpoint (P Q : I → X) (x : X) := ∃ i, x = P i ∨ x = Q i

def ThreeOnly (g : X → Z) (P Q : I → X) :=
  ∀ i x y, Endpoint P Q x → Endpoint P Q y → g x ≠ g y →
    g x = g (P i) ∨ g x = g (Q i) ∨ g y = g (P i) ∨ g y = g (Q i)

def Doubled (g : X → Z) (P Q : I → X) :=
  ∀ x, Endpoint P Q x → ∃ y, Endpoint P Q y ∧ Twin g x y

def NoTransversal (g : X → Z) (P Q : I → X) :=
  ∀ S : Set X, Set.InjOn g S → ∃ i, P i ∉ S ∧ Q i ∉ S

theorem Endpoint.partner (h : Endpoint P Q x) : ∃ y, Endpoint P Q y ∧ ∃ i, Joins P Q i x y := by
  obtain ⟨i,rfl|rfl⟩ := h
  · exact ⟨Q i,⟨i,.inr rfl⟩,i,.inl ⟨rfl,rfl⟩⟩
  exact ⟨P i,⟨i,.inl rfl⟩,i,.inr ⟨rfl,rfl⟩⟩

theorem Joins.mixed (h : Joins P Q j x y) (m : Mixed g P Q) : g x ≠ g y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact m _
  exact (m _).symm

theorem Joins.deleted (h : Joins P Q j x y) (d : Deletes g P Q A)
    (t : g x ∈ reportSet g A) (p : x ∉ A) : y ∈ A := by
  by_contra q
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (d _ p q).1 t
  exact (d _ q p).2 t

theorem Covers.doubled (h : Covers g P Q) (k : ThreeOnly g P Q) : Doubled g P Q := by
  intro x t
  by_contra n
  obtain ⟨y,u,i,m⟩ := t.partner
  have s (z) (l : Endpoint P Q z) (v : z ∉ ({x} : Set X)) : g x ≠ g z :=
    fun e => n ⟨z,l,e,fun r => v (Set.mem_singleton_iff.mpr r.symm)⟩
  have d : Deletes g P Q {x} := by
    have f {z} (p : g x ≠ g z) : g z ∉ reportSet g {x} := by
      rintro ⟨w,b,e⟩
      exact p ((congrArg g (Set.mem_singleton_iff.mp b)).symm.trans e)
    exact fun j a b => ⟨f (s _ ⟨j,.inl rfl⟩ a),f (s _ ⟨j,.inr rfl⟩ b)⟩
  obtain ⟨j,a,b,e⟩ := h.persistent {x} (Set.injOn_singleton _ _) d {g y}
  have q := ((k j _ _ t u (m.mixed h.1)).resolve_left
    (s _ ⟨j,.inl rfl⟩ a)).resolve_left (s _ ⟨j,.inr rfl⟩ b)
  change g (P j) = g y ↔ g (Q j) = g y at e
  exact q.elim (fun z => h.1 _ (z.symm.trans (e.mp z.symm).symm))
    fun z => h.1 _ ((e.mpr z.symm).trans z)

theorem no_deletion (m : Mixed g P Q) (k : ThreeOnly g P Q)
    (l : Doubled g P Q) (t : NoTransversal g P Q)
    (p : Set.InjOn g A) (d : Deletes g P Q A) :
    ∀ x, Endpoint P Q x → x ∉ A := by
  intro x h a
  obtain ⟨i,b,c⟩ := t _ p
  have n {z} (v : z ∈ A) : g z ≠ g (P i) ∧ g z ≠ g (Q i) :=
    ⟨fun e => (d _ b c).1 ⟨_,v,e⟩,fun e => (d _ b c).2 ⟨_,v,e⟩⟩
  obtain ⟨y,u,e,r⟩ := l _ h
  obtain ⟨z,v,j,w⟩ := u.partner
  have f := w.deleted d (show g y ∈ reportSet g A from ⟨_,a,e⟩) (fun g => r (p a g e))
  have q := k i _ _ h v (fun b => w.mixed m (e.symm.trans b))
  exact ((q.resolve_left (n a).1).resolve_left (n a).2).elim (n f).1 (n f).2

theorem three_cover (m : Mixed g P Q) (k : ThreeOnly g P Q) :
    Covers g P Q ↔ (∀ U : Set Z, ∃ i, g (P i) ∈ U ↔ g (Q i) ∈ U) ∧
      Doubled g P Q ∧ NoTransversal g P Q := by
  refine ⟨fun h => ⟨h.uncut,h.doubled k,fun _ => h.misses⟩,?_⟩
  rintro ⟨t,l,p⟩
  apply Persistent.covers _ m
  intro S r d U
  have n := no_deletion m k l p r d
  obtain ⟨i,e⟩ := t U
  exact ⟨i,n _ ⟨i,.inl rfl⟩,n _ ⟨i,.inr rfl⟩,e⟩

#print axioms Endpoint.partner
#print axioms Joins.mixed
#print axioms Joins.deleted
#print axioms Covers.doubled
#print axioms no_deletion
#print axioms three_cover

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
