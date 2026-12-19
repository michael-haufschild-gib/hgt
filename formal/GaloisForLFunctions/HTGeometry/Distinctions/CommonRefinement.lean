import GaloisForLFunctions.HTGeometry.Distinctions.ExactSlices

/-!
# Commutation through a common refinement

Applying two erasures in opposite orders always gives outputs
indistinguishable at both retained observations. When one representative map
for the common refinement fixes both outputs, this agreement
forces equality.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

def Lift (H : Set (Setoid X)) (K : Setoid X) (f : X → X) :=
  Reset H f ∧ Setoid.ker f = K

def Commute (f g : X → X) := ∀ x, f (g x) = g (f x)

theorem Commute.rev (t : Commute f g) : Commute g f := fun x => (t x).symm

theorem Lift.agrees (p : Lift H K f) (x : X) : K (f x) x :=
  by rw [← p.2,Setoid.ker_def,p.1.2.2]

theorem Lift.respects (p : Lift H K f) (a : Admissible H g) : Respects g K :=
  p.2 ▸ p.1.2.1 _ a

theorem Lift.left (p : Lift H K f) (q : Lift H L g) (x : X) :
    K (f (g x)) (g (f x)) :=
  K.trans (p.agrees _) (K.symm (p.respects q.1.1 (p.agrees x)))

theorem Lift.both (p : Lift H K f) (q : Lift H L g) (x : X) :
    (K ⊓ L) (f (g x)) (g (f x)) :=
  ⟨p.left q x,L.symm (q.left p x)⟩

theorem Lift.absorb (p : Lift H K f) (q : Lift H L g) (h : L ≤ K) (x : X) :
    f (g x) = f x :=
  congrFun ((absorbs q.1.2.2).mp (by rw [p.2,q.2]; exact h)) x

theorem Lift.overlap {u : X → X} (p : Lift H K f) (q : Lift H L g)
    (r : Lift H (K ⊓ L) u) (a : ∀ x, u (f x) = f x) (b : ∀ x, u (g x) = g x) :
    Commute f g := by
  intro x
  have t := p.both q x
  rw [← r.2,Setoid.ker_def,a,b] at t
  exact t

theorem Lift.comp (p : Lift H K f) (q : Lift H L g) : Lift H (K ⊔ L) (f ∘ g) :=
  ⟨p.1.comp q.1,by rw [p.1.product q.1,p.2,q.2]⟩

theorem Lift.unique (p : Lift H K f) (q : Lift H K g) (t : Commute f g) : f = g :=
  funext fun x => (p.absorb q le_rfl x).symm.trans ((t x).trans (q.absorb p le_rfl x))

def Family (H S : Set (Setoid X)) (F : Setoid X → X → X) :=
  (∀ K ∈ S, Lift H K (F K)) ∧ ∀ K ∈ S, ∀ L ∈ S, Commute (F K) (F L)

theorem Family.nested (p : Family H S F) (h : K ∈ S) (k : L ∈ S) (a : L ≤ K) (x : X) :
    F L (F K x) = F K x := (p.2 _ k _ h x).trans ((p.1 _ h).absorb (p.1 _ k) a x)

theorem Family.product (p : Family H S F) (h : K ∈ S) (k : L ∈ S) (u : K ⊔ L ∈ S) :
    F K ∘ F L = F (K ⊔ L) := by
  apply ((p.1 _ h).comp (p.1 _ k)).unique (p.1 _ u)
  intro x
  simp only [Function.comp_apply,p.2 L k (K ⊔ L) u x,
    p.2 K h (K ⊔ L) u (F L x)]

#print axioms Lift.left
#print axioms Lift.both
#print axioms Lift.absorb
#print axioms Lift.overlap
#print axioms Lift.comp
#print axioms Lift.unique
#print axioms Family.nested
#print axioms Family.product

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
