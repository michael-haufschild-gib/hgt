import GaloisForLFunctions.HTGeometry.Distinctions.ObservationClosure

/-!
# The algebra of all admissible erasures

The chosen observations determine every admissible reset and
its kernel. Composition gives their join. A previous occurrence
of the same reset makes the later one redundant. Two resets
with the same kernel absorb one another on the right.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

def Reset (H : Set (Setoid X)) (f : X → X) :=
  Admissible H f ∧ Setoid.ker f ∈ closure H ∧ ∀ x, f (f x) = f x

theorem Reset.repeat (p : Reset H f) (a : Admissible H g) (x : X) :
    f (g (f x)) = f (g x) := p.2.1 g a (Setoid.ker_def.mpr (p.2.2 x))

theorem Reset.product (p : Reset H f) (q : Reset H g) :
    Setoid.ker (f ∘ g) = Setoid.ker f ⊔ Setoid.ker g :=
  kernel_comp (p.2.1 _ q.1) q.2.2

theorem Reset.comp (p : Reset H f) (q : Reset H g) : Reset H (f ∘ g) := by
  refine ⟨p.1.compose q.1,?_,fun x => ?_⟩
  · rw [p.product q]
    exact closed_sup p.2.1 q.2.1
  exact (p.repeat q.1 (g x)).trans (congrArg f (q.2.2 x))

theorem absorbs (q : ∀ x, g (g x) = g x) : Setoid.ker g ≤ Setoid.ker f ↔ f ∘ g = f :=
  ⟨fun t => funext fun x => Setoid.le_def.mp t (Setoid.ker_def.mpr (q x)),
    fun u => Setoid.le_def.mpr fun {x y} h =>
      (congrFun u x).symm.trans ((congrArg f (Setoid.ker_def.mp h)).trans (congrFun u y))⟩

theorem same_kernel (p : Reset H f) (q : Reset H g) :
    Setoid.ker f = Setoid.ker g ↔ f ∘ g = f ∧ g ∘ f = g := by
  rw [← absorbs q.2.2,← absorbs p.2.2]
  exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩

theorem trace_rule (p : Respects f K) (a : ∀ x, f (f x) = f x) :
    Setoid.comap f K = Setoid.ker f ⊔ K := by
  apply le_antisymm
  · apply Setoid.le_def.mpr
    intro x y h
    let R := Setoid.ker f ⊔ K
    have t (x) : R (f x) x := Setoid.le_def.mp le_sup_left (Setoid.ker_def.mpr (a x))
    have b : R (f x) (f y) := Setoid.le_def.mp le_sup_right ((Setoid.comap_rel _ _ _ _).mp h)
    exact R.trans (R.symm (t x)) (R.trans b (t y))
  apply sup_le _ (respects_iff.mp p)
  exact Setoid.le_def.mpr fun {x y} h =>
    (Setoid.comap_rel _ _ _ _).mpr (by rw [Setoid.ker_def.mp h])

theorem Reset.trace (p : Reset H f) (k : K ∈ closure H) :
    Setoid.comap f K = Setoid.ker f ⊔ K :=
  trace_rule (k _ p.1) p.2.2

#print axioms Reset.repeat
#print axioms Reset.product
#print axioms Reset.comp
#print axioms absorbs
#print axioms same_kernel
#print axioms trace_rule
#print axioms Reset.trace

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
