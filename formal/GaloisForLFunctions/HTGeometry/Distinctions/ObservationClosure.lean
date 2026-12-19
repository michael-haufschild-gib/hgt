import GaloisForLFunctions.HTGeometry.Distinctions.SelfPrediction
import Mathlib.Data.Setoid.Basic

/-!
# Changes that transport every available observation

An observation is its equivalence relation on states. A map
can transport it when equivalent inputs have equivalent outputs.
Closing observations under all such maps adds every forced
relation, including joins and meets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

def Respects (f : X → X) (K : Setoid X) := ∀ ⦃x y⦄, K x y → K (f x) (f y)

def Admissible (H : Set (Setoid X)) (f : X → X) := ∀ K ∈ H, Respects f K

def closure (H : Set (Setoid X)) := {K | ∀ f, Admissible H f → Respects f K}

theorem respects_iff : Respects f K ↔ K ≤ Setoid.comap f K := by
  rw [Setoid.le_def]
  exact ⟨fun p {_ _} h => p h,fun p _ _ h => p h⟩

theorem Respects.join (p : Respects f K) (q : Respects f L) : Respects f (K ⊔ L) := by
  apply respects_iff.mpr
  apply sup_le
  · exact Setoid.le_def.mpr fun {_ _} h => Setoid.le_def.mp le_sup_left (p h)
  exact Setoid.le_def.mpr fun {_ _} h => Setoid.le_def.mp le_sup_right (q h)

theorem Admissible.compose (p : Admissible H f) (q : Admissible H g) :
    Admissible H (f ∘ g) := fun _ k _ _ e => p _ k (q _ k e)

theorem included (H : Set (Setoid X)) : H ⊆ closure H :=
  fun K h _ a => a K h

theorem closed_iff : Admissible (closure H) f ↔ Admissible H f :=
  ⟨fun t _ k => t _ (included H k),fun t _ k => k _ t⟩

theorem close_twice (H : Set (Setoid X)) : closure (closure H) = closure H :=
  Set.Subset.antisymm (fun _ k _ h => k _ (closed_iff.mpr h)) (included _)

theorem closed_sup (k : K ∈ closure H) (l : L ∈ closure H) :
    K ⊔ L ∈ closure H := fun f h => (k f h).join (l f h)

theorem closed_joins {S : Set (Setoid X)} (t : S ⊆ closure H) :
    sSup S ∈ closure H := by
  intro f h
  apply respects_iff.mpr
  refine sSup_le fun K k => Setoid.le_def.mpr fun {_ _} p => ?_
  exact Setoid.le_def.mp (le_sSup k) (t k f h p)

theorem closed_meets {S : Set (Setoid X)} (t : S ⊆ closure H) :
    sInf S ∈ closure H := by
  intro f h x y q K k
  exact t k f h (Setoid.le_def.mp (sInf_le k) q)

theorem kernel_comp (t : Respects g (Setoid.ker f)) (e : ∀ x, g (g x) = g x) :
    Setoid.ker (f ∘ g) = Setoid.ker f ⊔ Setoid.ker g := by
  refine le_antisymm (Setoid.le_def.mpr fun {x y} h => ?_)
    (sup_le (Setoid.le_def.mpr fun {_ _} u => t u)
      (Setoid.le_def.mpr fun {_ _} u => congrArg f (Setoid.ker_def.mp u)))
  let R := Setoid.ker f ⊔ Setoid.ker g
  have a (x) : R (g x) x := Setoid.le_def.mp le_sup_right (Setoid.ker_def.mpr (e x))
  have b : R (g x) (g y) := Setoid.le_def.mp le_sup_left h
  exact R.trans (R.symm (a x)) (R.trans b (a y))

#print axioms Respects.join
#print axioms closed_iff
#print axioms close_twice
#print axioms closed_sup
#print axioms closed_joins
#print axioms closed_meets
#print axioms kernel_comp

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
