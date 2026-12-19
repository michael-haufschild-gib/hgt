import GaloisForLFunctions.HTGeometry.Distinctions.FirstByAnswers

/-!
# A criterion for the two notions of first movement

If a substitution fixing all but two questions is injective,
those two must trade places. A collision on the same set of
questions is exactly the obstruction to agreement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

def TwoRigid (a : Q → Set X) :=
  ∀ s, Valid a s → ∀ i j, i ≠ j → moved s = {i,j} → Function.Injective s

theorem exchange (_n : i ≠ j) (e : moved s = {i,j}) (k : Function.Injective s) :
    s = swap i j := by
  have r (z) (w : z ∉ moved s) : s z = z := by_contra fun m => w m
  have l (z) (w : z ∈ moved s) : s z ∈ moved s := by_contra fun m => w (k (r _ m))
  have p : i ∈ moved s := e.ge (.inl rfl)
  have q : j ∈ moved s := e.ge (.inr rfl)
  have b : s i = i ∨ s i = j := e.le (l _ p)
  have c : s j = i ∨ s j = j := e.le (l _ q)
  funext z
  by_cases t : z = i
  · rw [t,swap_apply_left]; exact b.resolve_left p
  by_cases u : z = j
  · rw [u,swap_apply_right]; exact c.resolve_right q
  rw [swap_apply_of_ne_of_ne t u]
  exact r z fun m => ((show z = i ∨ z = j from e.le m).elim t u)

theorem same_first (d : Reduced a) (h : Pure a) : SameFirst a ↔ TwoRigid a := by
  constructor
  · intro k s m i j n e
    obtain ⟨f,p⟩ := valid.mp m
    have t := (k f).mpr ((first_answer d h p).mpr ⟨i,j,n,e⟩)
    obtain ⟨l,r,_,q⟩ := (h.2 _).mp t
    rw [p.faithful d q]
    exact (swap l r).injective
  intro k f
  constructor
  · intro m
    obtain ⟨i,j,n,p⟩ := (h.2 _).mp m
    exact (first_answer d h p).mpr ⟨i,j,n,swap_moved n⟩
  intro m
  obtain ⟨s,l⟩ := admissible_iff.mp m.1
  obtain ⟨i,j,n,e⟩ := (first_answer d h l).mp m
  rw [exchange n e (k _ l.valid i j n e)] at l
  exact h.1.first d n l

#print axioms exchange
#print axioms same_first

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
