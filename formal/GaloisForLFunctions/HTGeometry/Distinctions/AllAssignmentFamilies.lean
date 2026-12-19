import GaloisForLFunctions.HTGeometry.Distinctions.CoherenceToDisjointness

/-!
# Transporting infinite gluing to the partial predicates

Common symmetric extensions correspond to upper bounds in
the order of binary losses. Pairwise agreement corresponds
to coherence, even when no common upper bound exists.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Unions

variable {f : B → B}

variable {A : Set (Item B ≃ family B)}

def Consistent (A : Set (Item B ≃ family B)) :=
  ∀ p ∈ A, ∀ q ∈ A, Agree p q

def ExtendsAll (A : Set (Item B ≃ family B)) (t : Item B ≃ family B) :=
  Symmetric t ∧ ∀ p ∈ A, ExtendsMarks p t

def LeastExtension (A : Set (Item B ≃ family B)) (t : Item B ≃ family B) :=
  ExtendsAll A t ∧ ∀ s, ExtendsAll A s → ExtendsMarks t s

theorem coherent (h : Ample B) (a : ∀ p ∈ A, Symmetric p) :
    Consistent A ↔ Coherent (losses A) := by
  constructor
  · rintro k u ⟨p,b,f⟩ v ⟨q,d,g⟩
    exact ((agreement h f g).mp (k _ b _ d)).cross f.choose g.choose
  intro k p b q d
  obtain ⟨u,f,_⟩ := (observation h).mp (a _ b)
  obtain ⟨v,g,_⟩ := (observation h).mp (a _ d)
  have m : Cross u v := k u ⟨_,b,f⟩ v ⟨_,d,g⟩
  exact (agreement h f g).mpr ((upper_binary f.choose g.choose).mpr
    ⟨_,m.binary f.choose g.choose,m.permutes.least.mp le_rfl⟩)

theorem upper_iff (h : Ample B) (a : ∀ p ∈ A, Symmetric p) (k : Acts t u) :
    ExtendsAll A t ↔ u ∈ upperBounds (losses A) := by
  constructor
  · rintro ⟨_,m⟩ _ ⟨p,b,r⟩
    exact (order_from_marks h r k).mp (m _ b)
  intro m
  refine ⟨k.symmetric,fun p b => ?_⟩
  obtain ⟨v,g,_⟩ := (observation h).mp (a _ b)
  exact (order_from_marks h g k).mpr (m ⟨_,b,g⟩)

theorem least_iff (h : Ample B) (a : ∀ p ∈ A, Symmetric p) (k : Acts t u) :
    LeastExtension A t ↔ IsLUB (losses A) u := by
  constructor
  · rintro ⟨m,l⟩
    have n : MinimalUpper (losses A) u := by
      refine ⟨k.choose,(upper_iff h a k).mp m,fun v s r => ?_⟩
      have b := k.choose.down s
      have g : Acts (assign b.orderIso) v := ⟨b,rfl⟩
      exact (order_from_marks h k g).mp (l _ ((upper_iff h a g).mpr r))
    exact n.least
  intro m
  refine ⟨(upper_iff h a k).mpr m.1,fun p b => ?_⟩
  obtain ⟨v,g,_⟩ := (observation h).mp b.1
  exact (order_from_marks h k g).mpr (m.2 ((upper_iff h a g).mp b))

theorem arbitrary_gluing (h : Ample B) (a : ∀ p ∈ A, Symmetric p) :
    (∃! s, LeastExtension A s) ↔
    Consistent A ∧ ∀ x, ∃ y, IsLUB (reports (losses A) x) y := by
  rw [coherent h a,← hull_iff,← unique_upper]
  constructor
  · rintro ⟨t,m,_⟩
    obtain ⟨u,p,_⟩ := (observation h).mp m.1.1
    have k := (least_iff h a p).mp m
    exact ⟨u,⟨p.choose,k⟩,fun _ r => r.2.unique k⟩
  rintro ⟨u,⟨b,k⟩,_⟩
  have p : Acts (assign b.orderIso) u := ⟨b,rfl⟩
  have t := (least_iff h a p).mpr k
  exact ⟨_,t,fun _ m => marks_antisymm h m.1.1 t.1.1 (m.2 _ t.1) (t.2 _ m.1)⟩

#print axioms coherent
#print axioms upper_iff
#print axioms least_iff
#print axioms arbitrary_gluing

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
