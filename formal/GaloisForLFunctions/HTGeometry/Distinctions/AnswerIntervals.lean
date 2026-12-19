import GaloisForLFunctions.HTGeometry.Distinctions.MaximalSystems

/-!
# The common point of three intervals

The interval of two states consists of the states that retain
every answer on which the two agree. Self-predicting changes
preserve this relation. A common point of the three intervals
of a triple, when it exists, is unique in a separating family.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Incidence

variable {X I : Type*} {F : I → X → X} {A : Set I}
  {M N : Set (X → X)} {B C : Set (Bit X)} {p q : Bit X}
  {f g : X → X} {x y z : X}
variable {m n : X → X → X → X} {a b c u v w : X}

theorem reads_iff : reads f p ↔ ∀ x y, p.obs x y → p.obs (f x) (f y) := by
  obtain ⟨P,rfl⟩ := p.covers
  have r (x y : X) : (Bit.cut P).obs x y ↔ (x ∈ P ↔ y ∈ P) := asks _ _ _
  simp only [r,reads,← by_order,predicts_iff]

theorem reads.reflect (r : reads f p) (n : ¬ p.obs (f x) (f y)) (a b : X) :
    p.obs (f a) (f b) ↔ p.obs a b := by
  have t : Bit.restrict f p = p := r.resolve_left (fun e => n
    (show (Bit.restrict f p).obs x y from e.symm ▸ Bit.zero_at _ _))
  change (Bit.restrict f p).obs a b ↔ _
  rw [t]

def Between (B : Set (Bit X)) (x y w : X) := ∀ p ∈ B, p.obs x y → p.obs w x

theorem Between.symm (h : Between B x y w) : Between B y x w :=
  fun p l e => p.obs.trans (h p l (p.obs.symm e)) (p.obs.symm e)

theorem Between.map (h : Between B x y w) (t : f ∈ maps B) :
    Between B (f x) (f y) (f w) := by
  intro p l e
  by_contra n
  have r := (t p l).reflect n
  exact n ((r _ _).mpr (h p l ((r _ _).mp e)))

def Middle (B : Set (Bit X)) (x y z w : X) :=
  Between B x y w ∧ Between B x z w ∧ Between B y z w

theorem Middle.swap (k : Middle B x y z u) : Middle B y x z u :=
  ⟨k.1.symm,k.2.2,k.2.1⟩

theorem Middle.turn (k : Middle B x y z u) : Middle B x z y u :=
  ⟨k.2.1,k.1,k.2.2.symm⟩

theorem Middle.map (k : Middle B x y z u) (t : f ∈ maps B) :
    Middle B (f x) (f y) (f z) (f u) :=
  ⟨k.1.map t,k.2.1.map t,k.2.2.map t⟩

theorem Middle.unique (s : Separates B) (k : Middle B x y z u) (l : Middle B x y z v) :
    u = v := by
  apply s
  intro p t
  rcases p.small x y z with e|e|e
  · exact p.obs.trans (k.1 p t e) (p.obs.symm (l.1 p t e))
  · exact p.obs.trans (k.2.2 p t e) (p.obs.symm (l.2.2 p t e))
  exact p.obs.trans (k.2.1 p t e) (p.obs.symm (l.2.1 p t e))

theorem Middle.same (B : Set (Bit X)) (x y : X) : Middle B x y x x :=
  ⟨fun p _ _ => p.obs.refl _,fun p _ _ => p.obs.refl _,fun p _ e => p.obs.symm e⟩

def Median (B : Set (Bit X)) (m : X → X → X → X) :=
  Separates B ∧ ∀ x y z, Middle B x y z (m x y z)

namespace Median

theorem unique (h : Median B m) (k : Median B n) : m = n :=
  funext fun x => funext fun y => funext fun z => Middle.unique h.1 (h.2 x y z) (k.2 x y z)

theorem same (h : Median B m) (x y : X) : m x y x = x :=
  Middle.unique h.1 (h.2 x y x) (Middle.same B x y)

theorem swap (h : Median B m) (x y z : X) : m x y z = m y x z :=
  Middle.unique h.1 (h.2 x y z).swap (h.2 y x z)

theorem turn (h : Median B m) (x y z : X) : m x y z = m x z y :=
  Middle.unique h.1 (h.2 x y z).turn (h.2 x z y)

theorem natural (h : Median B m) (t : f ∈ maps B) (x y z : X) :
    f (m x y z) = m (f x) (f y) (f z) :=
  Middle.unique h.1 ((h.2 x y z).map t) (h.2 (f x) (f y) (f z))

end Median

#print axioms reads_iff
#print axioms Between.map
#print axioms Middle.unique
#print axioms Median.unique
#print axioms Median.same
#print axioms Median.swap
#print axioms Median.turn
#print axioms Median.natural

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
