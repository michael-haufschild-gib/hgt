import GaloisForLFunctions.HTGeometry.Distinctions.AnswerIntervals

/-!
# The changes of a median geometry

Containing all interval projections forces maximality after
closure. A single identity in the median operation describes
the complete family of changes, independently of which separating
questions present that geometry.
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

def Nonexpanding (m : X → X → X → X) (f : X → X) :=
  ∀ x y, m (f x) (f y) (m x y (f x)) = f x

namespace Median

theorem along (h : Median B m) (t : p ∈ B) (d : ¬ p.obs x y) (z : X) :
    p.obs (m x y z) z := by
  rcases p.small x y z with e|e|e
  · exact (d e).elim
  · exact p.obs.trans ((h.2 x y z).2.2 p t e) e
  exact p.obs.trans ((h.2 x y z).2.1 p t e) e

theorem projection (h : Median B m) (x y : X) : m x y ∈ maps B := by
  intro p t
  apply reads_iff.mpr
  intro a b e
  by_cases d : p.obs x y
  · exact p.obs.trans ((h.2 x y a).1 p t d) (p.obs.symm ((h.2 x y b).1 p t d))
  exact p.obs.trans (h.along t d a) (p.obs.trans e (p.obs.symm (h.along t d b)))

theorem distributes (h : Median B m) (a b x y z : X) :
    m a b (m x y z) = m (m a b x) (m a b y) (m a b z) :=
  h.natural (h.projection a b) x y z

theorem transfer (h : Median B m) (s : Separates C) (l : maps B ⊆ maps C) : Median C m := by
  have t (x y z : X) (p : Bit X) (r : p ∈ C) (e : p.obs x y) : p.obs (m x y z) x := by
    have k := reads_iff.mp (l (h.projection x z) _ r) y x (p.obs.symm e)
    rw [h.same,h.turn x z y] at k
    exact k
  refine ⟨s,fun x y z => ⟨t x y z,?_,?_⟩⟩
  · rw [h.turn]; exact t x z y
  rw [h.swap,h.turn]; exact t y z x

theorem map_iff (h : Median B m) : f ∈ maps B ↔ Nonexpanding m f := by
  constructor
  · intro t x y
    apply h.1
    intro p l
    by_cases d : p.obs (f x) (f y)
    · exact (h.2 _ _ _).1 p l d
    exact p.obs.trans (h.along l d _) (h.along l (fun r => d (reads_iff.mp (t p l) _ _ r)) _)
  intro a p l
  apply reads_iff.mpr
  intro x y e
  by_contra n
  have k (x y : X) (n : ¬ p.obs (f x) (f y)) (e : p.obs x y) : p.obs (f x) x := by
    have d := h.along l n (m x y (f x))
    rw [a x y] at d
    exact p.obs.trans d ((h.2 _ _ _).1 p l e)
  exact n (p.obs.trans (k x y n e) (p.obs.trans e (p.obs.symm
    (k y x (fun t => n (p.obs.symm t)) (p.obs.symm e)))))

theorem same_family (h : Median B m) (k : Median C m) : maps B = maps C :=
  Set.ext fun _ => h.map_iff.trans k.map_iff.symm

theorem facet (h : Median B m) : Facet (maps B) := by
  refine ⟨h.1.face,fun N l t => ?_⟩
  have k := h.transfer (show Separates (tests N) from t) (l.trans (contains N))
  rw [h.same_family k]
  exact contains N

theorem canonical_median (h : Median B m) (k : Median C n) :
    maps B = maps C ↔ m = n :=
  ⟨fun e => (h.transfer k.1 e.le).unique k,fun e => h.same_family (e.symm ▸ k)⟩

end Median

#print axioms Median.projection
#print axioms Median.distributes
#print axioms Median.transfer
#print axioms Median.map_iff
#print axioms Median.same_family
#print axioms Median.facet
#print axioms Median.canonical_median

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
