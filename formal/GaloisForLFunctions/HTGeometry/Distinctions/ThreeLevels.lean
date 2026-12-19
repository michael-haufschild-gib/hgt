import GaloisForLFunctions.HTGeometry.Distinctions.DepthOfRecovery

/-!
# Three levels force one sufficient reading

All singletons together form a universal probe. A mixed
pair invisible in one reading can be added to the probe
without changing that reading, but it changes the target.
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

def singles (X : Type*) := Set.range (fun x : X => ({x} : Set X))

theorem report_pair :
    reportSet f {x,y} ∈ reportSet (reportSet f) (singles X) ↔ f x = f y := by
  constructor
  · rintro ⟨_,⟨z,rfl⟩,e⟩
    have m (t) (p : t ∈ ({x,y} : Set X)) : f t = f z := by
      have q : f t ∈ reportSet f {z} := by rw [e]; exact ⟨_,p,rfl⟩
      obtain ⟨w,t,r⟩ := q
      exact r.symm.trans (congrArg f (Set.mem_singleton_iff.mp t))
    exact (m _ (.inl rfl)).trans (m _ (.inr rfl)).symm
  intro h
  exact ⟨_,⟨y,rfl⟩,(add_item.mpr (show f x ∈ reportSet f {y} from ⟨_,rfl,h.symm⟩)).symm⟩

theorem probe (l : Fixes (reportSet (reportSet f)) (reportSet (reportSet g)) (singles X)) :
    KernelRefines f g := by
  intro x y e
  exact report_pair.mp (add_item.mp
    (l (insert {x,y} (singles X)) (add_item.mpr (report_pair.mpr e)).symm).symm)

theorem third : Depth 3 F g ↔ Global F g := by
  refine ⟨fun h => ?_,fun t => t.every _⟩
  obtain ⟨i,m⟩ := second.mp (step.mp h) (singles X)
  exact ⟨i,probe m⟩

theorem stabilized (l : 3 ≤ n) :
    Depth n F g ↔ ∃ i, FactorsThroughRange (F i) g := by
  simp only [factorsThroughRange_iff_kernelRefines]
  exact ⟨fun h => third.mp (earlier h l),fun k => Global.every k n⟩

theorem all_depths :
    (∀ n, Depth n F g) ↔ ∃ i, read (F i) ≤ read g := by
  simp only [sufficient_range,factorsThroughRange_iff_kernelRefines]
  exact ⟨fun h => third.mp (h 3),fun k n => Global.every k n⟩

#print axioms report_pair
#print axioms probe
#print axioms third
#print axioms stabilized
#print axioms all_depths

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
