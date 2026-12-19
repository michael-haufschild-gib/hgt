import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringAnImage

/-!
# How much information survives iteration?

Replace inputs by sets and each reading by direct image,
recursively. Recovery only gets harder. If one member is
already sufficient, every depth works.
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

universe u v w

def Depth : ℕ → {X : Type u} → {V : I → Type v} → {Z : Type w} →
    (∀ i, X → V i) → (X → Z) → Prop
  | 0, _, _, _, F, g => ObservationFamilyRecovers F g
  | n + 1, _, _, _, F, g => Depth n (images F) (reportSet g)

theorem base : Depth 0 F g ↔ ObservationFamilyRecovers F g := Iff.rfl

theorem step : Depth (n + 1) F g ↔ Depth n (images F) (reportSet g) := Iff.rfl

theorem first : Depth 1 F g ↔ Local F g := on_sets

theorem second : Depth 2 F g ↔ Local (images F) (reportSet g) := first

theorem previous (k : Depth (n + 1) F g) : Depth n F g := by
  induction n generalizing X V Z with
  | zero => exact ((first.mp k).recovers)
  | succ n ih => exact ih (step.mp k)

theorem earlier (k : Depth n F g) (h : m ≤ n) : Depth m F g := by
  induction h with
  | refl => exact k
  | step _ ih => exact ih (previous k)

theorem single_report (l : KernelRefines f g) :
    KernelRefines (reportSet f) (reportSet g) := by
  have k {A D : Set X} (a : reportSet f A ⊆ reportSet f D) :
      reportSet g A ⊆ reportSet g D := by
    rintro _ ⟨x,t,rfl⟩
    obtain ⟨y,m,p⟩ := a ⟨x,t,rfl⟩
    exact ⟨y,m,l _ _ p⟩
  intro A D e
  change reportSet f A = reportSet f D at e
  exact Set.Subset.antisymm (k e.le) (k e.ge)

def Global (F : ∀ i, X → V i) (g : X → Z) := ∃ i, KernelRefines (F i) g

theorem Global.next (h : Global F g) : Global (images F) (reportSet g) := by
  obtain ⟨i,t⟩ := h
  exact ⟨_,single_report t⟩

theorem Global.every (h : Global F g) (n : ℕ) : Depth n F g := by
  induction n generalizing X V Z with
  | zero =>
    obtain ⟨i,t⟩ := h
    exact fun x y e => t x y (e i)
  | succ n ih => exact ih h.next

#print axioms base
#print axioms step
#print axioms first
#print axioms second
#print axioms previous
#print axioms earlier
#print axioms single_report
#print axioms Global.next
#print axioms Global.every

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
