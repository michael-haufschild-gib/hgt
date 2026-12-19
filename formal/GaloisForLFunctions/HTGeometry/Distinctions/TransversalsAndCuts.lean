import GaloisForLFunctions.HTGeometry.Distinctions.OnlyRepresentative

/-!
# A characterization by partial transversals and cuts

Choose at most one input of each answer. Suppose this
meets every pair incident to the chosen answers. In the
remaining graph every cut of the answers must leave a
pair uncut. This test is exact, even on infinite sets.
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

def Deletes (g : X → Z) (P Q : I → X) (S : Set X) :=
  ∀ i, P i ∉ S → Q i ∉ S → g (P i) ∉ reportSet g S ∧ g (Q i) ∉ reportSet g S

def Uncut (g : X → Z) (P Q : I → X) (S : Set X) :=
  ∀ U : Set Z, ∃ i, P i ∉ S ∧ Q i ∉ S ∧ (g (P i) ∈ U ↔ g (Q i) ∈ U)

def Persistent (g : X → Z) (P Q : I → X) :=
  ∀ S : Set X, Set.InjOn g S → Deletes g P Q S → Uncut g P Q S

theorem Covers.persistent (h : Covers g P Q) : Persistent g P Q := by
  intro S t d U
  let A := S ∪ {x | g x ∉ reportSet g S ∧ g x ∈ U}
  have b {x} (v : x ∈ S) : Blocked g A x := by
    refine ⟨.inl v,?_⟩
    rintro ⟨z,r|r,n,e⟩
    · exact n (t r v e)
    exact r.1 ⟨_,v,e.symm⟩
  obtain ⟨i,p⟩ := h.2 A
  have x : P i ∉ S := fun v => not_safe (b v).1 (b v).2 p
  have y : Q i ∉ S := fun v => not_safe (b v).1 (b v).2 p.flip
  obtain ⟨l,r⟩ := d i x y
  have m {z} (k : g z ∉ reportSet g S) (q : Spare g A z) : g z ∈ U := by
    obtain ⟨w,u|u,_,e⟩ := q
    · exact (k ⟨_,u,e⟩).elim
    exact e ▸ u.2
  refine ⟨i,x,y,?_⟩
  rcases p with p|p
  · exact iff_of_false (fun a => p.1 (.inr ⟨l,a⟩)) (fun a => p.2 (.inr ⟨r,a⟩))
  exact iff_of_true (m l p.1) (m r p.2)

theorem Ordinary.no_block (h : Ordinary g A x) :
    g x ∉ reportSet g {z | Blocked g A z} :=
  fun ⟨z,p,e⟩ => h z e.symm p

theorem Persistent.covers (h : Persistent g P Q) (m : Mixed g P Q) : Covers g P Q := by
  refine ⟨m,fun A => by_contra fun k => ?_⟩
  let S := {z | Blocked g A z}
  have p (i) (u : P i ∉ S) (v : Q i ∉ S) :
      Ordinary g A (P i) ∧ Ordinary g A (Q i) :=
    ⟨ends_ordinary (not_exists.mp k i) u v,ends_ordinary
      (fun a => k ⟨i,a.flip⟩) v u⟩
  have d : Deletes g P Q S := fun i u v =>
    ⟨(p i u v).1.no_block,(p i u v).2.no_block⟩
  obtain ⟨i,u,v,e⟩ := h S (Blocked.inj g A) d (reportSet g A)
  have r := e.symm.trans (opposite (not_exists.mp k i) (p i u v).1 (p i u v).2)
  exact (fun b => b (r.mpr b)) (fun t => r.mp t t)

theorem cut_criterion (m : Mixed g P Q) : Covers g P Q ↔ Persistent g P Q :=
  ⟨Covers.persistent,fun k => k.covers m⟩

#print axioms Covers.persistent
#print axioms Ordinary.no_block
#print axioms Persistent.covers
#print axioms cut_criterion

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
