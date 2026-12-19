import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeOnTheLeastFamily

/-!
# Reading a first exchange on the questions alone

Index each question by the maximal item answering no on it.
Every allowed map is onto on questions in the inverse-image
direction. A first motion changes exactly two questions and
interchanges them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

variable {J : Set (Set Y)} {D P : Set X} {v : X ≃ Y} {φ ψ ξ : X → X}

open Bases

namespace Questions

variable {E F : Set X}

def absentAt (H : Set (Set X)) (x : X) := {y | ¬ Entails H y x}

theorem other (k : MaximalAnswer H x) : x ∈ absentAt H y ↔ x ≠ y :=
  ⟨fun n e => n (by rw [e]; exact fun _ _ t => t),
    fun n g => n (k y g).symm⟩

theorem represented (a : Sparse H) :
    D ∈ H ↔ ∃ x, MaximalAnswer H x ∧ D = absentAt H x :=
  Set.ext_iff.mp a.2 _

theorem distinct (k : MaximalAnswer H x) (d : x ≠ y) : absentAt H x ≠ absentAt H y := by
  intro p
  have t := (other k).mpr d
  rw [← p] at t
  exact (other k).mp t rfl

theorem name (a : Sparse H) (t : D ∈ H) (k : MaximalAnswer H x) :
    x ∉ D ↔ D = absentAt H x := by
  obtain ⟨y,_,rfl⟩ := (represented a).mp t
  rw [other k,not_not]
  exact ⟨fun e => by rw [e],fun g => by_contra fun d => distinct k d g.symm⟩

theorem map_at (a : Sparse H) (p : Admissible H φ) (t : D ∈ H)
    (k : MaximalAnswer H x) (n : φ x ∉ D) : φ ⁻¹' D = absentAt H x :=
  (name a (p _ t) k).mp n

theorem omitted (a : Sparse H) (x : X) : ∃ D ∈ H, x ∉ D := by
  obtain ⟨_,_,e,b,_⟩ := a.model ⟨x⟩
  let i := e x
  obtain ⟨p,t,r⟩ := Loss.find_atom (mt compl_eq_bot.mp i.property.2)
  let d := question (⟨p,t⟩ : Elementary.Point _)
  refine ⟨e ⁻¹' d,(pull_back b d).mpr (Set.mem_range_self _),?_⟩
  exact fun k => t.1 (le_bot_iff.mp ((le_inf (show p ≤ i.val from k) r).trans inf_compl_eq_bot.le))

theorem all_preimages (a : Sparse H) (p : Admissible H φ) (t : D ∈ H) :
    ∃ E ∈ H, φ ⁻¹' E = D := by
  obtain ⟨x,k,rfl⟩ := (represented a).mp t
  obtain ⟨E,r,n⟩ := omitted a (φ x)
  exact ⟨_,r,map_at a p r k n⟩

theorem on_maximal (a : Sparse H) (p : Admissible H φ) (k : MaximalAnswer H x)
    (l : MaximalAnswer H y) (f : φ x = y) :
    φ ⁻¹' absentAt H y = absentAt H x :=
  map_at a p ((represented a).mpr ⟨_,l,rfl⟩) k (by rw [f,other l]; exact fun n => n rfl)

theorem moved_pair (a : Sparse H) (p : FirstMove H φ)
    (n : x ≠ y) (e : ends H φ = {x,y}) : φ x = y ∧ φ y = x := by
  obtain ⟨_,r,s,_,g,i,j⟩ := a.exchange p
  have f : x ∈ ends H φ := by rw [e]; exact .inl rfl
  have t : y ∈ ends H φ := by rw [e]; exact .inr rfl
  rw [g] at f t
  rcases f with f|f <;> rcases t with t|t
  · exact (n ((show x = r from f).trans (show y = r from t).symm)).elim
  · rw [show x = r from f,show y = s from t]; exact ⟨i,j⟩
  · rw [show x = s from f,show y = r from t]; exact ⟨j,i⟩
  exact (n ((show x = s from f).trans (show y = s from t).symm)).elim

#print axioms other
#print axioms represented
#print axioms distinct
#print axioms name
#print axioms map_at
#print axioms omitted
#print axioms all_preimages
#print axioms on_maximal
#print axioms moved_pair

end Questions

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
