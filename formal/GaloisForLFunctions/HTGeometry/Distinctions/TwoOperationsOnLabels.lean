import GaloisForLFunctions.HTGeometry.Distinctions.ReversalOfAProposal

/-!
# Two different exchanges cannot give a single one

Multiplication adds both sets of changed labels
without cancellation. A copy also fails to be an
exchange, since it identifies its two labels.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

open Equiv Statements.Experiments.Rows

variable {u v w l o d₀ : I}

open Statements.Experiments

theorem switch_contains (n : u ≠ v) (a : u ∈ ({w,l} : Set I))
    (b : v ∈ ({w,l} : Set I)) : switch u v = switch w l := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  rcases a with rfl|rfl <;> rcases b with b|b
  · exact (n b.symm).elim
  · rw [b]
  · rw [b]
    exact switch_comm _ _
  exact (n b.symm).elim

theorem composite_moves (n : u ≠ v) (m : w ≠ l)
    (t : switch u v ≠ switch w l) (h : o ∈ ({u,v} : Set I)) :
    (switch w l ∘ switch u v) o ≠ o := by
  intro e
  have k := congrArg (switch w l) e
  rw [Function.comp_apply,switch_cancel] at k
  exact different_switches n m t h k

theorem composite_ne (n : u ≠ v) (m : w ≠ l) (t : switch u v ≠ switch w l) :
    switch w l ∘ switch u v ≠ id :=
  fun e => composite_moves n m t (o := u) (.inl rfl) (congrFun e _)

theorem composite_not_switch (n : u ≠ v) (m : w ≠ l)
    (t : switch u v ≠ switch w l) (k : o ≠ d₀) :
    switch w l ∘ switch u v ≠ switch o d₀ := by
  intro e
  have r {x} (s : x ∈ ({u,v} : Set I)) : x ∈ ({o,d₀} : Set I) := by
    have p := composite_moves n m t s
    rw [e] at p
    exact (switch_moves k).mp p
  have a := switch_contains n (r (.inl rfl)) (r (.inr rfl))
  rw [← a] at e
  apply switch_ne m
  funext x
  have b := congrFun e (switch u v x)
  rw [Function.comp_apply,switch_cancel] at b
  exact b

theorem copy_ne (n : u ≠ v) : send u v ≠ id :=
  fun e => n ((congrFun e u).symm.trans (sends _ _))

theorem copy_not_switch (n : u ≠ v) (w l : I) : send u v ≠ switch w l := by
  intro e
  have h : send u v u = send u v v := (sends _ _).trans (unchanged n.symm _).symm
  rw [e] at h
  exact n ((switch_cancel w l u).symm.trans ((congrArg _ h).trans (switch_cancel _ _ _)))

#print axioms switch_contains
#print axioms composite_moves
#print axioms composite_ne
#print axioms composite_not_switch
#print axioms copy_ne
#print axioms copy_not_switch

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
