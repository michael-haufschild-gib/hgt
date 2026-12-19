import GaloisForLFunctions.HTGeometry.Distinctions.SubstitutingReadings

/-!
# The algebra on changed labels

The support of the product of two different exchanges
is the union of their supports. The product cannot be a
single exchange. Equal orderings are exactly disjoint
actions on labels.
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

theorem switch_comm (u v : I) : switch u v = switch v u :=
  congrArg (fun e : Equiv.Perm I => (e : I → I)) (swap_comm u v)

theorem switch_cancel (u v w : I) : switch u v (switch u v w) = w :=
  swap_apply_self _ _ _

theorem switch_same (u : I) : switch u u = id := by
  rw [switch,swap_self]
  rfl

theorem switch_left (u v : I) : switch u v u = v := swap_apply_left _ _

theorem switch_out (p : w ≠ u) (t : w ≠ v) : switch u v w = w :=
  swap_apply_of_ne_of_ne p t

theorem switch_ne (p : u ≠ v) : switch u v ≠ id := swap_ne p

theorem switch_at (n : u ≠ v) (h : w ∈ ({u,v} : Set I)) :
    ∃ l, w ≠ l ∧ switch u v = switch w l := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl
  · exact ⟨v,n,rfl⟩
  exact ⟨u,n.symm,switch_comm _ _⟩

theorem switch_moves (n : u ≠ v) : switch u v w ≠ w ↔ w ∈ ({u,v} : Set I) := by
  refine ⟨fun h => by_contra fun t =>
    h (switch_out (fun a => t (.inl a)) fun a => t (.inr a)),fun m => ?_⟩
  obtain ⟨l,p,e⟩ := switch_at n m
  rw [e,switch_left]
  exact p.symm

theorem switch_order (n : u ≠ v) (m : w ≠ l) (t : switch u v ≠ switch w l) :
    switch w l ∘ switch u v = switch u v ∘ switch w l ↔
      Disjoint ({u,v} : Set I) {w,l} := by
  rw [Set.disjoint_left]
  constructor
  · intro e a b c
    obtain ⟨i,p,h⟩ := switch_at n b
    obtain ⟨j,q,k⟩ := switch_at m c
    rw [h,k] at e t
    exact t (congrArg (switch a) (common_end p q e))
  intro k
  have s : Separate u v w l :=
    ⟨n,m,fun e => k (.inl rfl) (.inl e),fun e => k (.inl rfl) (.inr e),
      fun e => k (.inr rfl) (.inl e),fun e => k (.inr rfl) (.inr e)⟩
  exact s.commute

theorem different_switches (n : u ≠ v) (m : w ≠ l) (t : switch u v ≠ switch w l)
    (h : o ∈ ({u,v} : Set I)) : switch u v o ≠ switch w l o := by
  intro e
  have b := (switch_moves m).mp (show switch w l o ≠ o by rw [← e]; exact (switch_moves n).mpr h)
  obtain ⟨i,_,f⟩ := switch_at n h
  obtain ⟨j,_,g⟩ := switch_at m b
  rw [f,g,switch_left,switch_left] at e
  exact t (f.trans ((congrArg _ e).trans g.symm))

#print axioms switch_comm
#print axioms switch_cancel
#print axioms switch_same
#print axioms switch_left
#print axioms switch_out
#print axioms switch_ne
#print axioms switch_at
#print axioms switch_moves
#print axioms switch_order
#print axioms different_switches

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
