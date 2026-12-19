import GaloisForLFunctions.HTGeometry.Distinctions.CopiesOfAnswers
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

/-!
# Symmetry measured inside finite regions

A table admits every exchange of columns precisely when
it contains every rearrangement preserving the number
of each answer inside a finite region. No size bound on
the table or the set of answers is needed.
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

variable {i₁ i₂ i₃ i₄ : decoded r} {s t : decoded r → decoded r}

open Statements.Experiments


def SameCounts (u v : I → Z) :=
  ∀ z, Nonempty ({i // u i = z} ≃ {i // v i = z})

def Counted (r : Set (Sample X Z) → W) :=
  ∀ (x : X) (R : Set (decoded r)), R.Finite → ∀ z : R → Z,
    SameCounts z (chart r x R) → realizes r x R z

theorem counts [Fintype I] (u v : I → Z) :
    SameCounts u v ↔ ∀ z, Fintype.card {i // u i = z} = Fintype.card {i // v i = z} :=
  ⟨fun t z => Fintype.card_congr (t z).some,fun t z => ⟨Fintype.equivOfCardEq (t z)⟩⟩

theorem rearrangement (u v : I → Z) :
    SameCounts u v ↔ ∃ e : Equiv.Perm I, ∀ i, v (e i) = u i := by
  constructor
  · intro h
    let e := (Equiv.sigmaFiberEquiv u).symm.trans
      ((Equiv.sigmaCongrRight fun z => (h z).some).trans (Equiv.sigmaFiberEquiv v))
    exact ⟨e,fun i => ((h (u i)).some ⟨i,rfl⟩).property⟩
  rintro ⟨e,g⟩ z
  exact ⟨e.subtypeEquiv fun i => by rw [g]⟩

theorem AllSwaps.counted (h : AllSwaps r) : Counted r := by
  intro x R t z c
  obtain ⟨e,a⟩ := (rearrangement _ _).mp c
  letI := t.fintype
  have n : Function.Injective (fun i : R => (e i).val) :=
    fun _ _ d => e.injective (Subtype.ext d)
  obtain ⟨s,k,_,p,l⟩ := h.place Subtype.val_injective n (A := R)
    (fun i => i.property) (fun i => (e i).property) Set.finite_univ
  obtain ⟨y,q⟩ := k x
  exact ⟨y,fun i m => by rw [q,p _ m],fun i =>
    (q _).trans ((congrArg (fun j => family r j x) (l i (Set.mem_univ _))).trans (a i))⟩

theorem Counted.swaps (h : Counted r) : AllSwaps r := by
  intro i j x
  let R : Set (decoded r) := {i,j}
  let u : R := ⟨i,.inl rfl⟩
  let v : R := ⟨j,.inr rfl⟩
  let e := Equiv.swap u v
  let z : R → Z := fun k => chart r x R (e k)
  have a : SameCounts z (chart r x R) := (rearrangement _ _).mpr ⟨e,fun _ => rfl⟩
  obtain ⟨y,m,n⟩ := h x R ((Set.finite_singleton j).insert i) z a
  refine ⟨y,fun k => ?_⟩
  by_cases t : k = i
  · rw [t,switch_left]
    have l := n u
    simp only [z,e,Equiv.swap_apply_left] at l
    exact l
  by_cases w : k = j
  · rw [w,switch_comm,switch_left]
    have l := n v
    simp only [z,e,Equiv.swap_apply_right] at l
    exact l
  rw [switch_out t w]
  exact m k (fun q => q.elim t w)

#print axioms counts
#print axioms rearrangement
#print axioms AllSwaps.counted
#print axioms Counted.swaps

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
