import GaloisForLFunctions.HTGeometry.Distinctions.InjectionsOnQuestions

/-!
# Global reversibility is a different test

For a closed symmetric table, every change is reversible
exactly in the finite case with a missing constant row.
An infinite system always admits a one-sided shift.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem omission (Q : Type*) [Infinite Q] :
    ∃ s : Q → Q, Function.Injective s ∧ ¬ Function.Surjective s := by
  let e := Infinite.natEmbedding Q
  let s (i : Q) := if h : i ∈ Set.range e then e (h.choose+1) else i
  have k (m : ℕ) : s (e m) = e (m+1) := by
    have t := Set.mem_range_self (f := e) m
    exact (dif_pos t).trans (by rw [e.injective t.choose_spec])
  have r (i : Q) (b : i ∉ Set.range e) : s i = i := dif_neg b
  refine ⟨s,?_,?_⟩
  · intro x y l
    by_cases t : x ∈ Set.range e
    · obtain ⟨m,rfl⟩ := t
      rw [k] at l
      by_cases v : y ∈ Set.range e
      · obtain ⟨j,rfl⟩ := v
        rw [k] at l
        exact congrArg e (Nat.succ.inj (e.injective l))
      exact (v ⟨_,l.trans (r _ v)⟩).elim
    rw [r _ t] at l
    by_cases v : y ∈ Set.range e
    · obtain ⟨j,rfl⟩ := v
      exact (t ⟨_,(l.trans (k _)).symm⟩).elim
    exact l.trans (r _ v)
  intro h
  obtain ⟨i,t⟩ := h (e 0)
  by_cases b : i ∈ Set.range e
  · obtain ⟨m,rfl⟩ := b
    exact Nat.succ_ne_zero m (e.injective ((k m).symm.trans t))
  exact b ⟨_,t.symm.trans (r _ b)⟩

def Invertible (a : Q → Set X) :=
  ∀ f, Admissible (Set.range a) f → Reversible (Set.range a) Set.univ f

theorem reversible_iff [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (u : ClosedPatterns a) : Invertible a ↔ Finite Q ∧ ¬ Extremes a := by
  constructor
  · intro b
    have c (s) (t : Valid a s) : Function.Bijective s := by
      obtain ⟨f,k⟩ := valid.mp t
      exact (k.invertible d h u).mp (b _ k.admissible)
    constructor
    · by_contra n
      haveI := not_finite_iff_infinite.mp n
      obtain ⟨s,l,m⟩ := omission Q
      exact m (c _ (h.injections u l)).2
    intro p
    obtain ⟨i,j,n⟩ := exists_pair_ne Q
    apply n
    exact (c _ (p.fixed i)).1 rfl
  rintro ⟨r,l⟩ f t
  obtain ⟨s,k⟩ := admissible_iff.mp t
  have b : Function.Injective s := by_contra fun n => l (h.extremes d u k.valid n)
  exact (k.invertible d h u).mpr b.bijective_of_finite

#print axioms omission
#print axioms reversible_iff

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
