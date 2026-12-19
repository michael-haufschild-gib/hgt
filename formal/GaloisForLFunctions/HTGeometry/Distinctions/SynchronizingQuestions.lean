import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeFromCounts

/-!
# Collapsing arbitrary finite lists of questions

Once an allowed substitution identifies two questions,
symmetry lets one synchronize any finite collection.
This argument also applies when the table is infinite.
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

theorem Symmetric.place (h : Symmetric a) (n : i ≠ j) (m : p ≠ q) :
    ∃ t, Valid a t ∧ t i = p ∧ t j = q := by
  have b : p ≠ swap i p j := fun e => n ((swap i p).injective
    ((swap_apply_left i p).trans e))
  refine ⟨_,(h (swap i p j) q).comp (h i p),?_,?_⟩
  · rw [Function.comp_apply,swap_apply_left,swap_apply_of_ne_of_ne b m]
  rw [Function.comp_apply,swap_apply_left]

theorem Symmetric.merge (h : Symmetric a) (l : Valid a s) (n : ¬ Function.Injective s)
    (i j : Q) : ∃ t, Valid a t ∧ t i = t j := by
  by_cases e : i = j
  · exact ⟨s,l,congrArg _ e⟩
  unfold Function.Injective at n
  push Not at n
  obtain ⟨p,q,b,c⟩ := n
  obtain ⟨t,m,u,v⟩ := h.place e c
  exact ⟨_,l.comp m,by rw [Function.comp_apply,Function.comp_apply,u,v,b]⟩

theorem Symmetric.synchronize (h : Symmetric a) (l : Valid a s) (n : ¬ Function.Injective s)
    (b : U.Finite) (i : Q) : ∃ t, Valid a t ∧ ∀ j ∈ U, t j = i := by
  induction U,b using Set.Finite.induction_on with
  | empty => exact ⟨s,l,fun _ z => z.elim⟩
  | @insert j U _ _ ih =>
    obtain ⟨t,r,c⟩ := ih
    obtain ⟨w,y,z⟩ := h.merge l n (t j) i
    refine ⟨_,(h (w i) i).comp (y.comp r),?_⟩
    rintro p (rfl|d)
    · rw [Function.comp_apply,Function.comp_apply,z,swap_apply_left]
    rw [Function.comp_apply,Function.comp_apply,c _ d,swap_apply_left]

def Extremes (a : Q → Set X) := Pattern a ∅ ∧ Pattern a Set.univ

theorem Extremes.fixed (h : Extremes a) (i : Q) : Valid a (fun _ => i) := by
  intro U _
  by_cases m : i ∈ U
  · have e : (fun _ : Q => i) ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun _ => m
    rw [e]
    exact h.2
  have e : (fun _ : Q => i) ⁻¹' U = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ => m
  rw [e]
  exact h.1

/-- Membership can be decided by its restrictions to finite sets. -/
def ClosedPatterns (a : Q → Set X) :=
  ∀ U : Set Q, (∀ V : Set Q, V.Finite → ∃ T, Pattern a T ∧
    ∀ i ∈ V, i ∈ T ↔ i ∈ U) → Pattern a U

theorem finite_closed [Finite Q] (a : Q → Set X) : ClosedPatterns a := by
  intro U h
  obtain ⟨T,p,t⟩ := h _ Set.finite_univ
  exact (Set.ext fun i => t i (Set.mem_univ i)) ▸ p

theorem Symmetric.extremes [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (c : ClosedPatterns a) (l : Valid a s) (n : ¬ Function.Injective s) : Extremes a := by
  obtain ⟨i,j,b⟩ := exists_pair_ne Q
  obtain ⟨U,t,u,v⟩ := h.oriented d b
  constructor
  · apply c
    intro V p
    obtain ⟨g,k,m⟩ := h.synchronize l n p j
    exact ⟨_,k _ t,fun r y => iff_of_false (by rw [Set.mem_preimage,m r y]; exact v)
      (Set.notMem_empty _)⟩
  apply c
  intro V p
  obtain ⟨g,k,m⟩ := h.synchronize l n p i
  exact ⟨_,k _ t,fun r y => iff_of_true (by rw [Set.mem_preimage,m r y]; exact u)
    (Set.mem_univ _)⟩

#print axioms Symmetric.place
#print axioms Symmetric.merge
#print axioms Symmetric.synchronize
#print axioms Extremes.fixed
#print axioms finite_closed
#print axioms Symmetric.extremes

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
