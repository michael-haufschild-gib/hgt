import GaloisForLFunctions.HTGeometry.Distinctions.FourPositionsOnly

/-!
# A test on entire rows of a finite table

Record multiplicities and sets of values without naming
any pair. Each multiplicity class must occur in full or
be absent. Some row of already available values must be
absent. Three or more columns require a nonconstant row
with a repeat. Four columns have one further condition.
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


def whole (r : Set (Sample X Z) → W) (x : X) : decoded r → Z := fun i => family r i x

def FullCounts (r : Set (Sample X Z) → W) :=
  ∀ (x : X) (z : decoded r → Z), SameCounts z (whole r x) → z ∈ Set.range (whole r)

def Omission (r : Set (Sample X Z) → W) :=
  ∃ (x : X) (z : decoded r → Z), Set.range z ⊆ Set.range (whole r x) ∧
    z ∉ Set.range (whole r)

theorem FullCounts.counted (h : FullCounts r) : Counted r := by
  suffices AllSwaps r from this.counted
  intro i j x
  let e : Equiv.Perm (decoded r) := ⟨_,_,switch_cancel i j,switch_cancel i j⟩
  obtain ⟨y,w⟩ := h x (whole r x ∘ switch i j)
    ((rearrangement _ _).mpr ⟨e,fun _ => rfl⟩)
  exact ⟨y,fun k => congrFun w k⟩

theorem Omission.down (h : ¬Omission r) : Downward r := by
  intro x R _ z a
  let v : decoded r → Z := fun i => if l : i ∈ R then z ⟨_,l⟩ else whole r x i
  have g : v ∈ Set.range (whole r) := by
    by_contra t
    refine h ⟨x,v,?_,t⟩
    rintro _ ⟨i,rfl⟩
    by_cases l : i ∈ R
    · rw [show v i = z ⟨_,l⟩ from dif_pos l]
      obtain ⟨j,p⟩ := a (Set.mem_range_self (f := z) ⟨_,l⟩)
      exact ⟨j,p⟩
    exact ⟨i,by unfold v; rw [dif_neg l]⟩
  obtain ⟨y,w⟩ := g
  exact ⟨y,fun i m => (congrFun w i).trans (dif_neg m),
    fun i => (congrFun w i).trans (dif_pos i.property)⟩

variable [Finite (decoded r)]

theorem Counted.full (h : Counted r) : FullCounts r := by
  intro x z q
  obtain ⟨e,a⟩ := (rearrangement _ _).mp q
  obtain ⟨y,m⟩ := h.swaps.arrange (u := id) (fun _ _ t => t) e.injective x
  exact ⟨y,funext fun i => (m i).trans (a i)⟩

theorem Downward.no_omission (h : Downward r) : ¬ Omission r := by
  rintro ⟨x,z,a,n⟩
  apply n
  let v : ↥(Set.univ : Set (decoded r)) → Z := fun i => z i
  have m : Set.range v ⊆ Set.range (chart r x Set.univ) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,l⟩ := a (Set.mem_range_self i.val)
    exact ⟨⟨j,Set.mem_univ _⟩,l⟩
  obtain ⟨y,_,b⟩ := h x Set.univ Set.finite_univ v m
  exact ⟨y,funext fun i => b ⟨i,Set.mem_univ _⟩⟩

theorem finite_multiplicity [Nontrivial (decoded r)] (h : Adequate r) :
    ExchangeLaw r ↔ Faithful (family r) ∧ FullCounts r ∧ Omission r ∧ Shape r := by
  rw [multiplicity_test h]
  constructor
  · rintro ⟨m,c,d,t⟩
    exact ⟨m,c.full,by_contra fun n => d (Omission.down n),c.swaps.shape.mp t⟩
  rintro ⟨m,c,d,t⟩
  exact ⟨m,c.counted,fun l => l.no_omission d,c.counted.swaps.shape.mpr t⟩

#print axioms FullCounts.counted
#print axioms Omission.down
#print axioms Counted.full
#print axioms Downward.no_omission
#print axioms finite_multiplicity

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
