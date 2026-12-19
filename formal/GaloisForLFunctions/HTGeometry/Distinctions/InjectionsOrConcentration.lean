import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteTables

/-!
# All motions on the two tails

An allowed substitution either keeps the questions distinct
or reads one question everywhere outside fewer than both
cutoffs many exceptions. No intermediate ranks occur.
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

variable {b c n : ℕ}

def Concentrated (s : Q → Q) (k : ℕ) :=
  ∃ i, (s ⁻¹' {i})ᶜ.encard < ↑k

theorem Concentrated.valid (k : Cutoffs a b c) (p : Concentrated s (min b c)) :
    Valid a s := by
  obtain ⟨i,h⟩ := p
  intro U _
  apply (k _).mpr
  by_cases m : i ∈ U
  · have t : (s ⁻¹' U)ᶜ ⊆ (s ⁻¹' {i})ᶜ :=
      fun z n e => n (by rw [Set.mem_preimage,show s z = i from e]; exact m)
    exact .inr ((Set.encard_le_encard t).trans_lt
      (h.trans_le (ENat.coe_le_coe.mpr (min_le_right _ _))))
  have t : s ⁻¹' U ⊆ (s ⁻¹' {i})ᶜ :=
    fun z n e => m ((show s z = i from e) ▸ (show s z ∈ U from n))
  exact .inl ((Set.encard_le_encard t).trans_lt
    (h.trans_le (ENat.coe_le_coe.mpr (min_le_left _ _))))

variable [Infinite Q]

theorem infinite_fibre (d : (Set.range s).Finite) :
    ∃ i, (s ⁻¹' {i}).Infinite := by
  by_contra h
  have e (i) (_ : i ∈ Set.range s) : (s ⁻¹' {i}).Finite := by_contra fun m => h ⟨i,m⟩
  exact Set.infinite_univ ((d.biUnion e).subset fun z _ =>
    Set.mem_iUnion.mpr ⟨s z,Set.mem_iUnion.mpr ⟨Set.mem_range_self z,rfl⟩⟩)

theorem all_substitutions (d : Reduced a) (k : Cutoffs a b c) :
    Valid a s ↔ Function.Injective s ∨ Concentrated s (min b c) := by
  refine ⟨fun t => ?_,fun h =>
    h.elim (k.symmetric.injections k.closed) (Concentrated.valid k)⟩
  by_cases n : Function.Injective s
  · exact .inl n
  right
  obtain ⟨i,m⟩ := infinite_fibre (finite_rank d k.symmetric k.closed k.missing t n)
  have y := (singular d k.symmetric k.closed n).mp t
  have e := (k _).mp (y {i})
  have w := (k _).mp (y ({i} : Set Q)ᶜ)
  rw [Set.preimage_compl,compl_compl] at w
  have r := e.resolve_left fun l => m (Set.finite_of_encard_le_coe l.le)
  have v := w.resolve_right fun l => m (Set.finite_of_encard_le_coe l.le)
  refine ⟨i,?_⟩
  rcases le_total b c with p|p
  · rwa [min_eq_left p]
  rwa [min_eq_right p]

#print axioms Concentrated.valid
#print axioms infinite_fibre
#print axioms all_substitutions

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
