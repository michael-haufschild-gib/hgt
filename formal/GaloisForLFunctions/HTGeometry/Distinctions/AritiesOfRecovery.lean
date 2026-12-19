import GaloisForLFunctions.HTGeometry.Distinctions.IndispensableMembers
import GaloisForLFunctions.HTGeometry.Distinctions.SizeOfTheCore
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic

/-!
# The arities of a minimal recovering family

At arity three or higher, any partition into nonzero
regions gives an irredundant family. Forget the outside of
each region. A third region ensures the other languages
cannot certify anything on the private region.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

variable {S T : Set (Loss B)} {I : Type*} {i j k : I} {F : I → Loss B}

def AtLeastThree (I : Type*) := Nonempty I ∧ ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j

theorem no_part (l : x < r) : (forget r).must x = ⊥ := by
  have a := (forget r).below x
  have b := (forget_keeps.mp ((forget r).keeps_must x)).resolve_left (fun t =>
    l.not_ge (t.trans a))
  exact (le_compl_iff_disjoint_right.mp b).eq_bot_of_ge (a.trans l.le)

def byRegion (d : I → B) (i : I) := forget (d i)ᶜ

theorem own_region {d : I → B} (a : AtLeastThree I) (h : SeparateRegions d) (i : I) :
    Own (byRegion d) i (d i) := by
  refine ⟨h.1 i,fun _ t => forget_keeps.mpr (.inr (compl_le_compl t)),fun j n => ?_⟩
  obtain ⟨k,m,l⟩ := a.2 i j
  apply no_part
  exact lt_of_le_of_ne (h.2 i j n.symm).le_compl_right (fun e =>
    h.1 k ((h.2 k i m).eq_bot_of_le ((h.2 k j l).le_compl_right.trans e.ge)))

theorem fills_space {d : I → B} (a : AtLeastThree I) (h : SeparateRegions d)
    (b : IsLUB (Set.range d) ⊤) : MinimalFamily (byRegion d) := by
  apply members.mpr
  refine ⟨recovery_iff.mpr (fun x k => ?_),fun i => ⟨_,own_region a h i⟩⟩
  have t : ⊤ ≤ xᶜ := by
    apply b.2
    rintro _ ⟨i,rfl⟩
    exact (exact_disjoint (own_region a h i).2.1 (k _ (Set.mem_range_self i))).le_compl_right
  exact compl_eq_top.mp (top_unique t)

def addRest (d : I → B) (r : B) (i j : I) := if j = i then d j ⊔ rᶜ else d j

theorem added {d : I → B} (i j : I) (r : B) : d j ≤ addRest d r i j := by
  by_cases n : j = i
  · rw [addRest,if_pos n]; exact le_sup_left
  rw [addRest,if_neg n]

theorem SeparateRegions.add {d : I → B} (h : SeparateRegions d) (k : IsLUB (Set.range d) r) (i : I) :
    SeparateRegions (addRest d r i) ∧ IsLUB (Set.range (addRest d r i)) ⊤ := by
  have t (j) : Disjoint (d j) rᶜ :=
    Disjoint.mono (k.1 (Set.mem_range_self j)) le_rfl disjoint_compl_right
  constructor
  · refine ⟨fun j e => h.1 j (bot_unique ((added i j r).trans e.le)),fun j l n => ?_⟩
    by_cases m : j = i
    · subst j
      rw [addRest,addRest,if_pos rfl,if_neg n.symm]
      exact disjoint_sup_left.mpr ⟨h.2 _ _ n,(t l).symm⟩
    rw [addRest,if_neg m,addRest]
    by_cases s : l = i
    · rw [if_pos s]
      exact disjoint_sup_right.mpr ⟨h.2 _ _ n,t j⟩
    rw [if_neg s]
    exact h.2 _ _ n
  refine ⟨fun _ _ => le_top,fun z m => ?_⟩
  have s : r ≤ z := by
    apply k.2
    rintro _ ⟨j,rfl⟩
    exact (added i j r).trans (m (Set.mem_range_self j))
  have l : addRest d r i i ≤ z := m (Set.mem_range_self i)
  rw [addRest,if_pos rfl] at l
  exact (sup_compl_eq_top (x := r)).ge.trans (sup_le s (le_sup_right.trans l))

theorem realize_regions {d : I → B} (a : AtLeastThree I) (h : SeparateRegions d)
    (k : IsLUB (Set.range d) r) : ∃ F : I → Loss B, MinimalFamily F := by
  obtain ⟨i⟩ := a.1
  obtain ⟨l,m⟩ := h.add k i
  exact ⟨_,fills_space a l m⟩

theorem finite_arity [Finite I] (a : AtLeastThree I) :
    (∃ F : I → Loss B, MinimalFamily F) ↔ ∃ d : I → B, SeparateRegions d := by
  refine ⟨fun ⟨_,h⟩ => h.regions,?_⟩
  rintro ⟨d,h⟩
  letI := Fintype.ofFinite I
  apply realize_regions a h (r := Finset.univ.sup d)
  exact ⟨by rintro _ ⟨i,rfl⟩; exact Finset.le_sup (Finset.mem_univ i),
    fun _ t => Finset.sup_le_iff.mpr fun i _ => t (Set.mem_range_self i)⟩

theorem complete_arity {B : Type*} [CompleteBooleanAlgebra B] (a : AtLeastThree I) :
    (∃ F : I → Loss B, MinimalFamily F) ↔ ∃ d : I → B, SeparateRegions d :=
  ⟨fun ⟨_,h⟩ => h.regions,fun ⟨_,h⟩ => realize_regions a h isLUB_iSup⟩

#print axioms no_part
#print axioms own_region
#print axioms fills_space
#print axioms SeparateRegions.add
#print axioms realize_regions
#print axioms finite_arity
#print axioms complete_arity

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
