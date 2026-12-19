import GaloisForLFunctions.HTGeometry.Distinctions.Relabelling
import GaloisForLFunctions.HTGeometry.Distinctions.ChangeFibres

/-!
# When does the full order already know the least changes?

The sharp threshold for forgetting locality is four readings.
A shear moving one two-place difference to a four-place difference
preserves the entire order of experiments, including incidence
at both extremes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

namespace Change

def shear (i : I) (v d : Change I) := if i ∈ d.val then d + v else d

theorem shear_add (i : I) (v x y : Change I) :
    shear i v (x+y) = shear i v x + shear i v y := by
  unfold shear
  rw [add_val,mem_toggle]
  by_cases j : i ∈ x.val <;> by_cases k : i ∈ y.val
  · rw [if_neg (not_not.mpr (iff_of_true j k)),if_pos j,if_pos k,
      add_add_add_comm,twice,add_zero]
  · rw [if_pos (fun t => k (t.mp j)),if_pos j,if_neg k,add_right_comm]
  · rw [if_pos (fun t => j (t.mpr k)),if_neg j,if_pos k,add_assoc]
  rw [if_neg (not_not.mpr (iff_of_false j k)),if_neg j,if_neg k]

theorem shear_involutive {i : I} {v : Change I} (k : i ∉ v.val) :
    Function.Involutive (shear i v) := by
  intro d
  by_cases t : i ∈ d.val
  · have w : i ∈ (d+v).val := by rw [add_val,mem_toggle]; exact fun g => k (g.mp t)
    rw [show shear i v d = d+v from if_pos t,shear,if_pos w,add_assoc,twice,add_zero]
  rw [show shear i v d = d from if_neg t,shear,if_neg t]

def transvection {i : I} {v : Change I} (k : i ∉ v.val) : Change I ≃+ Change I :=
  ⟨Function.Involutive.toPerm _ (shear_involutive k),shear_add _ _⟩

theorem one_step {x y : Change I} (i : I) (a : i ∈ x.val) (b : i ∈ y.val) :
    ∃ T : Change I ≃+ Change I, T x = y := by
  have v : i ∉ (x+y).val := fun w => w (iff_of_true a b)
  refine ⟨transvection v,?_⟩
  change shear i (x+y) x = y
  rw [shear,if_pos a,← add_assoc,twice,zero_add]

theorem transitive {x y : Change I} (s : x ≠ 0) (t : y ≠ 0) :
    ∃ T : Change I ≃+ Change I, T x = y := by
  obtain ⟨i,a⟩ := (Set.nonempty_iff_ne_empty.mpr fun n => s (Subtype.ext n) : x.val.Nonempty)
  obtain ⟨j,b⟩ := (Set.nonempty_iff_ne_empty.mpr fun n => t (Subtype.ext n) : y.val.Nonempty)
  by_cases e : i = j
  · subst j; exact one_step i a b
  have p : i ∈ (link i j).val := by rw [link_val e]; exact .inl rfl
  have q : j ∈ (link i j).val := by rw [link_val e]; exact .inr rfl
  obtain ⟨T,u⟩ := one_step i a p
  obtain ⟨R,w⟩ := one_step j q b
  exact ⟨T.trans R,(congrArg R u).trans w⟩

theorem small {d : Change I} [Finite I] (w : Nat.card I ≤ 3) :
    d.val.ncard = 2 ↔ d ≠ 0 := by
  refine ⟨elementary_nonzero,fun n => ?_⟩
  have k : d.val.ncard ≠ 0 := fun e =>
    n (Subtype.ext ((Set.ncard_eq_zero d.property.1).mp e))
  have z := Set.ncard_le_ncard (Set.subset_univ d.val)
  rw [Set.ncard_univ] at z
  obtain ⟨_,p⟩ := d.property.2
  omega

end Change

variable (h : Completes C) (a : C.Nonempty)

theorem all_changes {x y : Change I} (s : x ≠ 0) (t : y ≠ 0) :
    ∃ f : FamilyOrder C ≃o FamilyOrder C, induced h a h a f x = y := by
  obtain ⟨T,e⟩ := Change.transitive s t
  exact ⟨implement h a h a T,by rw [induced_implement,e]⟩

include h a in
theorem visibility_threshold :
    (∀ f : FamilyOrder C ≃o FamilyOrder C, Respects f) ↔
      Finite I ∧ Nat.card I ≤ 3 := by
  constructor
  · intro k
    rw [← unique_iff]
    have z (N : Remaining I) : N.val = {∅} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr N.property.1.1.1)
      intro D d
      apply Set.mem_singleton_iff.mpr
      by_contra n
      have r := N.property.1.2 d
      obtain ⟨i,j,m,_⟩ := contains_pair r (Set.nonempty_iff_ne_empty.mpr n)
      have p : (Change.link i j).val.ncard = 2 := by rw [Change.link_val m,Set.ncard_pair m]
      obtain ⟨f,e⟩ := all_changes h a (y := ⟨D,r⟩) (elementary_nonzero p)
        (fun c => n (congrArg Subtype.val c))
      have g := (((respects_iff h a h a f).mp (k f) _).mp p)
      rw [e] at g
      have t := (reduced_iff.mp N.property).2 D d n
      change D.ncard = 2 at g
      omega
    exact ⟨fun N W => Subtype.ext ((z N).trans (z W).symm)⟩
  rintro ⟨_,w⟩ f
  rw [respects_iff h a h a f]
  intro d
  rw [Change.small w,Change.small w,Ne,Ne,← map_zero (induced h a h a f),
    (induced h a h a f).injective.eq_iff,map_zero]

#print axioms Change.shear_involutive
#print axioms Change.transvection
#print axioms Change.one_step
#print axioms Change.transitive
#print axioms all_changes
#print axioms visibility_threshold

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
