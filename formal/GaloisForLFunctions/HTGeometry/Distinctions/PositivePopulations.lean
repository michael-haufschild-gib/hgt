import GaloisForLFunctions.HTGeometry.Distinctions.AllCompletions

/-!
# Observable places and nonnegative populations

A place is active when the records give more than one answer there.
On a nonnegative population, agreement with one point on a region
forces every occupied record to give exactly the same answers there.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

def active (C : Set (Set I)) := {i | {i} ∈ shattered C}

theorem in_active (a : A ∈ shattered C) : A ⊆ active C :=
  fun _ p => downward a (Set.singleton_subset_iff.mpr p)

theorem active_iff : i ∈ active C ↔
    ∃ S ∈ C, ∃ T ∈ C, i ∈ S ∧ i ∉ T := by
  constructor
  · intro a
    obtain ⟨S,s,k⟩ := a {i}
    obtain ⟨T,t,l⟩ := a ∅
    exact ⟨S,s,T,t,(match_iff.mp k i rfl).mpr rfl,fun u => (match_iff.mp l i rfl).mp u⟩
  rintro ⟨S,s,T,t,p,q⟩ U
  by_cases u : i ∈ U
  · refine ⟨_,s,match_iff.mpr ?_⟩
    rintro _ rfl
    exact iff_of_true p u
  refine ⟨_,t,match_iff.mpr ?_⟩
  rintro _ rfl
  exact iff_of_false q u

theorem frozen (s : S ∈ C) (t : T ∈ C) : T ∈ block entry (active C)ᶜ S :=
  match_iff.mpr fun _ n => ⟨fun u => by_contra fun k => n (active_iff.mpr ⟨_,t,_,s,u,k⟩),
    fun u => by_contra fun k => n (active_iff.mpr ⟨_,s,_,t,u,k⟩)⟩

theorem subcube (s : S ∈ C) :
    active C ∈ shattered C ↔ C = block entry (active C)ᶜ S := by
  refine ⟨fun a => Set.Subset.antisymm (fun _ t => frozen s t) ?_,fun e =>
    fixed_shatters ⟨S,e.ge⟩⟩
  intro T t
  obtain ⟨U,u,k⟩ := a T
  have e : U = T := Set.ext fun i => by
    by_cases p : i ∈ active C
    · exact match_iff.mp k _ p
    exact (match_iff.mp (frozen s u) _ p).trans (match_iff.mp t _ p).symm
  exact e ▸ u

theorem vacuous (s : S ∈ C) : (∅ : Set I) ∈ shattered C :=
  fun _ => ⟨S,s,fun _ h => h.elim⟩

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

theorem point_empty (S : Set I) (r : R) : moment (pointMass S r) ∅ = r := by
  rw [moment,point_total,if_pos (show S ∈ block entry ∅ ∅ from fun _ h => h.elim)]

theorem point_entry (S : Set I) (r : R) (i : I) :
    moment (pointMass S r) {i} = if i ∈ S then 0 else r := by
  simp [moment,point_total,match_iff,ite_not]

theorem mass_ne_zero (t : moment w ∅ ≠ 0) : ∃ S, w S ≠ 0 := by
  by_contra n
  have e : w = 0 := funext fun S => by_contra fun h => n ⟨S,h⟩
  exact t (by rw [e,moment_zero])

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

def Positive {R : Type*} [Zero R] [LE R] (w : Set I → R) := ∀ S, 0 ≤ w S

omit [Fintype I] [IsOrderedAddMonoid R] in
theorem point_positive (S : Set I) (t : 0 ≤ r) : Positive (pointMass S r) := by
  intro T
  unfold pointMass
  split
  · exact t
  exact le_rfl

omit [Fintype I] in
theorem Positive.add (s : Positive w) (t : Positive v) : Positive (w+v) :=
  fun T => add_nonneg (s T) (t T)

theorem Positive.interval (s : Positive w) (A : Set I) :
    0 ≤ moment w A ∧ moment w A ≤ moment w ∅ := by
  constructor
  · apply Finset.sum_nonneg
    intro S _
    split
    · exact s S
    exact le_rfl
  apply Finset.sum_le_sum
  intro S _
  have k : S ∈ block entry ∅ ∅ := fun _ h => h.elim
  rw [if_pos k]
  split
  · exact le_rfl
  exact s S

theorem Positive.absent (s : Positive w) (k : total w H = 0)
    (a : T ∈ H) : w T = 0 := by
  have t (S : Set I) (_ : S ∈ Finset.univ) : 0 ≤ if S ∈ H then w S else 0 := by
    split
    · exact s S
    exact le_rfl
  simpa only [if_pos a] using (Finset.sum_eq_zero_iff_of_nonneg t).mp k T (Finset.mem_univ _)

theorem Positive.concentrated (s : Positive w) (k : Agree w (pointMass S r) A)
    (t : w T ≠ 0) : T ∈ block entry A S := by
  by_contra n
  have o : S ∉ block entry A T := fun h => n (fun i a => (entry i).symm (h _ a))
  exact t (s.absent ((k T).trans ((point_total _ _ _).trans (if_neg o)))
    (show T ∈ block entry A T from fun _ _ => (entry _).refl _))

def PositiveGlue (C H : Set (Set I)) (R : Type*) [AddCommGroup R] [LinearOrder R] :=
  ∀ z : Set I → Set I → R, Compatible C H z → (∀ A ∈ H, Positive (z A)) →
    ∃ w, Joint C H z w ∧ Positive w

#print axioms active_iff
#print axioms frozen
#print axioms subcube
#print axioms point_entry
#print axioms Positive.interval
#print axioms Positive.absent
#print axioms Positive.concentrated

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
