import GaloisForLFunctions.HTGeometry.Distinctions.NaturalChangeLaws

/-!
# The law of a single active input

With all sources available, testing one input at a time
forces every input to occur exactly once. This rules out
infinite arity and leaves precisely a choice of order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

def Once (w : List I) := w.Nodup ∧ ∀ i, i ∈ w

theorem once_iff : Once w ↔ ∀ i, w.count i = 1 := by
  rw [Once,List.nodup_iff_count_eq_one]
  exact ⟨fun t i => t.1 i (t.2 i),fun h => ⟨fun i _ => h i,fun i =>
    List.count_pos_iff.mp (by rw [h i]; exact Nat.zero_lt_one)⟩⟩

theorem Once.finite (t : Once w) : Finite I := by
  have e : {i | i ∈ w} = Set.univ := Set.eq_univ_of_forall t.2
  exact Set.finite_univ_iff.mp (e ▸ w.finite_toSet)

theorem unused (n : i ∉ w) (f : X → X) : run (solo i f) w = id := by
  induction w with
  | nil => rfl
  | cons j w h =>
    have e : j ≠ i := fun t => n (List.mem_cons.mpr (Or.inl t.symm))
    rw [run,solo,if_neg e,h (fun k => n (List.mem_cons.mpr (Or.inr k)))]
    rfl

theorem run_once (k : w.count i = 1) (f : X → X) : run (solo i f) w = f := by
  induction w with
  | nil => rw [List.count_nil] at k; contradiction
  | cons j w h =>
    by_cases e : j = i
    · subst j
      rw [List.count_cons_self] at k
      have u : w.count i = 0 := by omega
      rw [run,unused (List.count_eq_zero.mp u),solo,if_pos rfl]; rfl
    rw [List.count_cons_of_ne e] at k
    rw [run,solo,if_neg e,h k]
    rfl

theorem Once.unital (t : Once w) (P : Scope I) : Unital (word P w) :=
  fun _ i f _ => run_once (once_iff.mp t i) f

theorem length_solo (i : I) (w : List I) :
    (run (solo i (List.cons i)) w []).length = w.count i := by
  induction w with
  | nil => rfl
  | cons j w h =>
    by_cases e : j = i
    · subst j
      rw [List.count_cons_self,run,solo,if_pos rfl,Function.comp_apply,List.length_cons,h]
    rw [List.count_cons_of_ne e,run,solo,if_neg e]
    exact h

theorem unital_iff : Unital (word (unrestricted I) w) ↔ Once w := by
  refine ⟨fun h => once_iff.mpr fun i => ?_,fun k => k.unital _⟩
  rw [← length_solo]
  exact congrArg List.length (congrFun (h _ i (List.cons i) trivial) [])

theorem single_use {T : Rule (unrestricted I)} :
    Natural T ∧ Unital T ↔ ∃! w, Once w ∧ word (unrestricted I) w = T := by
  constructor
  · rintro ⟨h,a⟩
    have k := word_of_natural h
    refine ⟨_,⟨unital_iff.mp (by rwa [k]),k⟩,fun v p => ?_⟩
    apply (all_laws I).injective
    exact Subtype.ext (p.2.trans k.symm)
  rintro ⟨w,⟨t,rfl⟩,_⟩
  exact ⟨natural_word _ _,t.unital _⟩

theorem as_listing (F : I → X → X) (u : w.Nodup) :
    Listing F {i | i ∈ w} (run F w) := by
  induction w with
  | nil =>
    rw [show {i | i ∈ ([] : List I)} = ∅ by ext; simp]
    exact Listing.nil
  | cons i w ih =>
    have t := List.nodup_cons.mp u
    rw [show {j | j ∈ i :: w} = insert i {j | j ∈ w} by ext; simp]
    exact Listing.add t.1 (ih t.2)

theorem Once.product (t : Once w) (h : CommutingInvolutions F Set.univ) :
    run F w = move F Set.univ := by
  letI := t.finite
  have k := as_listing F t.1
  rw [show {i | i ∈ w} = Set.univ from Set.eq_univ_of_forall t.2] at k
  exact k.unique (listed _ (Set.toFinite _)) h Set.Subset.rfl

theorem no_order_needed {T : Rule (unrestricted I)} (h : Natural T) (t : Unital T)
    (k : CommutingInvolutions F Set.univ) : T X F trivial = move F Set.univ := by
  obtain ⟨w,⟨m,rfl⟩,_⟩ := single_use.mp ⟨h,t⟩
  exact m.product k

#print axioms once_iff
#print axioms Once.finite
#print axioms run_once
#print axioms unital_iff
#print axioms single_use
#print axioms Once.product
#print axioms no_order_needed

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
