import GaloisForLFunctions.HTGeometry.Distinctions.ResidualClasses

/-!
# Exact parameter space above one family of least changes

The free parameter on the blocks is any space of finite even
sets whose nonzero members have size at least four. Every such
parameter gives one family of visible changes, with no repetitions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}
variable {J H : Type*} {r : Setoid I}

abbrev Above (C : Set (Set I)) (r : Setoid I) :=
  {M : Set (Set I) // M ∈ Catalog C ∧ least M = edges r}

theorem complement_twice {A : Set (Set I)} (u : K ⊆ A) :
    A \ (A \ K) = K :=
  Set.ext fun _ => ⟨fun h => by_contra fun m => h.2 ⟨h.1,m⟩,
    fun h => ⟨u h,fun t => t.2 h⟩⟩

theorem underlying (h : Completes C) (a : C.Nonempty) {r : Setoid I}
    (M : Above C r) : legal (evenFinite I \ M.val) ∧ partition (evenFinite I \ M.val) = r := by
  obtain ⟨K,k,t,u⟩ := (classification h a).mp M.property.1
  have v := M.property.2
  rw [u,least_eq k] at v
  rw [u,complement_twice t]
  exact ⟨⟨k,t⟩,edges_injective v⟩

def parameters (h : Completes C) (a : C.Nonempty) (r : Setoid I) :
    Above C r ≃ {K // legal K ∧ partition K = r} where
  toFun M := ⟨_,underlying h a M⟩
  invFun K := ⟨_,of_legal h a K.property.1,
    (least_eq K.property.1.1).trans (congrArg edges K.property.2)⟩
  left_inv M := by
    obtain ⟨K,_,_,u⟩ := (classification h a).mp M.property.1
    exact Subtype.ext (complement_twice (show M.val ⊆ evenFinite I by
      rw [u]; exact Set.sdiff_subset))
  right_inv K := Subtype.ext (complement_twice K.property.1.2)

abbrev Remaining (J : Type*) := {N : Set (Set J) // Reduced N}

def choicesAbove (h : Completes C) (a : C.Nonempty) (r : Setoid I) :
    Above C r ≃ Remaining (Quotient r) := (parameters h a r).trans (residual r)

theorem choicesAbove_at (h : Completes C) (a : C.Nonempty) {N : Remaining (Quotient r)} :
    D ∈ ((choicesAbove h a r).symm N).val ↔
      D ∈ evenFinite I ∧ oddImage (Quotient.mk r) D ∉ N.val :=
  ⟨fun v => ⟨v.1,fun u => v.2 ⟨v.1,u⟩⟩,fun v => ⟨v.1,fun u => v.2 u.2⟩⟩

theorem reduced_iff :
    Reduced K ↔ legal K ∧ ∀ D ∈ K, D ≠ ∅ → 4 ≤ D.ncard := by
  constructor
  · rintro ⟨k,q⟩
    refine ⟨k,fun D d n => ?_⟩
    have w : D.ncard ≠ 0 := mt (Set.ncard_eq_zero (k.2 d).1).mp n
    have t : D.ncard ≠ 2 := by
      intro e
      obtain ⟨i,j,b,rfl⟩ := Set.ncard_eq_two.mp e
      exact b (q i j (by rw [Maps.singleton_sum b]; exact d))
    obtain ⟨_,r⟩ := (k.2 d).2
    omega
  rintro ⟨k,h⟩
  refine ⟨k,fun i j d => by_contra fun n => ?_⟩
  rw [Maps.singleton_sum n] at d
  have t := h _ d (Set.nonempty_iff_ne_empty.mp ⟨i,.inl rfl⟩)
  rw [Set.ncard_pair n] at t
  exact (by decide : ¬ (4:ℕ) ≤ 2) t

theorem line {D : Set I} (d : D ∈ evenFinite I) (w : 4 ≤ D.ncard) :
    Reduced ({∅,D} : Set (Set I)) := by
  rw [reduced_iff]
  refine ⟨⟨⟨.inl rfl,?_⟩,?_⟩,?_⟩
  · intro S T i j
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j
    rcases i with rfl|rfl <;> rcases j with rfl|rfl <;>
      simp only [toggle_zero,zero_toggle,toggle_same,Set.mem_insert_iff,
        Set.mem_singleton_iff,true_or,or_true]
  · intro E e
    rcases Set.mem_insert_iff.mp e with rfl|u
    · exact (evenLinear I).1
    rwa [Set.mem_singleton_iff.mp u]
  intro E e n
  rwa [(Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp e).resolve_left n))]

def trivialSpace (I : Type*) : Remaining I :=
  ⟨{∅},reduced_iff.mpr ⟨⟨(zero_law I).1,Set.singleton_subset_iff.mpr (evenLinear I).1⟩,
    fun _ d n => (n d).elim⟩⟩

theorem unique_iff : Subsingleton (Remaining I) ↔ Finite I ∧ Nat.card I ≤ 3 := by
  constructor
  · intro b
    have no (S : Set I) (i : S.ncard = 4) : False := by
      have q := i
      obtain ⟨x,y,z,w,_,_,_,_,_,_,rfl⟩ := Set.ncard_eq_four.mp i
      have t : ({x,y,z,w} : Set I) ∈ evenFinite I :=
        ⟨(((Set.finite_singleton _).insert _).insert _).insert _,by rw [q]; exact ⟨2,rfl⟩⟩
      have e : ({∅,{x,y,z,w}} : Set (Set I)) = {∅} :=
        congrArg Subtype.val (b.allEq (⟨_,line t q.ge⟩ : Remaining I) (trivialSpace I))
      have u : ({x,y,z,w} : Set I) = ∅ := Set.mem_singleton_iff.mp
        (show ({x,y,z,w} : Set I) ∈ ({∅} : Set (Set I)) by rw [← e]; exact .inr rfl)
      exact (Set.nonempty_iff_ne_empty.mp ⟨x,.inl rfl⟩) u
    have f : (Set.univ : Set I).Finite := by
      by_contra k
      obtain ⟨S,_,_,i⟩ := Set.Infinite.exists_subset_ncard_eq k 4
      exact no S i
    haveI : Finite I := Set.finite_univ_iff.mp f
    refine ⟨this,?_⟩
    by_contra g
    have q : 4 ≤ (Set.univ : Set I).ncard := by rw [Set.ncard_univ]; omega
    obtain ⟨S,_,i⟩ := Set.exists_subset_card_eq q
    exact no S i
  rintro ⟨f,m⟩
  have eq (N : Remaining I) : N.val = {∅} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr N.property.1.1.1)
    intro D d
    apply Set.mem_singleton_iff.mpr
    by_contra n
    have k := (reduced_iff.mp N.property).2 D d n
    have w := Set.ncard_le_ncard (Set.subset_univ D) (Set.toFinite _)
    rw [Set.ncard_univ] at w
    omega
  exact ⟨fun M N => Subtype.ext ((eq M).trans (eq N).symm)⟩

theorem sharp_boundary (h : Completes C) (a : C.Nonempty) (r : Setoid I) :
    Subsingleton (Above C r) ↔ Finite (Quotient r) ∧ Nat.card (Quotient r) ≤ 3 := by
  rw [← unique_iff]
  let e := choicesAbove h a r
  exact ⟨fun t => ⟨fun x y => e.symm.injective (t.allEq _ _)⟩,
    fun t => ⟨fun x y => e.injective (t.allEq _ _)⟩⟩

#print axioms parameters
#print axioms choicesAbove
#print axioms choicesAbove_at
#print axioms reduced_iff
#print axioms line
#print axioms unique_iff
#print axioms sharp_boundary

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
