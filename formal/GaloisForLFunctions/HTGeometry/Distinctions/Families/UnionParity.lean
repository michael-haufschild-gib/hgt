import GaloisForLFunctions.HTGeometry.Distinctions.Families.Peeling
import GaloisForLFunctions.HTGeometry.Distinctions.OccupiedHistories
import Mathlib.Data.ZMod.Basic

/-!
# Several union readings on the same unpaired rows

Cancel pairs of rows differing just at i. For each remaining negative S,
union with any positive K and retain the output only when unpaired.
For a rare column some nonempty subset of the inputs is invisible modulo
two under all these readings simultaneously. The proof factors all the
readings through containment in the remaining positives.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {C : Set (Set I)} {i : I} {K S T V : Set I}

/-- Negative rows which refuse insertion of i. -/
def stuck (C : Set (Set I)) (i : I) := {S ∈ negative C i | insert i S ∉ C}

/-- Positive rows which refuse erasure of i. -/
def rigid (C : Set (Set I)) (i : I) := {T ∈ affirmative C i | T \ {i} ∉ C}

theorem rare_unpaired [Finite I] :
    ¬ Abundant C i ↔ (rigid C i).ncard < (stuck C i).ncard := by
  have e : (negative C i \ stuck C i).ncard = (affirmative C i \ rigid C i).ncard := by
    refine Set.ncard_congr (fun S _ => insert i S) ?_ ?_ ?_
    · intro S s
      have a : insert i S ∈ C := by_contra fun n => s.2 ⟨s.1,n⟩
      exact ⟨⟨a,Or.inl rfl⟩,fun p => p.2 (by rw [Set.insert_sdiff_self_of_notMem s.1.2]
                                             exact s.1.1)⟩
    · intro S T s t h
      exact (Set.insert_sdiff_self_of_notMem s.1.2).symm.trans
        ((congrArg (fun R => R \ {i}) h).trans (Set.insert_sdiff_self_of_notMem t.1.2))
    intro T t
    have a : T \ {i} ∈ C := by_contra fun n => t.2 ⟨t.1,n⟩
    have b : insert i (T \ {i}) = T := Set.insert_sdiff_singleton.trans
      (Set.insert_eq_of_mem t.1.2)
    exact ⟨_,⟨⟨a,fun v => v.2 rfl⟩,fun p => p.2 (by rw [b]; exact t.1.1)⟩,b⟩
  have p : stuck C i ⊆ negative C i := fun _ v => v.1
  have q : rigid C i ⊆ affirmative C i := fun _ v => v.1
  have a := Set.ncard_sdiff_add_ncard_of_subset p
  have b := Set.ncard_sdiff_add_ncard_of_subset q
  rw [rare_iff]
  omega

/-- In the image of a fixed union reading, erasure propagates upwards. -/
theorem rigid_below (u : UnionClosed C) (s : S ∈ negative C i)
    (t : S ∪ K ∈ rigid C i) (v : V ∈ affirmative C i)
    (a : K ⊆ V) (b : V ⊆ S ∪ K) : V ∈ rigid C i := by
  have e : S ∪ V = S ∪ K := Set.Subset.antisymm
    (Set.union_subset Set.subset_union_left b)
    (Set.union_subset Set.subset_union_left (a.trans Set.subset_union_right))
  refine ⟨v,fun h => t.2 ?_⟩
  rw [← e,Set.union_sdiff_distrib,Set.sdiff_singleton_eq_self s.2]
  exact u S s.1 _ h

section Parity

variable {X Y : Type*} [Fintype X]

theorem parity_count (w : X → ZMod 2) (D : Set X) :
    Contrast.total w D = ((Contrast.occupied w ∩ D).ncard : ZMod 2) := by
  have a : (Set.toFinite (Contrast.occupied w ∩ D)).toFinset =
      Finset.univ.filter (fun x => x ∈ Contrast.occupied w ∩ D) := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [Set.ncard_eq_toFinset_card,a,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  by_cases m : x ∈ D
  · rw [if_pos m]
    by_cases n : w x = 0
    · exact n.trans (if_neg (fun h => h.1 n)).symm
    exact (one _ n).trans (if_pos ⟨n,m⟩).symm
  rw [if_neg m,if_neg (fun h => m h.2)]

theorem total_fibres [Finite Y] (w : X → ZMod 2) (f : X → Y) (P : Set Y) :
    Contrast.total w (f ⁻¹' P) =
      ∑ y ∈ (Set.toFinite P).toFinset, Contrast.total w {x | f x = y} := by
  simpa only [Contrast.total,Finset.sum_filter,Set.mem_preimage,Set.mem_setOf,
    Set.Finite.mem_toFinset] using
    (Finset.sum_fiberwise_eq_sum_filter Finset.univ (Set.toFinite P).toFinset f w).symm

/-- Any strictly larger input set has a nonzero weight with all the indicated
subset sums zero. Picking a minimal number of inputs bounds its support. -/
theorem silent_weights [Finite Y] {A : Set X} {B : Set Y}
    (h : B.ncard < A.ncard) (read : Y → Set X) :
    ∃ w : X → ZMod 2, (Contrast.occupied w).Nonempty ∧ Contrast.occupied w ⊆ A ∧
      (Contrast.occupied w).ncard ≤ B.ncard + 1 ∧
      ∀ T ∈ B, Contrast.total w (read T) = 0 := by
  obtain ⟨U,l,e⟩ := Set.exists_subset_card_eq (show B.ncard + 1 ≤ A.ncard from h)
  let extend (g : U → ZMod 2) (x : X) := if a : x ∈ U then g ⟨x,a⟩ else 0
  let code (g : U → ZMod 2) (y : B) := Contrast.total (extend g) (read y)
  have fail : ¬ Function.Injective code := by
    intro inj
    have a := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_coe_set_eq,
      Nat.card_coe_set_eq,e] at a
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self B.ncard)).not_ge a
  obtain ⟨g,k,s,n⟩ := Function.not_injective_iff.mp fail
  let w := extend g - extend k
  have m : Contrast.occupied w ⊆ U := by
    intro x r
    by_contra p
    apply r
    simp only [w,Pi.sub_apply,extend,dif_neg p,sub_self]
  refine ⟨w,?_,m.trans l,(Set.ncard_le_ncard m).trans_eq e,?_⟩
  · obtain ⟨x,p⟩ := Function.ne_iff.mp n
    refine ⟨x.val,fun a => p (sub_eq_zero.mp ?_)⟩
    simpa only [w,Pi.sub_apply,extend,dif_pos x.property] using a
  intro T t
  have eq : Contrast.total (extend g) (read T) = Contrast.total (extend k) (read T) :=
    congrFun s ⟨T,t⟩
  refine Eq.trans ?_ (sub_eq_zero.mpr eq)
  unfold Contrast.total
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases p : x ∈ read T
  · simp only [if_pos p,w,Pi.sub_apply]
  simp only [if_neg p,sub_self]

end Parity

section Unions

variable [Fintype I] {w : Set I → ZMod 2}

/-- Containment sums on unpaired positives control the exact output of
every union reading, even for a paired positive probe. -/
theorem silent_unions (u : UnionClosed C) (l : Contrast.occupied w ⊆ stuck C i)
    (q : ∀ T ∈ rigid C i, Contrast.total w (𝒫 T) = 0)
    (k : K ∈ affirmative C i) : ∀ T ∈ rigid C i,
      Contrast.total w {S | S ∪ K = T} = 0 := by
  let f (S : Set I) := S ∪ K
  let D := {T ∈ rigid C i | Contrast.total w {S | f S = T} ≠ 0}
  intro W a
  by_contra b
  obtain ⟨T,⟨t,h⟩,r⟩ := (Set.toFinite D).exists_minimal ⟨W,a,b⟩
  obtain ⟨S,s,m⟩ := Contrast.weight_inside h
  change S ∪ K = T at s
  subst T
  have e : f ⁻¹' (𝒫 (S ∪ K)) = 𝒫 (S ∪ K) :=
    Set.ext fun _ => ⟨fun v => Set.subset_union_left.trans v,
      fun v => Set.union_subset v Set.subset_union_right⟩
  have z := q _ t
  rw [← e,total_fibres,Finset.sum_eq_single (S ∪ K)] at z
  · exact h z
  · intro V v ne
    by_contra p
    obtain ⟨R,a',o⟩ := Contrast.weight_inside p
    change R ∪ K = V at a'
    subst V
    have less : R ∪ K ⊆ S ∪ K := (Set.Finite.mem_toFinset _).mp v
    have v' : R ∪ K ∈ affirmative C i := ⟨u R (l o).1.1 K k.1,Or.inr k.2⟩
    have d := rigid_below u (l m).1 t v' Set.subset_union_right less
    exact ne (Set.Subset.antisymm less (r ⟨d,p⟩ less))
  intro n
  exact (n ((Set.Finite.mem_toFinset _).mpr Set.Subset.rfl)).elim

theorem silent_iff (u : UnionClosed C) (l : Contrast.occupied w ⊆ stuck C i) :
    (∀ T ∈ rigid C i, Contrast.total w (𝒫 T) = 0) ↔
    ∀ K ∈ affirmative C i, ∀ T ∈ rigid C i, Contrast.total w {S | S ∪ K = T} = 0 := by
  refine ⟨fun q _ k => silent_unions u l q k,fun h T t => ?_⟩
  have e : {S | S ∪ T = T} = 𝒫 T := Set.ext fun S =>
    ⟨fun p => Set.subset_union_left.trans (show S ∪ T ⊆ T from (show S ∪ T = T from p).le),
      fun p => Set.union_eq_self_of_subset_left p⟩
  rw [← e]
  exact h _ t.1 _ t

end Unions

variable [Finite I]

/-- Simultaneous parity obstruction of bounded size for all union readings. -/
theorem even_obstruction (u : UnionClosed C) (n : ¬ Abundant C i) :
    ∃ U ⊆ stuck C i, U.Nonempty ∧ U.ncard ≤ (rigid C i).ncard + 1 ∧
      ∀ K ∈ affirmative C i, ∀ T ∈ rigid C i, Even {S ∈ U | S ∪ K = T}.ncard := by
  letI := Fintype.ofFinite I
  obtain ⟨w,m,l,b,q⟩ := silent_weights (rare_unpaired.mp n) (fun T => 𝒫 T)
  refine ⟨_,l,m,b,fun _ k _ t => ?_⟩
  have a := silent_unions u l q k _ t
  rw [parity_count,ZMod.natCast_eq_zero_iff_even] at a
  exact a

/-- A detector can retain any odd number of inputs. -/
theorem abundant_of_odd_unions (u : UnionClosed C)
    (p : ∀ U ⊆ stuck C i, U.Nonempty → U.ncard ≤ (rigid C i).ncard + 1 →
      ∃ K ∈ affirmative C i, ∃ T ∈ rigid C i, ¬ Even {S ∈ U | S ∪ K = T}.ncard) :
    Abundant C i := by
  by_contra n
  obtain ⟨U,l,m,b,d⟩ := even_obstruction u n
  obtain ⟨K,k,T,t,p'⟩ := p U l m b
  exact p' (d K k T t)

/-- Successive private images may use different probes and even reuse an
output from an earlier stage. -/
theorem abundant_of_private_unions (u : UnionClosed C)
    (p : ∀ U ⊆ stuck C i, U.Nonempty → U.ncard ≤ (rigid C i).ncard + 1 →
      ∃ K ∈ affirmative C i, ∃ S ∈ U, S ∪ K ∈ rigid C i ∧
        ∀ R ∈ U, R ∪ K = S ∪ K → R = S) : Abundant C i := by
  by_contra n
  obtain ⟨U,l,m,b,d⟩ := even_obstruction u n
  obtain ⟨K,k,S,s,t,q⟩ := p U l m b
  have e : {R ∈ U | R ∪ K = S ∪ K} = {S} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨s,rfl⟩,fun R r => q R r.1 r.2⟩
  have a := d K k _ t
  rw [e,Set.ncard_singleton] at a
  exact Nat.not_even_one a

#print axioms rare_unpaired
#print axioms rigid_below
#print axioms parity_count
#print axioms total_fibres
#print axioms silent_weights
#print axioms silent_unions
#print axioms silent_iff
#print axioms even_obstruction
#print axioms abundant_of_odd_unions
#print axioms abundant_of_private_unions

end GaloisForLFunctions.HTGeometry.Distinctions.Families
