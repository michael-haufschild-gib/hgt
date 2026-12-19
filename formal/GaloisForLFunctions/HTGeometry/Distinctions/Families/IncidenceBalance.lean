import GaloisForLFunctions.HTGeometry.Distinctions.Families.CircularIntervals
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A boundary formula for the number of affirmative answers

The cycle on a set of columns can depend on every answer outside them.
Pair all marked negative answers in the Boolean cube with marked
affirmative answers, then restrict to an arbitrary observed table.
Only pairs with one missing row contribute to the imbalance.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {K B S T : Set I} {C : Set (Set I)} {π : Set I → Equiv.Perm I}

/-- Fix every answer outside the chosen columns. -/
def fibre (C : Set (Set I)) (K B : Set I) := {S ∈ C | S \ K = B}

/-- One cyclic order per exterior. -/
def Orders (K : Set I) (π : Set I → Equiv.Perm I) := ∀ B, (π B).IsCycleOn K

/-- The cycle is read from the unchanged exterior of the input. -/
def Pairing (K : Set I) (π : Set I → Equiv.Perm I) (p q : I × Set I) :=
  Passage K (π (p.2 \ K)) p.1 p.2 q.1 q.2

def yes (C : Set (Set I)) (K : Set I) : Set (I × Set I) :=
  {p | p.1 ∈ K ∧ p.2 ∈ C ∧ p.1 ∈ p.2}

def no (C : Set (Set I)) (K : Set I) : Set (I × Set I) :=
  {p | p.1 ∈ K ∧ p.2 ∈ C ∧ p.1 ∉ p.2}

/-- Sources of pairs whose target row is observed, including unobserved sources. -/
def sources (C : Set (Set I)) (K : Set I) (π : Set I → Equiv.Perm I) :=
  {p | ∃ q, Pairing K π p q ∧ q.2 ∈ C}

/-- Observed negative marks with missing affirmative partners. -/
def exits (C : Set (Set I)) (K : Set I) (π : Set I → Equiv.Perm I) :=
  no C K \ sources C K π

/-- Missing negative marks with observed affirmative partners. -/
def entries (C : Set (Set I)) (K : Set I) (π : Set I → Equiv.Perm I) :=
  sources C K π \ no C K

/-- A count at one column, without choosing an enumeration. -/
def frequency (C : Set (Set I)) (i : I) := {S ∈ C | i ∈ S}.ncard

def Abundant (C : Set (Set I)) (i : I) := C.ncard ≤ 2 * frequency C i

def UnionClosed (C : Set (Set I)) := ∀ S ∈ C, ∀ T ∈ C, S ∪ T ∈ C

variable [Finite I]

private theorem sources_count (h : Orders K π) :
    (sources C K π).ncard = (yes C K).ncard := by
  have t (p) (a : p ∈ sources C K π) : ∃ q, Pairing K π p q ∧ q.2 ∈ C := a
  choose f b c using t
  refine Set.ncard_congr f (fun p a =>
    ⟨(b p a).ends.2.2.1,c p a,(b p a).ends.2.2.2⟩) ?_ ?_
  · intro p q a d e
    have u := b p a
    have v := b q d
    unfold Pairing at u v
    rw [e] at u
    rw [← u.exterior] at u
    rw [← v.exterior] at v
    obtain ⟨r,s⟩ := u.unique v (h _)
    exact Prod.ext r s
  rintro ⟨y,T⟩ ⟨u,w,z⟩
  obtain ⟨x,S,a⟩ := Passage.exists_start (h (T \ K)) u z
  have r : Pairing K π (x,S) (y,T) := by
    change Passage K (π (S \ K)) x S y T
    rw [← a.exterior]; exact a
  have d : (x,S) ∈ sources C K π := ⟨_,r,w⟩
  obtain ⟨m,n⟩ := (b _ d).determined r (h _)
  exact ⟨_,d,Prod.ext m n⟩

private theorem boundary {α : Type*} [Finite α] (A B : Set α) :
    A.ncard + (B \ A).ncard = B.ncard + (A \ B).ncard := by
  have split (X Y : Set α) : (X \ Y).ncard + (X ∩ Y).ncard = X.ncard := by
    have d : Disjoint (X \ Y) (X ∩ Y) :=
      Set.disjoint_left.mpr fun _ a b => a.2 b.2
    rw [← Set.ncard_union_eq d,Set.sdiff_union_inter]
  have a := split A B
  have b := split B A
  rw [Set.inter_comm B A] at b
  omega

/-- Signed boundary of the restricted pairing, with no closure assumption. -/
theorem balance (C : Set (Set I)) (h : Orders K π) :
    (no C K).ncard + (entries C K π).ncard =
      (yes C K).ncard + (exits C K π).ncard := by
  unfold entries exits
  rw [← sources_count h]
  exact boundary _ _

/-- All pairings stay inside precisely when every fibre admits elementary growth. -/
theorem no_exits (h : Orders K π) (p : K.Nonempty) :
    exits C K π = ∅ ↔ ∀ B, Growth (fibre C K B) K (π B) := by
  constructor
  · intro e B
    refine (growth_iff (h B) p).mpr ?_
    rintro x S y T a ⟨s,r⟩
    have t : (x,S) ∈ sources C K π := by
      by_contra k
      exact Set.eq_empty_iff_forall_notMem.mp e _ ⟨⟨a.ends.1,s,a.ends.2.1⟩,k⟩
    obtain ⟨q,b,v⟩ := t
    change Passage K (π (S \ K)) x S q.1 q.2 at b
    rw [r] at b
    exact ⟨(b.determined a (h B)).2 ▸ v,a.exterior.trans r⟩
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,S⟩ ⟨⟨u,s,n⟩,m⟩
  obtain ⟨y,T,t,a⟩ := (g (S \ K)).exists_passage (h _) ⟨s,rfl⟩ u n
  exact m ⟨(y,T),a,t.1⟩

/-- No incoming boundary is equivalent to the same growth law on complemented
rows with the opposite cyclic order. In original answers this is 011 to 001
and erasure of a full circle. -/
theorem no_entries (h : Orders K π) (p : K.Nonempty) :
    entries C K π = ∅ ↔
      ∀ B, Growth {S | Sᶜ ∈ fibre C K B} K (π B)⁻¹ := by
  constructor
  · intro e B
    refine (growth_iff (h B).inv p).mpr ?_
    rintro x S y T a ⟨s,r⟩
    have b : Passage K (π B) y Tᶜ x Sᶜ := by simpa only [inv_inv] using a.reverse
    have w := b.exterior.symm.trans r
    have d : Pairing K π (y,Tᶜ) (x,Sᶜ) := by
      change Passage K (π (Tᶜ \ K)) y Tᶜ x Sᶜ
      rw [w]; exact b
    have t : (y,Tᶜ) ∈ no C K := by
      by_contra k
      exact Set.eq_empty_iff_forall_notMem.mp e _ ⟨⟨_,d,s⟩,k⟩
    exact ⟨t.2.1,w⟩
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,S⟩ ⟨⟨⟨y,T⟩,a,t⟩,m⟩
  change Passage K (π (S \ K)) x S y T at a
  have u : Tᶜᶜ ∈ fibre C K (S \ K) := by rw [compl_compl]; exact ⟨t,a.exterior⟩
  have s : Sᶜᶜ ∈ fibre C K (S \ K) :=
    (growth_iff (h _).inv p).mp (g _) _ _ _ _ a.reverse u
  rw [compl_compl] at s
  exact m ⟨a.ends.1,s.1,a.ends.2.1⟩

/-- At equality every permitted elementary insertion has its reverse. -/
theorem equality (h : Orders K π) (p : K.Nonempty)
    (g : ∀ B, Growth (fibre C K B) K (π B)) :
    (yes C K).ncard = (no C K).ncard ↔
      ∀ B, Growth {S | Sᶜ ∈ fibre C K B} K (π B)⁻¹ := by
  have t := balance C h
  rw [(no_exits h p).mpr g,Set.ncard_empty] at t
  rw [← no_entries h p,← Set.ncard_eq_zero]
  omega

/-- Counting by columns instead of marked rows. -/
theorem columns (C : Set (Set I)) (K : Set I) [Fintype K] :
    (yes C K).ncard = ∑ i : K, frequency C i := by
  let F (i : K) := {S ∈ C | i.val ∈ S}
  let e : yes C K ≃ ((i : K) × F i) :=
    { toFun := fun p => ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩⟩
      invFun := fun q => ⟨(q.1.val,q.2.val),q.1.property,q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => Nat.card_coe_set_eq (F i)

theorem total (C : Set (Set I)) (K : Set I) :
    (yes C K).ncard + (no C K).ncard = K.ncard * C.ncard := by
  have d : Disjoint (yes C K) (no C K) :=
    Set.disjoint_left.mpr fun _ a b => b.2.2 a.2.2
  have u : yes C K ∪ no C K = K ×ˢ C := by
    refine Set.ext fun i => ⟨?_,fun q => ?_⟩
    · exact fun w => w.elim (fun a => ⟨a.1,a.2.1⟩) (fun b => ⟨b.1,b.2.1⟩)
    by_cases v : i.1 ∈ i.2
    · exact Or.inl ⟨q.1,q.2,v⟩
    exact Or.inr ⟨q.1,q.2,v⟩
  rw [← Set.ncard_union_eq d,u,Set.ncard_prod]

/-- Uniform shortfall at the columns imposes an additive cost per column
on every system of cyclic orders, even if many moves fail. -/
theorem deficit (h : Orders K π) {r : ℕ}
    (d : ∀ i ∈ K, 2 * frequency C i + r ≤ C.ncard) :
    (entries C K π).ncard + K.ncard * r ≤ (exits C K π).ncard := by
  letI := Fintype.ofFinite K
  have t := Finset.sum_le_sum (s := Finset.univ) fun i : K => fun _ => d i i.property
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← columns,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,smul_eq_mul,smul_eq_mul] at t
  have a := total C K
  have b := balance C h
  omega

/-- A deficit smaller than one per column already forces an abundant column.
This permits missing images, even when some exterior fibres are deficient. -/
theorem abundant_of_boundary (h : Orders K π)
    (d : (exits C K π).ncard < (entries C K π).ncard + K.ncard) :
    ∃ i ∈ K, Abundant C i := by
  by_contra n
  have v : ∀ i ∈ K, 2 * frequency C i + 1 ≤ C.ncard :=
    fun i m => Nat.lt_of_not_ge (fun q => n ⟨i,m,q⟩)
  have b := deficit h v
  rw [mul_one] at b
  exact d.not_ge b

/-- Growth in every exterior fibre forces at least half of all marks on K
to be affirmative and makes some column abundant. -/
theorem abundant_of_growth (h : Orders K π) (p : K.Nonempty)
    (g : ∀ B, Growth (fibre C K B) K (π B)) :
    (no C K).ncard ≤ (yes C K).ncard ∧ ∃ i ∈ K, Abundant C i := by
  have e := (no_exits h p).mpr g
  have b := balance C h
  rw [e,Set.ncard_empty] at b
  have t := (Set.ncard_pos (Set.toFinite K)).mpr p
  refine ⟨by omega,abundant_of_boundary h ?_⟩
  rw [e,Set.ncard_empty]; omega

#print axioms balance
#print axioms no_exits
#print axioms no_entries
#print axioms equality
#print axioms columns
#print axioms total
#print axioms deficit
#print axioms abundant_of_boundary
#print axioms abundant_of_growth

end GaloisForLFunctions.HTGeometry.Distinctions.Families
