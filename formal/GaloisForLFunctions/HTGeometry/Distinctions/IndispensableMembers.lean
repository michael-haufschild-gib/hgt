import GaloisForLFunctions.HTGeometry.Distinctions.LanguageRecovery

/-!
# The private regions of a minimal recovering family

Omitting an indispensable member produces a nonzero region
on which only that member can certify anything. There it
must retain every substatement. The private regions of
different members are disjoint.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

variable {S T : Set (Loss B)} {I : Type*} {i j k : I} {F : I → Loss B}

def MinimalRecovery (S : Set (Loss B)) :=
  Recovers S ∧ ∀ T ⊆ S, Recovers T → S ⊆ T

def Private (S : Set (Loss B)) (u : Loss B) (x : B) :=
  x ≠ ⊥ ∧ u.ExactOn x ∧ ∀ v ∈ S, v ≠ u → v.must x = ⊥

theorem private_exact (h : Recovers S) (t : ∀ v ∈ S, v ≠ u → v.must x = ⊥) :
    u.ExactOn x := by
  intro y l
  refine fixed_lower.mpr (le_antisymm (u.below y) (h.compare.mpr ?_))
  intro v a
  by_cases n : v = u
  · rw [n]
  exact (v.lower_mono l).trans ((t v a n).le.trans bot_le)

theorem MinimalRecovery.private_region (h : MinimalRecovery S) (a : u ∈ S) :
    ∃ x, Private S u x := by
  let T := {v | v ∈ S ∧ v ≠ u}
  by_contra t
  have c : Recovers T := by
    apply recovery_iff.mpr
    intro x k
    by_contra n
    have l : ∀ v ∈ S, v ≠ u → v.must x = ⊥ := fun v b d => k v ⟨b,d⟩
    exact t ⟨x,n,private_exact h.1 l,l⟩
  exact (h.2 T (fun _ b => b.1) c a).2 rfl

theorem Private.required (k : Private S u x) (h : Recovers T) (l : T ⊆ S) : u ∈ T := by
  by_contra n
  exact k.1 (recovery_iff.mp h _ fun v b =>
    k.2.2 v (l b) (fun e => n (e ▸ b)))

theorem private_criterion :
    MinimalRecovery S ↔ Recovers S ∧ ∀ u ∈ S, ∃ x, Private S u x := by
  refine ⟨fun h => ⟨h.1,fun _ => h.private_region⟩,fun ⟨h,k⟩ => ⟨h,?_⟩⟩
  intro T l b u a
  obtain ⟨x,t⟩ := k u a
  exact t.required b l

theorem exact_disjoint (t : u.ExactOn x) (h : u.must y = ⊥) : Disjoint x y :=
  disjoint_iff_inf_le.mpr (((t _ inf_le_left).ge.mpr inf_le_right).trans h.le)

theorem Private.disjoint (k : Private S u x) (l : Private S v y) (a : u ∈ S)
    (n : u ≠ v) : Disjoint x y :=
  exact_disjoint k.2.1 (l.2.2 u a n)

def MinimalFamily (F : I → Loss B) :=
  Function.Injective F ∧ MinimalRecovery (Set.range F)

def Own (F : I → Loss B) (i : I) (x : B) :=
  x ≠ ⊥ ∧ (F i).ExactOn x ∧ ∀ j, j ≠ i → (F j).must x = ⊥

theorem Own.disjoint (a : Own F i x) (b : Own F j y) (n : i ≠ j) : Disjoint x y :=
  exact_disjoint a.2.1 (b.2.2 _ n)

theorem members :
    MinimalFamily F ↔ Recovers (Set.range F) ∧ ∀ i, ∃ x, Own F i x := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨h.1,fun i => ?_⟩
    obtain ⟨x,n,m,a⟩ := h.private_region (Set.mem_range_self i)
    exact ⟨_,n,m,fun j d => a _ (Set.mem_range_self j) (mt (@k j i) d)⟩
  rintro ⟨c,h⟩
  constructor
  · intro i j e
    by_contra n
    obtain ⟨x,k,l,m⟩ := h j
    have t := m i n
    rw [e,(l x le_rfl).lower] at t
    exact k t
  apply private_criterion.mpr
  refine ⟨c,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,k,l,m⟩ := h i
  refine ⟨_,k,l,?_⟩
  rintro _ ⟨j,rfl⟩ n
  exact m j (mt (congrArg F) n)

def SeparateRegions (x : I → B) := (∀ i, x i ≠ ⊥) ∧ ∀ i j, i ≠ j → Disjoint (x i) (x j)

theorem MinimalFamily.regions (h : MinimalFamily F) : ∃ x : I → B, SeparateRegions x := by
  have t := (members.mp h).2
  exact ⟨fun i => (t i).choose,fun i => (t i).choose_spec.1,
    fun i j n => (t i).choose_spec.disjoint (t j).choose_spec n⟩

#print axioms private_exact
#print axioms MinimalRecovery.private_region
#print axioms Private.required
#print axioms private_criterion
#print axioms Private.disjoint
#print axioms members
#print axioms MinimalFamily.regions

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
