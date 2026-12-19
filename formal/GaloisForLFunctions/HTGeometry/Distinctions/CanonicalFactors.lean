import GaloisForLFunctions.HTGeometry.Distinctions.StrongFibres

/-!
# The canonical first layer of factors

Every nonsingleton law has a partition into its maximal proper
unavoidable groups. The outer law and all laws on the fibres
are uniquely determined, and the outer law is prime or flat.
Every part is strictly smaller than the original input set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I J : Type u} {T : Good I} {V : Good J} {π : J → I} {U : Local π}
  {A B : Set I} {X Y : Set J} {i j : I} {x y : J}

abbrev Factors (T : Good I) := {A // MaxStrong T A}

theorem maxStrong_above (t : Strong T A) (a : A ⊂ Set.univ) :
    ∃ V : Factors T, A ⊆ V.val := by
  letI := finite_inputs T
  let S := {B | Strong T B ∧ B ⊂ Set.univ ∧ A ⊆ B}
  obtain ⟨B,⟨g,p,k⟩,m⟩ := (Set.toFinite S).exists_maximal ⟨A,t,a,Set.Subset.rfl⟩
  exact ⟨⟨B,g,p,fun _ v l n => m ⟨v,n,k.trans l⟩ l⟩,k⟩

variable [Nontrivial I]

theorem covered (T : Good I) (i : I) : ∃ V : Factors T, i ∈ V.val := by
  obtain ⟨j,n⟩ := exists_ne i
  have l : ({i} : Set I) ⊂ Set.univ := ⟨Set.subset_univ _,fun t => n (t (Set.mem_univ j))⟩
  obtain ⟨V,h⟩ := maxStrong_above (Strong.singleton T i) l
  exact ⟨V,h rfl⟩

def owner (T : Good I) (i : I) := (covered T i).choose

theorem owner_iff {V : Factors T} : owner T i = V ↔ i ∈ V.val :=
  ⟨fun t => t ▸ (show i ∈ (owner T i).val from (covered T i).choose_spec),
    fun m => Subtype.ext ((owner T i).property.eq V.property ⟨i,(covered T i).choose_spec,m⟩)⟩

theorem owner_onto (T : Good I) : Function.Surjective (owner T) := by
  intro V
  obtain ⟨i,a⟩ := V.property.1.1.1
  exact ⟨i,owner_iff.mpr a⟩

theorem factor_set (V : Factors T) : {i | owner T i = V} = V.val :=
  Set.ext fun _ => owner_iff

theorem owner_groups (T : Good I) : Groups T (owner T) :=
  fun V => by rw [factor_set]; exact V.property.1.1.2

def rootLaw (T : Good I) := outer (owner_onto T) T
def innerLaws (T : Good I) := pieces T (owner T)

theorem rebuild (T : Good I) : substitute (rootLaw T) (innerLaws T) = T :=
  factor (owner_onto _) (owner_groups T)

theorem root_reduced (T : Good I) : Reduced (rootLaw T) := by
  apply reduced_outer (U := innerLaws T) (owner_onto _)
  intro V
  rw [rebuild,factor_set]
  exact V.property

theorem smaller (V : Factors T) : Nat.card (fibre (owner T) V) < Nat.card I := by
  letI := finite_inputs T
  change Nat.card ↥{i | owner T i = V} < _
  rw [Nat.card_coe_set_eq,factor_set,← Set.ncard_univ]
  exact Set.ncard_lt_ncard V.property.2.1

theorem canonical_factors (T : Good I) :
    (∃! z : Good (Factors T) × Local (owner T), substitute z.1 z.2 = T) ∧
    (Prime (rootLaw T) ∨ Flat (rootLaw T)) ∧
    ∀ V : Factors T, Nat.card (fibre (owner T) V) < Nat.card I :=
  ⟨(factor_iff (owner_onto T)).mp (owner_groups T),(root_reduced T).dichotomy,smaller⟩

#print axioms maxStrong_above
#print axioms owner_iff
#print axioms owner_onto
#print axioms owner_groups
#print axioms rebuild
#print axioms root_reduced
#print axioms smaller
#print axioms canonical_factors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
