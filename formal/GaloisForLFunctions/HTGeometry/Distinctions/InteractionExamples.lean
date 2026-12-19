import GaloisForLFunctions.HTGeometry.Distinctions.FromBinaryLaws

/-!
# Priority and interaction specified separately

A symmetric irreflexive predicate and any priority list
specify an operation. Four labels with both interaction
colors connected always require four distinct inputs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

namespace BinaryFactors

variable {I : Type u} {T : Good I} {A B C D E W X Y Z P Q : Set I}
  {i j k l : I} {H G K : Set (Set I)}
variable {e r : Prop} {a b c d : I}

theorem realize (w : Orders I) (R : I → I → Prop) (s : ∀ i j, R i j → R j i)
    (d : ∀ i, ¬ R i i) : ∃ T : Good I, (datum T).order = w.val ∧
      ∀ i j, Edge T i j ↔ R i j := by
  let g := {p : Slot I | ∃ i j, ∃ n : i ≠ j, p = duo n ∧ R i j}
  obtain ⟨T,h⟩ := encode_surjective I (w,g)
  refine ⟨T,congrArg (fun z => z.1.val) h,fun i j => ?_⟩
  have E : graph T = g := congrArg Prod.snd h
  unfold Edge
  rw [E]
  constructor
  · rintro ⟨n,x,y,m,f,k⟩
    rcases (duo_eq n m).mp f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact k
    exact s _ _ k
  intro r
  have n : i ≠ j := fun e => d j (e ▸ r)
  exact ⟨n,i,j,n,rfl,r⟩

theorem four_size (h : HasFour T e A) : 4 ≤ A.ncard := by
  letI := finite_inputs T
  obtain ⟨a,x,b,y,c,z,d,w,t⟩ := h
  obtain ⟨p,q,r,s,u,v⟩ := t.distinct
  have l : ({a,b,c,d} : Set I) ⊆ A :=
    Set.insert_subset_iff.mpr ⟨x,Set.insert_subset_iff.mpr ⟨y,Set.pair_subset_iff.mpr ⟨z,w⟩⟩⟩
  have h := Set.ncard_le_ncard l
  have i : a ∉ ({b,c,d} : Set I) := by simp [p,q,r]
  have j : b ∉ ({c,d} : Set I) := by simp [s,u]
  rw [Set.ncard_insert_of_notMem i,Set.ncard_insert_of_notMem j,Set.ncard_pair v] at h
  exact h

theorem three_test : (∀ B ⊆ A, B.ncard ≤ 3 → BinaryMade T B) ↔
    ∀ r, ¬ HasThree T r A := by
  constructor
  · rintro s r ⟨a,x,b,y,c,z,t⟩
    have l : ({a,b,c} : Set I) ⊆ A := Set.insert_subset_iff.mpr ⟨x,Set.pair_subset_iff.mpr ⟨y,z⟩⟩
    have k := Set.ncard_insert_le a {b,c}
    rw [Set.ncard_pair (precedes_ne t.2.1)] at k
    exact ((s _ l k).clear r).1 ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),c,Or.inr (Or.inr rfl),t⟩
  intro s B l n
  apply Clear.binary
  exact fun r => ⟨fun ⟨_,x,_,y,_,z,k⟩ => s r ⟨_,l x,_,l y,_,l z,k⟩,
    fun h => absurd ((four_size h).trans n) (by decide)⟩

#print axioms realize
#print axioms four_size
#print axioms three_test

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
