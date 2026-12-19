import GaloisForLFunctions.HTGeometry.Distinctions.PrimeOrFlat

/-!
# Connectivity of one interaction type

Take one of the two possible edge values. A component is tested
by propagating an arbitrary truth value along all edges of that
value. The test gives the crossing and extension properties needed
for the local obstruction criterion.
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

def Color (T : Good I) (e : Prop) (a b : I) := Edge T a b ↔ e

theorem Color.symm (t : Color T e a b) : Color T e b a := joins_symm.trans t

theorem Color.exclusive (t : Color T e a b) (u : Color T (¬ e) a b) : False := by
  have k := (Iff.symm t).trans u
  tauto

theorem other (n : ¬ Color T e a b) : Color T (¬ e) a b := by
  unfold Color at *
  tauto

def Linked (T : Good I) (e : Prop) (A : Set I) :=
  ∀ S : Set I, (∀ a ∈ A, ∀ b ∈ A, Color T e a b → (a ∈ S ↔ b ∈ S)) →
    ∀ a ∈ A, ∀ b ∈ A, (a ∈ S ↔ b ∈ S)

theorem Linked.small (t : A.Subsingleton) : Linked T e A :=
  fun _ _ _ a _ b => by rw [t a b]

theorem Linked.single (T : Good I) (e : Prop) (a : I) : Linked T e {a} :=
  small (fun _ p _ q => (show _ = a from p).trans (show _ = a from q).symm)

theorem Linked.add (t : Linked T e A) (m : a ∈ A) (n : Color T e a b) :
    Linked T e (insert b A) := by
  intro S h
  have u : ∀ i ∈ insert b A, (i ∈ S ↔ a ∈ S) := by
    rintro i (rfl|p)
    · exact h _ (Or.inl rfl) _ (Or.inr m) n.symm
    exact t S (fun _ l _ r => h _ (Or.inr l) _ (Or.inr r)) _ p _ m
  exact fun _ p _ q => (u _ p).trans (u _ q).symm

theorem Linked.cross (t : Linked T e A) (s : a ∈ A) (u : a ∈ S)
    (v : b ∈ A) (w : b ∉ S) : ∃ i ∈ A ∩ S, ∃ j ∈ A \ S, Color T e i j := by
  by_contra n
  apply w
  refine (t S ?_ _ s _ v).mp u
  intro i x j y k
  exact ⟨fun p => by_contra fun q => n ⟨i,⟨x,p⟩,j,⟨y,q⟩,k⟩,
    fun q => by_contra fun p => n ⟨j,⟨y,q⟩,i,⟨x,p⟩,k.symm⟩⟩

theorem Linked.outside (t : Linked T e A) (s : B ⊂ A) (m : B.Nonempty) :
    ∃ i ∈ B, ∃ j ∈ A \ B, Color T e i j := by
  obtain ⟨x,u⟩ := m
  obtain ⟨y,v,w⟩ := Set.exists_of_ssubset s
  obtain ⟨i,p,j,q,h⟩ := t.cross (s.1 u) u v w
  exact ⟨i,p.2,j,q,h⟩

theorem component (e : Prop) (m : a ∈ A) (T : Good I) :
    ∃ B ⊆ A, a ∈ B ∧ Linked T e B ∧ ∀ i ∈ B, ∀ j ∈ A \ B, Color T (¬ e) i j := by
  letI := finite_inputs T
  let L := {B | B ⊆ A ∧ a ∈ B ∧ Linked T e B}
  have l : L.Nonempty := ⟨{a},Set.singleton_subset_iff.mpr m,rfl,Linked.single _ _ _⟩
  obtain ⟨B,⟨b,p,h⟩,k⟩ := (Set.toFinite L).exists_maximal l
  refine ⟨B,b,p,h,fun i v j z => other fun n => ?_⟩
  have r : insert j B ∈ L :=
    ⟨fun _ u => u.elim (fun w => w.symm ▸ z.1) (fun y => b y),Or.inr p,h.add v n⟩
  exact z.2 (k r (Set.subset_insert _ _) (Or.inl rfl))

theorem exists_leaf (t : Linked T e A) (v : ¬ A.Subsingleton) :
    ∃ U ⊆ A, Linked T e U ∧ ∃ x ∈ A \ U, A = insert x U ∧ ∃ a ∈ U, Color T e a x := by
  letI := finite_inputs T
  have q : A.Nonempty := by_contra fun n => v (fun _ h => (n ⟨_,h⟩).elim)
  obtain ⟨a,p⟩ := q
  let L := {B | B ⊂ A ∧ B.Nonempty ∧ Linked T e B}
  have l : L.Nonempty := by
    refine ⟨{a},⟨Set.singleton_subset_iff.mpr p,fun u => v ?_⟩,⟨a,rfl⟩,Linked.single _ _ _⟩
    exact fun _ m _ n => (show _ = a from u m).trans (show _ = a from u n).symm
  obtain ⟨U,⟨s,m,r⟩,k⟩ := (Set.toFinite L).exists_maximal l
  obtain ⟨i,h,j,y,z⟩ := t.outside s m
  have b : insert j U ⊆ A := fun _ g =>
    g.elim (fun w => w.symm ▸ y.1) (fun x => s.1 x)
  refine ⟨U,s.1,r,j,y,Set.Subset.antisymm ?_ b,i,h,z⟩
  by_contra n
  exact y.2 (k ⟨⟨b,n⟩,⟨j,Or.inl rfl⟩,r.add h z⟩ (Set.subset_insert _ _) (Or.inl rfl))

#print axioms Color.exclusive
#print axioms Linked.add
#print axioms Linked.cross
#print axioms Linked.outside
#print axioms component
#print axioms exists_leaf

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
