import GaloisForLFunctions.HTGeometry.Distinctions.FourPointPath

/-!
# From an interaction component to an ordered split

A connected component of one color has uniform opposite
interaction with its exterior. If it encloses an outside label
in priority order, three labels already witness a forbidden
pattern. Otherwise the first component gives a binary split.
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

theorem first (T : Good I) (s : A.Nonempty) :
    ∃ i ∈ A, ∀ j ∈ A, j ≠ i → precedes T i j := by
  letI := finite_inputs T
  let S := earlier (datum T).order '' A
  obtain ⟨_,⟨i,x,rfl⟩,k⟩ := (Set.toFinite S).exists_minimal (s.image _)
  refine ⟨i,x,fun j y n => (precedes_iff_not T n.symm).mpr fun h => ?_⟩
  have l : earlier (datum T).order j ⊆ earlier (datum T).order i :=
    fun _ t => precedes_trans t h
  exact prior_avoids j _ (k ⟨j,y,rfl⟩ l h)

theorem last (T : Good I) (s : A.Nonempty) :
    ∃ i ∈ A, ∀ j ∈ A, j ≠ i → precedes T j i := by
  letI := finite_inputs T
  let S := earlier (datum T).order '' A
  obtain ⟨_,⟨i,x,rfl⟩,k⟩ := (Set.toFinite S).exists_maximal (s.image _)
  refine ⟨i,x,fun j y n => (precedes_iff_not T n).mpr fun h => ?_⟩
  have l : earlier (datum T).order i ⊆ earlier (datum T).order j :=
    fun _ t => precedes_trans t h
  exact prior_avoids i _ (k ⟨j,y,rfl⟩ l h)

def Three (T : Good I) (e : Prop) (a b c : I) :=
  precedes T a b ∧ precedes T b c ∧ Color T (¬ e) a b ∧ Color T (¬ e) b c ∧ Color T e a c

def HasThree (T : Good I) (e : Prop) (A : Set I) :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, Three T e a b c

def Clear (T : Good I) (A : Set I) := ∀ e, ¬ HasThree T e A ∧ ¬ HasFour T e A

theorem Clear.down (t : Clear T A) (s : B ⊆ A) : Clear T B := by
  intro e
  exact ⟨fun ⟨a,p,b,q,c,r,w⟩ => (t e).1 ⟨a,s p,b,s q,c,s r,w⟩,
    fun ⟨a,p,b,q,c,r,d,v,w⟩ => (t e).2 ⟨a,s p,b,s q,c,s r,d,s v,w⟩⟩

structure Split (T : Good I) (P A B : Set I) (e : Prop) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  disjoint : Disjoint A B
  union : A ∪ B = P
  before : ∀ i ∈ A, ∀ j ∈ B, precedes T i j
  same : ∀ i ∈ A, ∀ j ∈ B, Color T e i j

theorem component_first (s : ¬ HasThree T e A) (l : B ⊆ A) (k : Linked T e B)
    (v : ∀ i ∈ B, ∀ j ∈ A \ B, Color T (¬ e) i j)
    (u : a ∈ B) (b' : b ∈ A \ B) (d : precedes T a b) (p : c ∈ B) : precedes T c b := by
  by_contra n
  let S := {i | precedes T i b}
  obtain ⟨i,⟨r,f⟩,j,⟨w,g⟩,t⟩ := k.cross (S := S) u d p n
  have z : b ≠ j := fun y => b'.2 (y.symm ▸ w)
  exact s ⟨i,l r,b,b'.1,j,l w,f,(precedes_iff_not _ z).mpr g,v i r b b',
    (v j w b b').symm,t⟩

theorem order_split (s : ¬ HasThree T e A) (l : A.Nonempty) (n : ¬ Linked T e A) :
    ∃ B C, Split T A B C (¬ e) := by
  obtain ⟨i,p,r⟩ := first T l
  obtain ⟨B,u,a,t,v⟩ := component e p T
  have m : (A \ B).Nonempty := Set.sdiff_nonempty.mpr fun g =>
    n ((Set.Subset.antisymm u g) ▸ t)
  refine ⟨B,A \ B,⟨i,a⟩,m,Set.disjoint_sdiff_right,Set.union_sdiff_cancel u,?_,v⟩
  exact fun j q b w => component_first s u t v a w
    (r b w.1 fun e => w.2 (e.symm ▸ a)) q

theorem Clear.split (s : Clear T A) (k : ¬ A.Subsingleton) :
    ∃ B C e, Split T A B C e := by
  have m : A.Nonempty := by_contra fun n => k (fun _ h => (n ⟨_,h⟩).elim)
  by_cases t : Linked T True A
  · have v : ¬ Linked T (¬ True) A := fun l => (s True).2 (four_points t l k)
    obtain ⟨B,C,h⟩ := order_split (s _).1 m v
    exact ⟨B,C,_,h⟩
  obtain ⟨B,C,h⟩ := order_split (s _).1 m t
  exact ⟨B,C,_,h⟩

#print axioms first
#print axioms last
#print axioms Clear.down
#print axioms component_first
#print axioms order_split
#print axioms Clear.split

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
