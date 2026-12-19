import GaloisForLFunctions.HTGeometry.Distinctions.MedianChanges

/-!
# Dense chains have no indispensable single question

All initial segments ending at points of a chain determine
the ordinary median. The resulting changes form a maximal
system. In a dense chain there are no two-valued witnesses,
so this maximal system has no irredundant separating presentation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Incidence

variable {X I : Type*} {F : I → X → X} {A : Set I}
  {M N : Set (X → X)} {B C : Set (Bit X)} {p q : Bit X}
  {f g : X → X} {x y z : X}
variable {m n : X → X → X → X} {a b c u v w : X}

namespace Chain

variable [LinearOrder X]

def initial (a : X) := Bit.cut {x | x ≤ a}

def cuts (X : Type*) [LinearOrder X] := Set.range (@initial X _)

theorem at_cut (a x y : X) : (initial a).obs x y ↔ (x ≤ a ↔ y ≤ a) :=
  asks _ _ _

theorem separate (X : Type*) [LinearOrder X] : Separates (cuts X) :=
  fun x y t => le_antisymm (((at_cut y x y).mp (t _ ⟨y,rfl⟩)).mpr le_rfl)
    (((at_cut x x y).mp (t _ ⟨x,rfl⟩)).mp le_rfl)

def mid (x y z : X) := min (max x y) (min (max x z) (max y z))

theorem mid_at (a x y z : X) :
    mid x y z ≤ a ↔ (x ≤ a ∧ y ≤ a) ∨ (x ≤ a ∧ z ≤ a) ∨ (y ≤ a ∧ z ≤ a) := by
  simp only [mid,min_le_iff,max_le_iff]

theorem median (X : Type*) [LinearOrder X] : Median (cuts X) mid := by
  refine ⟨separate _,fun x y z => ?_⟩
  refine ⟨?_,?_,?_⟩ <;> rintro _ ⟨a,rfl⟩ e <;>
    rw [at_cut] at e <;> rw [at_cut,mid_at] <;> tauto

theorem maximal (X : Type*) [LinearOrder X] : Facet (maps (cuts X)) :=
  (median X).facet

theorem double [DenselyOrdered X] (e : x < y) :
    ∃ p ∈ cuts X, ∃ q ∈ cuts X, p ≠ q ∧ ¬ p.obs x y ∧ ¬ q.obs x y := by
  obtain ⟨z,a,b⟩ := exists_between e
  refine ⟨_,⟨x,rfl⟩,_,⟨z,rfl⟩,fun t => ?_,fun u => e.not_ge
    (((at_cut _ _ _).mp u).mp le_rfl),fun u => b.not_ge (((at_cut _ _ _).mp u).mp a.le)⟩
  have k : (initial z).obs x z := (at_cut _ _ _).mpr (iff_of_true a.le le_rfl)
  rw [← t] at k
  exact a.not_ge (((at_cut _ _ _).mp k).mp le_rfl)

theorem no_witness (X : Type*) [LinearOrder X] [DenselyOrdered X] :
    required (maps (cuts X)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p v
  obtain ⟨x,y,n,w⟩ := exposed_iff.mpr v
  have g : x ≠ y := fun l => n (l ▸ p.obs.refl x)
  rcases lt_or_gt_of_ne g with e|e
  · obtain ⟨a,r,b,t,k,i,j⟩ := double e
    exact k ((w _ r i).trans (w _ t j).symm)
  obtain ⟨a,r,b,t,k,i,j⟩ := double e
  exact k ((w a r fun l => i (a.obs.symm l)).trans (w b t fun l => j (b.obs.symm l)).symm)

theorem no_basis (X : Type*) [LinearOrder X] [DenselyOrdered X] [Nontrivial X] :
    ¬ ∃ B, Basis B ∧ maps B = maps (cuts X) := by
  intro q
  have h := (complete_iff.mpr q).2
  rw [no_witness] at h
  obtain ⟨⟨x,y,n⟩⟩ := (inferInstance : Nontrivial X)
  exact n (h _ _ fun _ u => u.elim)

end Chain

#print axioms Chain.maximal
#print axioms Chain.no_witness
#print axioms Chain.no_basis

end Incidence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
