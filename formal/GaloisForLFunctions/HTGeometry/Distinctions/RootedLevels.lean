import GaloisForLFunctions.HTGeometry.Distinctions.HierarchyForest

/-!
# Recovering levels from an unoriented edge

The cut of an edge is the first question. On each side follow the
point's direction from the vertex on that side. This recovers the
successive classes without choosing a scale or an order on the source.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

namespace Hierarchy

variable {X : Type*} {W : Set (Setoid X)} {s t : Setoid X} {A : Set X}

namespace Root
variable (k : Forest W) (d : Edge W s t A)

def base (x : X) : W := if x ∈ A then ⟨_,d.2.1⟩ else ⟨_,d.1⟩

theorem base_in {x : X} (i : x ∈ A) : (base d x).val = t := by
  rw [base,if_pos i]

theorem base_out {x : X} (i : x ∉ A) : (base d x).val = s := by
  rw [base,if_neg i]

theorem base_same {x y : X} (i : questionOf A x y) : base d x = base d y := by
  have l := (asks _ _ _).mp i
  simp only [base,l]

theorem base_exterior (x : X) :
    Has (base d x).val (cell (questionOf A) x)ᶜ := by
  by_cases i : x ∈ A
  · rw [base_in d i,test_yes i]
    exact d.2.2.2
  rw [base_out d i,test_no i,compl_compl]
  exact d.2.2.1

include k in
theorem proper {r : Setoid X} (j : r ∈ W) {B : Set X} (i : Has r Bᶜ)
    {x : X} (l : x ∈ B) : cell r x ⊂ B := by
  have n : cell r x ≠ Bᶜ := fun e => (show x ∈ Bᶜ from e ▸ self r x) l
  have m := (Has.equal_or_disjoint (show Has r (cell r x) from ⟨_,rfl⟩) i).resolve_left n
  exact Set.ssubset_iff_subset_ne.mpr ⟨fun _ u => by_contra fun v => Set.disjoint_left.mp m u v,
    fun e => k.2.1 _ j ((show Has r B from ⟨_,e⟩).two i)⟩

theorem below (x : X) (n : ℕ) :
    k.region (base d x) x n ⊂ cell (questionOf A) x := by
  exact lt_of_le_of_lt ((k.shrinks _ _).antitone (Nat.zero_le n))
    (proper k (base d x).property (base_exterior d x) (self _ _))

def levels : ℕ → Setoid X
  | 0 => questionOf A
  | n+1 => Setoid.ker fun x => k.region (base d x) x n

theorem zero : levels k d 0 = questionOf A := rfl

theorem level (n : ℕ) (x : X) : cell (levels k d (n+1)) x = k.region (base d x) x n := by
  ext y
  change k.region (base d x) x n = k.region (base d y) y n ↔ _
  refine ⟨fun e => by rw [e]; exact self _ _,fun j => ?_⟩
  rw [← base_same d ((below k d _ _).1 j)]
  exact (k.level_iff _ _ _ _).mpr j

theorem splits : Splits (levels k d) := by
  obtain ⟨x,i⟩ := d.2.2.1.nonempty
  obtain ⟨y,j⟩ := d.2.2.2.nonempty
  refine ⟨visible.mpr ⟨x,y,fun w => j (((asks _ _ _).mp w).mp i)⟩,narrow_question _,fun z => ?_⟩
  apply strictAnti_nat_of_succ_lt
  intro n
  cases n with
  | zero => rw [level,zero]; exact below k d _ _
  | succ m =>
    rw [level,level]
    exact k.shrinks _ _ (Nat.lt_succ_self _)

theorem trace_vertex (n : ℕ) (x : X) :
    Has (k.ray (base d x) x n).val (cell (levels k d n) x)ᶜ := by
  cases n with
  | zero => exact base_exterior d x
  | succ n =>
    rw [k.step,level]; exact (k.advances _ _).2.2.2

theorem together {n : ℕ} {x y : X} (b : levels k d n x y) :
    k.ray (base d x) x n = k.ray (base d y) y n := by
  have u : questionOf A x y := (splits k d).mono (Nat.zero_le _) b
  rw [← base_same d u]
  cases n with
  | zero => rfl
  | succ n =>
    have i : y ∈ cell (levels k d (n+1)) x := b
    rw [level] at i
    rw [k.step,k.step,← k.follow _ i]
    exact (k.advance_eq _ _ _).mpr i

theorem vertex_at (n : ℕ) (x : X) :
    vertex (levels k d) n x = (k.ray (base d x) x n).val := by
  apply Setoid.ext
  intro y z
  change z ∈ cell (vertex (levels k d) n x) y ↔ z ∈ cell (k.ray (base d x) x n).val y
  by_cases i : levels k d n x y
  · rw [(splits k d).inside i,level,together k d i]
    exact Iff.rfl
  rw [outside i,(trace_vertex k d n x).cell (show y ∈ (cell (levels k d n) x)ᶜ from i)]

theorem left (x : X) (i : x ∈ Aᶜ) : vertex (levels k d) 0 x = s := by
  rw [vertex_at,Forest.start,base_out d i]

theorem right (x : X) (i : x ∈ A) : vertex (levels k d) 0 x = t := by
  rw [vertex_at,Forest.start,base_in d i]

theorem subset : tree (levels k d) ⊆ W := by
  rintro _ ⟨n,x,rfl⟩
  rw [vertex_at]
  exact (k.ray _ _ _).property

end Root

#print axioms Root.below
#print axioms Root.level
#print axioms Root.splits
#print axioms Root.together
#print axioms Root.vertex_at
#print axioms Root.subset

end Hierarchy

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
