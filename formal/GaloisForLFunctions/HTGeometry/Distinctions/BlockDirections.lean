import GaloisForLFunctions.HTGeometry.Distinctions.BlockWalks

/-!
# Reversal, direction and an intrinsic descending filtration

At a branching observation take the unique edge whose block contains
a specified source point. Repeating that rule never backtracks.
The possible points at each depth form the classes of a strictly
refining sequence of observations. Every class at finite depth is
infinite. No order on the points or distances on the edges are used.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

variable {X : Type*} {W : Set (Setoid X)}

namespace Forest
variable (k : Forest W)

/-- The vertex at the other end of the unique edge through x. -/
def advance (x : X) (s : W) : W :=
  let m := k.neighbor s.property (show Has s.val (cell s.val x) from ⟨x,rfl⟩)
  ⟨m.choose,m.choose_spec.1.2.1⟩

theorem advances (x : X) (s : W) : Edge W s.val (k.advance x s).val (cell s.val x) :=
  (k.neighbor s.property ⟨x,rfl⟩).choose_spec.1

theorem advance_iff (x : X) (s t : W) :
    k.advance x s = t ↔ Has t.val (cell s.val x)ᶜ := by
  refine ⟨by rintro rfl; exact (k.advances x s).2.2.2,fun i => ?_⟩
  exact Subtype.ext (k.1.eq (k.advance x s).property t.property (k.advances x s).2.2.2 i)

theorem advance_eq (s : W) (x y : X) :
    k.advance x s = k.advance y s ↔ s.val x y := by
  constructor
  · intro w
    have a := k.advances x s
    rw [w] at a
    have t := k.label a (k.advances y s)
    exact (show y ∈ cell s.val x by rw [t]; exact self _ _)
  intro i
  rw [k.advance_iff,cell_eq i]
  exact (k.advances _ _).2.2.2

theorem forward (s : W) (x : X) : cell (k.advance x s).val x ⊂ cell s.val x :=
  k.smaller (k.advances x s) (k.advances x (k.advance x s))
    (fun e => (show x ∈ (cell s.val x)ᶜ by rw [← e]; exact self _ _) (self _ _))

/-- The same edge read from the other side. -/
theorem reverse_at (s t : W) (x y : X) (w : k.advance x s = t) :
    k.advance y t = s ↔ ¬s.val x y := by
  subst t
  have b := (k.advances x s).2.2.2
  constructor
  · intro e
    have a := k.advances y (k.advance x s)
    rw [e] at a
    have p := k.label a (k.advances x s).rev
    exact (show y ∈ (cell s.val x)ᶜ by rw [← p]; exact self _ _)
  intro i
  rw [k.advance_iff,b.cell (show y ∈ (cell s.val x)ᶜ from i),compl_compl]
  exact ⟨_,rfl⟩

def ray (s : W) (x : X) (n : ℕ) : W := (k.advance x)^[n] s

def region (s : W) (x : X) (n : ℕ) := cell (k.ray s x n).val x

theorem start (s : W) (x : X) : k.ray s x 0 = s := rfl

theorem step (s : W) (x : X) (n : ℕ) :
    k.ray s x (n+1) = k.advance x (k.ray s x n) := Function.iterate_succ_apply' _ _ _

theorem shrinks (s : W) (x : X) : StrictAnti (k.region s x) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [region,k.step]
  exact k.forward _ _

theorem escape (s : W) (x : X) : Function.Injective (k.ray s x) :=
  fun _ _ w => (k.shrinks s x).injective
    (congrArg (fun v : W => cell v.val x) w)

theorem infinite (s : W) (x : X) (n : ℕ) : (k.region s x n).Infinite :=
  k.infinite_block ⟨_,(k.ray s x n).property,x,rfl⟩

theorem follow (s : W) {x y : X} {n : ℕ} (i : y ∈ k.region s x n) :
    k.ray s x n = k.ray s y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w := ih ((k.shrinks s x).antitone (Nat.le_succ n) i)
    rw [k.step,k.step,← w]
    exact (k.advance_eq _ x y).mpr ((k.shrinks s x).antitone (Nat.le_succ n) i)

abbrev level (s : W) (n : ℕ) := Setoid.ker (fun x => k.region s x n)

theorem level_iff (s : W) (n : ℕ) (x y : X) :
    k.level s n x y ↔ y ∈ k.region s x n := by
  change k.region s x n = k.region s y n ↔ _
  refine ⟨fun w => by rw [w]; exact self _ _,fun i => ?_⟩
  change cell (k.ray s x n).val x = cell (k.ray s y n).val y
  rw [← k.follow s i]
  exact cell_eq i

theorem level_zero (s : W) : k.level s 0 = s.val :=
  Setoid.ext fun x y => k.level_iff s 0 x y

theorem level_cell (s : W) (n : ℕ) (x : X) : cell (k.level s n) x = k.region s x n :=
  Set.ext fun y => k.level_iff s n x y

theorem refines (s : W) : StrictAnti (k.level s) := by
  intro m n v
  refine lt_of_le_not_ge (Setoid.le_def.mpr fun {x y} i =>
    (k.level_iff _ _ _ _).mpr ((k.shrinks s x).antitone v.le ((k.level_iff _ _ _ _).mp i))) ?_
  intro g
  have t := k.2.1 _ s.property
  have l : Nonempty X := by_contra fun w => t (fun x => (w ⟨x⟩).elim)
  obtain ⟨x⟩ := l
  apply (k.shrinks s x v).not_ge
  intro y i
  exact (k.level_iff _ _ _ _).mp (g ((k.level_iff _ _ _ _).mpr i))

/-- The exact residual uncertainty after every finite depth. -/
theorem limit (s : W) (x y : X) :
    sInf (Set.range (k.level s)) x y ↔ y ∈ ⋂ n, k.region s x n := by
  rw [Setoid.sInf_iff,Set.mem_iInter]
  exact ⟨fun i n => (k.level_iff _ _ _ _).mp (i _ ⟨n,rfl⟩),by
    rintro f _ ⟨n,rfl⟩; exact (k.level_iff _ _ _ _).mpr (f n)⟩

end Forest

#print axioms Forest.advance_iff
#print axioms Forest.advance_eq
#print axioms Forest.reverse_at
#print axioms Forest.shrinks
#print axioms Forest.escape
#print axioms Forest.infinite
#print axioms Forest.level_iff
#print axioms Forest.refines
#print axioms Forest.limit

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
