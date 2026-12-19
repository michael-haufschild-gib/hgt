import GaloisForLFunctions.HTGeometry.Distinctions.RawRecords

/-!
# Local consistency and the order of a forbidden pattern

Test an arbitrary proposed record against actual observations.
The first failures determine a filtration independent of any
prior choice of compatibility conditions. Finite observations
may determine a completion larger than the original set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}
variable {U V W : Set I} {n k : ℕ}

def Possible (C : Set (Set I)) (A S : Set I) :=
  ∃ T ∈ C, T ∈ block entry A S

def stage (C : Set (Set I)) (n : ℕ) :=
  {S | ∀ A : Set I, A.Finite → A.ncard ≤ n → Possible C A S}

def completion (C : Set (Set I)) :=
  {S | ∀ A : Set I, A.Finite → Possible C A S}

def Excluded (C : Set (Set I)) (S A : Set I) :=
  A.Finite ∧ ¬ Possible C A S ∧ ∀ D ⊂ A, Possible C D S

theorem Possible.down (t : Possible C A S) (l : B ⊆ A) : Possible C B S := by
  obtain ⟨T,p,e⟩ := t
  exact ⟨T,p,fun _ a => e _ (l a)⟩

theorem Possible.transport (t : Possible C A S) (e : S ∈ block entry A T) :
    Possible C A T := by
  obtain ⟨U,p,u⟩ := t
  exact ⟨U,p,match_iff.mpr fun _ a => (match_iff.mp u _ a).trans (match_iff.mp e _ a)⟩

theorem Possible.minimal (d : A.Finite) (t : ¬ Possible C A S) : ∃ D ⊆ A, Excluded C S D := by
  let L := {D | D ⊆ A ∧ ¬ Possible C D S}
  have f : L.Finite := d.finite_subsets.subset fun _ v => v.1
  obtain ⟨D,⟨l,u⟩,m⟩ := f.exists_minimal ⟨A,Set.Subset.rfl,t⟩
  exact ⟨D,l,d.subset l,u,fun _ b => by_contra fun v => b.2 (m ⟨b.1.trans l,v⟩ b.1)⟩

theorem stage_iff : S ∈ stage C n ↔ ∀ A, Excluded C S A → n < A.ncard := by
  constructor
  · exact fun t A e => lt_of_not_ge fun v => e.2.1 (t A e.1 v)
  intro h A a l
  by_contra v
  obtain ⟨D,d,k⟩ := Possible.minimal a v
  exact (h _ k).not_ge ((Set.ncard_le_ncard d a).trans l)

theorem original (C : Set (Set I)) : C ⊆ completion C :=
  fun S t _ _ => ⟨S,t,match_iff.mpr fun _ _ => Iff.rfl⟩

theorem below (C : Set (Set I)) (n : ℕ) : completion C ⊆ stage C n :=
  fun _ t _ d _ => t _ d

theorem stage_down (C : Set (Set I)) (l : n ≤ k) : stage C k ⊆ stage C n :=
  fun _ t _ d b => t _ d (b.trans l)

theorem stage_mono (l : C ⊆ H) (n : ℕ) : stage C n ⊆ stage H n := by
  intro S t A a b
  obtain ⟨T,p,e⟩ := t A a b
  exact ⟨T,l p,e⟩

theorem stages (C : Set (Set I)) (n k : ℕ) :
    stage (stage C n) k = stage C (min n k) := by
  apply Set.Subset.antisymm
  · intro S t A a b
    obtain ⟨T,p,e⟩ := t _ a (le_min_iff.mp b).2
    exact (p _ a (le_min_iff.mp b).1).transport e
  rcases le_total n k with l|l
  · rw [min_eq_left l]
    exact (original _).trans (below _ _)
  rw [min_eq_right l]
  exact stage_mono ((original _).trans (below _ _)) _

theorem stage_limit : S ∈ completion C ↔ ∀ n, S ∈ stage C n :=
  ⟨fun m n => below _ n m,fun t A a => t _ A a le_rfl⟩

theorem finite_completion [Finite I] (C : Set (Set I)) : completion C = C := by
  refine Set.Subset.antisymm ?_ (original _)
  intro S s
  obtain ⟨T,t,e⟩ := s Set.univ (Set.toFinite _)
  have g : T = S := Set.ext fun i => match_iff.mp e i (Set.mem_univ i)
  exact g ▸ t

#print axioms Possible.minimal
#print axioms stage_iff
#print axioms below
#print axioms stage_down
#print axioms stages
#print axioms stage_limit
#print axioms finite_completion

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
