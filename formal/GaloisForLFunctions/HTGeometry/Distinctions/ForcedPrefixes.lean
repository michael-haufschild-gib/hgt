import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteResetFamilies

/-!
# A chain of erasures with no common fixed state

A record has finitely many marks and a protected subset.
Retaining the protected marks and the tail above an index
admits an erasure by marking the entire omitted prefix.
Every admissible erasure has to make the same choice.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

namespace Marks

structure State where
  marks : Set ℕ
  finite : marks.Finite
  protectedSet : Set ℕ
  legal : protectedSet ⊆ marks

theorem State.eq {x y : State} (h : x.marks = y.marks)
    (p : x.protectedSet = y.protectedSet) : x = y := by
  cases x
  cases y
  dsimp only at h p
  cases h; cases p; rfl

def tail (n : ℕ) : Setoid State where
  r x y := x.protectedSet = y.protectedSet ∧ ∀ i, n ≤ i → (i ∈ x.marks ↔ i ∈ y.marks)
  iseqv := ⟨fun _ => ⟨rfl,fun _ _ => Iff.rfl⟩,fun t =>
    ⟨t.1.symm,fun _ l => (t.2 _ l).symm⟩,fun a b =>
    ⟨a.1.trans b.1,fun _ l => (a.2 _ l).trans (b.2 _ l)⟩⟩

abbrev bit (i : ℕ) := Setoid.ker (fun x : State => i ∈ x.marks)

def readings := Set.range bit ∪ Set.range tail

def put (n : ℕ) (x : State) : State :=
  ⟨Set.Iio n ∪ x.marks,(Set.finite_Iio n).union x.finite,x.protectedSet,
    fun _ h => Or.inr (x.legal h)⟩

theorem put_at (n i : ℕ) (x : State) : i ∈ (put n x).marks ↔ i < n ∨ i ∈ x.marks := Iff.rfl

theorem puts (n : ℕ) (x : State) : tail n (put n x) x :=
  ⟨rfl,fun _ k => (put_at _ _ _).trans (or_iff_right (not_lt.mpr k))⟩

theorem same (n : ℕ) (x y : State) : put n x = put n y ↔ tail n x y := by
  constructor
  · intro e
    exact (tail n).trans ((tail n).symm (puts n x)) (e.symm ▸ puts n y)
  intro h
  refine State.eq ?_ (by exact h.1)
  ext i
  rw [put_at,put_at]
  by_cases k : i < n
  · exact iff_of_true (.inl k) (.inl k)
  exact or_congr Iff.rfl (h.2 i (le_of_not_gt k))

theorem lift (n : ℕ) : Lift readings (tail n) (put n) := by
  have t : Setoid.ker (put n) = tail n := Setoid.ext fun x y => same n x y
  refine ⟨⟨?_,by rw [t]; exact included _ (.inr ⟨n,rfl⟩),
    fun x => (same n _ _).mpr (puts n x)⟩,t⟩
  rintro _ (⟨i,rfl⟩|⟨m,rfl⟩) x y h
  · exact propext ((put_at n i x).trans ((or_congr Iff.rfl
      (Iff.of_eq (show (i ∈ x.marks) = (i ∈ y.marks) from h))).trans (put_at n i y).symm))
  exact ⟨h.1,fun i k => (put_at n i x).trans ((or_congr Iff.rfl (h.2 _ k)).trans
    (put_at n i y).symm)⟩

def none : State := ⟨∅,Set.finite_empty,∅,Set.Subset.rfl⟩

def locked (i : ℕ) : State := ⟨{i},Set.finite_singleton _,{i},Set.Subset.rfl⟩

theorem forced {n : ℕ} {f : State → State} (p : Lift readings (tail n) f)
    (x : State) {i} (k : i < n) : i ∈ (f x).marks := by
  have h : i ∈ (f (locked i)).protectedSet := by
    rw [(p.agrees (locked i)).1]
    exact Set.mem_singleton i
  have r : i ∈ (f (locked i)).marks := (f (locked i)).legal h
  have s : bit i (put n x) (locked i) := propext (iff_of_true ((put_at _ _ _).mpr (.inl k)) rfl)
  have a : (i ∈ (f (put n x)).marks) = (i ∈ (f (locked i)).marks) :=
    p.1.1 _ (Or.inl ⟨i,rfl⟩) s
  have e : f (put n x) = f x := Setoid.ker_def.mp (by rw [p.2]; exact puts _ _)
  rw [e] at a
  exact (Iff.of_eq a).mpr r

theorem rigid {n : ℕ} {f : State → State} (p : Lift readings (tail n) f) :
    f = put n := by
  funext x
  refine State.eq ?_ (by exact (p.agrees x).1)
  ext i
  rw [put_at]
  by_cases k : i < n
  · exact iff_of_true (forced p x k) (.inl k)
  rw [or_iff_right k]
  exact (p.agrees x).2 _ (le_of_not_gt k)

end Marks

#print axioms Marks.lift
#print axioms Marks.forced
#print axioms Marks.rigid

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
