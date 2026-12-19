import GaloisForLFunctions.HTGeometry.Distinctions.DetectingEveryHistory

/-!
# The independent groups at equality

If one weight differs from its negative, each reading
is constant or repeats one coordinate up to a change
of names. A detector is precisely a set meeting every
one of the resulting disjoint groups.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def SameReading (F : I → Setoid X) (w : X → R) (i k : I) :=
  ∀ x ∈ occupied w, ∀ y ∈ occupied w, F i x y ↔ F k x y

def Silent (F : I → Setoid X) (w : X → R) (k : I) :=
  ∀ x ∈ occupied w, ∀ y ∈ occupied w, F k x y

namespace Tight

variable (t : Tight F w A)
include t

theorem silent : Silent F w k ↔ directions F w A k = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x,y,e,n⟩
    exact n (h _ e.1 _ e.2.1)
  intro e x a y b
  rw [t.parity_reading a b,e,Set.inter_empty,Set.ncard_empty]
  exact ⟨0,rfl⟩

theorem repeats (u : A) : SameReading F w u.val k ↔ directions F w A k = {u} := by
  constructor
  · intro h
    apply Set.ext
    intro j
    constructor
    · rintro ⟨x,y,e,n⟩
      exact by_contra fun m => n ((h _ e.1 _ e.2.1).mp
        (e.2.2.1 _ ⟨u.property,fun r => m (Subtype.ext r.symm)⟩))
    rintro (e : j = u)
    subst j
    obtain ⟨x,a⟩ := t.nonempty
    obtain ⟨y,q,_⟩ := t.neighbor a u
    exact ⟨x,y,q,mt (h x a y q.2.1).mpr (t.moves u q)⟩
  intro e x a y b
  rw [t.parity_reading a b k,e]
  by_cases q : F u.val x y
  · rw [Set.inter_singleton_of_notMem (show u ∉ pattern F A x y from fun n => n q),
      Set.ncard_empty]
    exact iff_of_true q ⟨0,rfl⟩
  rw [Set.inter_singleton_of_mem (show u ∈ pattern F A x y from q),Set.ncard_singleton]
  exact iff_of_false q Nat.not_even_one

theorem different_groups (u v : A) (a : SameReading F w u.val k)
    (b : SameReading F w v.val k) : u = v :=
  Set.singleton_eq_singleton_iff.mp (((t.repeats u).mp a).symm.trans ((t.repeats v).mp b))

theorem all_readings (g : SimpleWeights w) (k : I) :
    Silent F w k ∨ ∃! u : A, SameReading F w u.val k := by
  by_cases z : directions F w A k = ∅
  · exact .inl (t.silent.mpr z)
  obtain ⟨u,n⟩ := Set.nonempty_iff_ne_empty.mpr z
  have p := (t.repeats u).mpr (t.unique_direction g u n)
  exact .inr ⟨u,p,fun v h => t.different_groups _ _ h p⟩

theorem hit (g : SimpleWeights w) :
    Detects F w B ↔ ∀ u : A, ∃ k ∈ B, SameReading F w u.val k := by
  constructor
  · intro d u
    obtain ⟨x,a⟩ := t.nonempty
    obtain ⟨y,e,_⟩ := t.neighbor a u
    by_contra m
    apply e.2.2.2
    apply t.detects.mp d x a y e.2.1
    intro k p
    exact by_contra fun n => m ⟨k,p,(t.repeats u).mpr
      (t.unique_direction g _ ⟨x,y,e,n⟩)⟩
  intro h
  apply t.detects.mpr
  intro x a y b e
  apply t.separated a b
  intro i l
  obtain ⟨k,p,m⟩ := h ⟨i,l⟩
  exact (m x a y b).mpr (e k p)

theorem all_detectors [IsAddTorsionFree R] :
    Detects F w B ↔ ∀ u : A, ∃ k ∈ B, SameReading F w u.val k := by
  obtain ⟨x,p⟩ := t.nonempty
  exact t.hit ⟨x,neg_ne_self.mpr p⟩

end Tight


#print axioms Tight.silent
#print axioms Tight.repeats
#print axioms Tight.different_groups
#print axioms Tight.all_readings
#print axioms Tight.hit
#print axioms Tight.all_detectors

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
