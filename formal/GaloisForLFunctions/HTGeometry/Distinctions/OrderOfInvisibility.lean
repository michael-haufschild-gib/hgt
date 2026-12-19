import GaloisForLFunctions.HTGeometry.Distinctions.OneCubeAndItsCopies

/-!
# Order of an invisible signed population

No joint test on fewer than d readings sees a total.
Restriction to one answer class consumes at most one
of those readings. These estimates require no structure
on answers or on the index set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] [AddCommGroup R] {w u : X → R}

def Quiet (F : I → Setoid X) (w : X → R) (d : ℕ) :=
  ∀ B : Set I, B.Finite → B.ncard < d → ¬Detects F w B

def mask {R : Type*} [Zero R] (w : X → R) (P : Set X) :=
  fun x => if x ∈ P then w x else 0

def Exact (F : I → Setoid X) (w : X → R) (A : Set I) :=
  A.Finite ∧ Quiet F w A.ncard ∧ Detects F w A

theorem Exact.essential (h : Exact F w A) : Essential F w A := by
  refine ⟨h.2.2,fun B s e => by_contra fun t => ?_⟩
  exact h.2.1 B (h.1.subset s) (Set.ncard_lt_ncard ⟨s,t⟩ h.1) e

theorem Exact.tight (h : Exact F w A) (m : (occupied w).ncard ≤ 2 ^ A.ncard) :
    Tight F w A :=
  tight_iff.mpr ⟨h.2.2,h.1,m,fun B b e => le_of_not_gt fun n => h.2.1 B b n e⟩

theorem Quiet.minimal (h : Quiet F w d) (v : Detects F w B) (b : B.Finite) (n : B.ncard ≤ d) :
    Exact F w B :=
  ⟨b,fun A f k => h A f (k.trans_le n),v⟩

theorem Quiet.size (h : Quiet F w d) (v : Detects F w B) :
    2 ^ d ≤ (occupied w).ncard := by
  obtain ⟨A,_,b,t⟩ := v.reduce
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (le_of_not_gt fun n => h A b n t.1)).trans t.occupied_size

theorem Quiet.less (h : Quiet F w (d+1)) : Quiet F w d :=
  fun B f p => h B f (Nat.lt_succ_of_lt p)

theorem Quiet.slice (h : Quiet F w (d+1)) (i : I) (l : Readable F {i} P) :
    Quiet F (mask w P) d := by
  rintro B b n ⟨o,t⟩
  have h0 := h (insert i B) (b.insert i)
    (lt_of_le_of_lt (Set.ncard_insert_le _ _) (Nat.succ_lt_succ n))
  have r : Readable F (insert i B) (P ∩ block F B o) := by
    intro x y m
    exact and_congr (l x y (fun j k => m j (.inl k)))
      (readable_block (fun _ u => .inr u) _ _ x y m)
  apply t
  refine Eq.trans ?_ (invisible h0 r)
  apply Finset.sum_congr rfl
  intro x _
  by_cases p : x ∈ P <;> simp [mask,p]

theorem Quiet.sum (h : Quiet F w d) (g : Quiet F u d) : Quiet F (w+u) d := by
  rintro B b p ⟨o,k⟩
  have a : total w (block F B o) = 0 := by_contra fun t => h _ b p ⟨o,t⟩
  have v : total u (block F B o) = 0 := by_contra fun t => g _ b p ⟨o,t⟩
  apply k
  refine Eq.trans ?_ (show total w (block F B o) + total u (block F B o) = 0 by
    rw [a,v,add_zero])
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Pi.add_apply]
  split
  · rfl
  exact (add_zero _).symm


#print axioms Exact.essential
#print axioms Exact.tight
#print axioms Quiet.minimal
#print axioms Quiet.size
#print axioms Quiet.less
#print axioms Quiet.slice
#print axioms Quiet.sum

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
