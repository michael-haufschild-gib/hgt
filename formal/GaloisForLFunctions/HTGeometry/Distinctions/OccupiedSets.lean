import GaloisForLFunctions.HTGeometry.Distinctions.PositiveTrials

/-!
# All possible occupied sets

Every occupied entry is covered by an integral probe supported
inside the given population. Conversely any union of occupied sets
of positive probes is itself possible over every ordered group.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Balance

open Finset

variable {J K R : Type*} [Fintype J] [AddCommGroup R] {A : K → J → ℤ}
  {x z : J → R} {y : J → ℤ} {i j : J} {k : K}

variable [LinearOrder R] [IsOrderedAddMonoid R]

variable [Fintype K]

theorem cover_entry (s : Balanced A x) (p : ∀ i, 0 ≤ x i) (h : j ∈ used x) :
    ∃ y ∈ probes A, Qualifies A y ∧ j ∈ used y ∧ used y ⊆ used x := by
  suffices aux : ∀ n : ℕ, ∀ z : J → R, (used z).ncard < n →
      Balanced A z → (∀ i, 0 ≤ z i) → j ∈ used z →
      ∃ y ∈ probes A, Qualifies A y ∧ j ∈ used y ∧ used y ⊆ used z from
    aux _ x (Nat.lt_succ_self _) s p h
  intro n
  induction n with
  | zero => exact fun _ k => (Nat.not_lt_zero _ k).elim
  | succ n ih =>
    intro w m t q u
    obtain ⟨y,e,g,l⟩ := positive_probe t q ⟨j,u⟩
    by_cases v : j ∈ used y
    · exact ⟨_,e,g,v,l⟩
    have a : ∃ i, 0 < y i := by
      obtain ⟨i,b⟩ := g.2.2
      exact ⟨i,lt_of_le_of_ne (g.2.1 _) (Ne.symm b)⟩
    obtain ⟨i,r,b⟩ := least_ratio q a
    let z := y i • w - fun k => y k • w i
    have eq (k) : z k = y i • w k - y k • w i := rfl
    have sz : Balanced A z := (t.scale _).sub (g.1.replace_unit _)
    have pz : ∀ k, 0 ≤ z k := fun k => by rw [eq]; exact sub_nonneg.mpr (b k)
    have lz : used z ⊂ used w := by
      refine ⟨fun k a' d => ?_,fun r' => r' (l r.ne') (by rw [eq,sub_self])⟩
      have f : y k = 0 := by_contra fun o => l o d
      exact a' (by rw [eq,d,f,smul_zero,zero_smul,sub_zero])
    have jz : j ∈ used z := by
      have f : y j = 0 := by_contra fun o => v o
      change z j ≠ 0
      rw [eq,f,zero_smul,sub_zero]
      exact (zsmul_pos (lt_of_le_of_ne (q _) (Ne.symm u)) r).ne'
    obtain ⟨u',a',b',c',d'⟩ := ih z (lt_of_lt_of_le (Set.ncard_lt_ncard lz)
      (Nat.le_of_lt_succ m)) sz pz jz
    exact ⟨_,a',b',c',d'.trans lz.1⟩

def Covered (A : K → J → ℤ) (D : Set J) :=
  ∀ j ∈ D, ∃ y ∈ probes A, Qualifies A y ∧ j ∈ used y ∧ used y ⊆ D

theorem exact_support [Nontrivial R] {D : Set J} :
    (∃ x : J → R, Balanced A x ∧ (∀ i, 0 ≤ x i) ∧ used x = D) ↔ Covered A D := by
  constructor
  · rintro ⟨x,s,p,rfl⟩
    exact fun _ h => cover_entry s p h
  intro q
  have f (j : D) : ∃ x : J → R, Balanced A x ∧ (∀ i, 0 ≤ x i) ∧ j.val ∈ used x ∧ used x ⊆ D := by
    obtain ⟨y,_,t,u,v⟩ := q _ j.property
    obtain ⟨x,s,p,e⟩ := t.realize (R := R)
    exact ⟨x,s,p,by rw [e]; exact u,e.le.trans v⟩
  choose x s p h l using f
  let w := fun i => ∑ j : D, x j i
  refine ⟨w,?_,fun i => sum_nonneg fun j _ => p j i,Set.ext fun i => ?_⟩
  · intro k
    unfold test w
    simp only [Finset.smul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => s j k
  constructor
  · intro u
    by_contra n
    exact u (sum_eq_zero fun j _ => by_contra fun b => n (l j b))
  intro t
  let j : D := ⟨i,t⟩
  intro e
  exact h j ((sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => x j i)
    (fun j _ => p j i)).mp e j (mem_univ _))

#print axioms cover_entry
#print axioms exact_support

end Balance

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
