import GaloisForLFunctions.HTGeometry.Distinctions.IntegralDirections

/-!
# Rigidity of minimal positive supports

At a minimal positive support any integer solution using only that
support must be proportional to the original population. Choose
a smallest ratio by cross multiplication, so the argument works
also in discrete and non-Archimedean ordered groups.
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

def Ray (A : K → J → ℤ) (x : J → R) :=
  Balanced A x ∧ (∀ i, 0 ≤ x i) ∧ (used x).Nonempty ∧
    ∀ z : J → R, Balanced A z → (∀ i, 0 ≤ z i) → (used z).Nonempty →
      used z ⊆ used x → used x ⊆ used z

omit [IsOrderedAddMonoid R] in
theorem minimal_support (s : Balanced A x) (p : ∀ i, 0 ≤ x i) (u : (used x).Nonempty) :
    ∃ z : J → R, Ray A z ∧ used z ⊆ used x := by
  let F := {D : Set J | D ⊆ used x ∧ ∃ v : J → R, Balanced A v ∧
    (∀ i, 0 ≤ v i) ∧ (used v).Nonempty ∧ used v = D}
  have h : F.Nonempty := ⟨_,Set.Subset.rfl,x,s,p,u,rfl⟩
  obtain ⟨_,⟨a,z,t,q,b,rfl⟩,m⟩ := F.toFinite.exists_minimal h
  exact ⟨z,⟨t,q,b,fun v e f d r => m ⟨r.trans a,v,e,f,d,rfl⟩ r⟩,a⟩

omit [Fintype J] in
theorem ratio_trans {l : J} (p : 0 < y i) (q : 0 < y j) (r : 0 < y l)
    (a : y j • x i ≤ y i • x j) (b : y l • x j ≤ y j • x l) : y l • x i ≤ y i • x l := by
  apply (zsmul_le_zsmul_iff_right q).mp
  calc
    _ = y l • y j • x i := smul_comm _ _ _
    _ ≤ y l • y i • x j := zsmul_le_zsmul_right r.le a
    _ = y i • y l • x j := smul_comm _ _ _
    _ ≤ y i • y j • x l := zsmul_le_zsmul_right p.le b
    _ = _ := smul_comm _ _ _

theorem least_ratio (p : ∀ i, 0 ≤ x i) (n : ∃ j, 0 < y j) :
    ∃ i, 0 < y i ∧ ∀ j, y j • x i ≤ y i • x j := by
  let P := {j | 0 < y j}
  let Q := fun i => {j ∈ P | y i • x j ≤ y j • x i}
  obtain ⟨i,t,m⟩ := Set.Finite.exists_minimalFor Q P P.toFinite n
  change 0 < y i at t
  refine ⟨i,t,fun j => ?_⟩
  by_cases u : 0 < y j
  · rcases le_total (y j • x i) (y i • x j) with a|b
    · exact a
    have l : Q j ⊆ Q i := fun _ h => ⟨h.1,ratio_trans h.1 u t h.2 b⟩
    exact (m u l (show i ∈ Q i from ⟨t,le_rfl⟩)).2
  have k := zsmul_le_zsmul_left (p i) (le_of_not_gt u)
  rw [zero_smul] at k
  exact k.trans (zsmul_nonneg (p j) t.le)

theorem Ray.rigid (h : Ray A x) (s : Balanced A y) (l : used y ⊆ used x)
    (n : ∃ j, 0 < y j) :
    ∃ i, 0 < y i ∧ 0 < x i ∧ ∀ j, y i • x j = y j • x i := by
  obtain ⟨i,t,m⟩ := least_ratio h.2.1 n
  have u : i ∈ used x := l t.ne'
  refine ⟨i,t,lt_of_le_of_ne (h.2.1 _) (Ne.symm u),?_⟩
  let z := y i • x - fun j => y j • x i
  have q : Balanced A z := (h.1.scale _).sub (s.replace_unit _)
  have v (j : J) : z j = y i • x j - y j • x i := rfl
  have p : ∀ j, 0 ≤ z j := fun j => by rw [v]; exact sub_nonneg.mpr (m j)
  have r : used z ⊆ used x := by
    intro j w
    by_contra a
    have b : x j = 0 := by_contra fun t' => a t'
    have c : y j = 0 := by_contra fun t' => a (l t')
    exact w (by rw [v,b,c,smul_zero,zero_smul,sub_zero])
  intro j
  by_contra a
  have f : j ∈ used z := fun e => a (sub_eq_zero.mp ((v _).symm.trans e))
  exact h.2.2.2 z q p ⟨_,f⟩ r u (by rw [v,sub_self])

theorem Ray.full_support (h : Ray A x) (s : Balanced A y) (l : used y ⊆ used x)
    (n : ∃ j, 0 < y j) : (∀ j, 0 ≤ y j) ∧ used y = used x := by
  obtain ⟨i,t,f,m⟩ := h.rigid s l n
  constructor
  · intro j
    apply (zsmul_le_zsmul_iff_left f).mp
    rw [zero_smul,← m]
    exact zsmul_nonneg (h.2.1 _) t.le
  apply Set.Subset.antisymm l
  intro j k e
  have a := m j
  rw [e,zero_smul] at a
  exact (zsmul_pos (lt_of_le_of_ne (h.2.1 j) (Ne.symm k)) t).ne' a

#print axioms minimal_support
#print axioms least_ratio
#print axioms Ray.rigid
#print axioms Ray.full_support

end Balance

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
