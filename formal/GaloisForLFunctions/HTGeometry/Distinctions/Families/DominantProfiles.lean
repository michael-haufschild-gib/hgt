import GaloisForLFunctions.HTGeometry.Distinctions.Families.RectanglePacking

/-!
# Minimal maximal-negative profiles

A profile is the largest row missing a column. Minimal profiles under
inclusion represent columns whose occurrence sets cannot be enlarged.
Every nonempty row is marked by at least one such profile.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary

variable {I : Type*} {C : Set (Set I)} {R P S T : Set I} {x y : I}

def minimalProfiles (C : Set (Set I)) (R : Set I) :=
  {P ∈ profiles C R | ∀ Q ∈ profiles C R, Q ⊆ P → P ⊆ Q}

def tests (C : Set (Set I)) (R : Set I) (x y : I) :=
  {P ∈ minimalProfiles C R | P ≠ lastNo C x ∧ P ≠ lastNo C y}

def trimmed (C : Set (Set I)) (x y : I) :=
  opposite C x y \ {lastNo C x}

theorem tests_comm (C : Set (Set I)) (R : Set I) (x y : I) :
    tests C R x y = tests C R y x :=
  Set.ext fun _ => ⟨fun p => ⟨p.1,p.2.2,p.2.1⟩,fun p => ⟨p.1,p.2.2,p.2.1⟩⟩

theorem below_test (p : P ∈ minimalProfiles C R) (t : T ∈ profiles C R) (l : T ⊆ P) :
    T = P := Set.Subset.antisymm l (p.2 _ t l)

theorem outside_test (p : P ∈ minimalProfiles C R) (q : P ≠ S)
    (s : S ∈ profiles C R) : ¬ S ⊆ P :=
  fun l => q (below_test p s l).symm

theorem on_opposite (s : S ∈ opposite C x y) : S ⊆ lastNo C x :=
  (below_lastNo s.1.1).mpr s.1.2

theorem on_zero (s : S ∈ bothNo C x y) :
    S ⊆ lastNo C x ∧ S ⊆ lastNo C y :=
  ⟨(below_lastNo s.1.1).mpr s.1.2,(below_lastNo s.1.1).mpr s.2⟩

theorem not_profile_zero (p : lastNo C x ∈ minimalProfiles C R)
    (q : lastNo C y ∈ minimalProfiles C R) (j : lastNo C x ≠ lastNo C y)
    (s : S ∈ bothNo C x y) : S ∉ profiles C R :=
  fun t => j ((below_test p t (on_zero s).1).symm.trans (below_test q t (on_zero s).2))

theorem not_profile_trim (p : lastNo C x ∈ minimalProfiles C R) (s : S ∈ trimmed C x y) :
    S ∉ profiles C R :=
  fun t => s.2 (below_test p t (on_opposite s.1))

variable [Finite I]

theorem profile_row (u : UnionClosed C) (e : ∅ ∈ C) (p : P ∈ profiles C R) : P ∈ C := by
  obtain ⟨z,_,rfl⟩ := p
  exact lastNo_row u e z

theorem minimal_of_frequency (u : UnionClosed C) (e : ∅ ∈ C) (p : x ∈ R)
    (h : ∀ z ∈ R, affirmative C x ⊆ affirmative C z → frequency C z ≤ frequency C x) :
    lastNo C x ∈ minimalProfiles C R := by
  refine ⟨⟨x,p,rfl⟩,?_⟩
  rintro _ ⟨z,q,rfl⟩ l
  have a := missing_lastNo (show x ∉ lastNo C z from fun b => lastNo_absent C x (l b))
  exact ((lastNo_eq_iff u e).mpr (Set.eq_of_subset_of_ncard_le a (h _ q a))).le

theorem win_profile (u : UnionClosed C) (e : ∅ ∈ C)
    (w : ∃ y ∈ R, y ≠ x ∧ Abundant (negative C x) y) :
    ∃ y ∈ R, Abundant (negative C x) y ∧ lastNo C y ∈ minimalProfiles C R ∧
      lastNo C x ≠ lastNo C y := by
  let A := {y ∈ R | Abundant (negative C x) y}
  obtain ⟨z,r,_,t⟩ := w
  obtain ⟨y,⟨q,a⟩,m⟩ := Set.exists_max_image A (frequency C) (Set.toFinite _) ⟨z,r,t⟩
  refine ⟨y,q,a,minimal_of_frequency u e q ?_,?_⟩
  · intro i p l
    have f : opposite C x y ⊆ opposite C x i :=
      fun _ s => ⟨s.1,(l ⟨s.1.1,s.2⟩).2⟩
    have b : frequency (negative C x) y ≤ frequency (negative C x) i :=
      Set.ncard_le_ncard f
    exact m _ ⟨p,le_trans a (Nat.mul_le_mul_left _ b)⟩
  have f : 0 < (negative C x).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨∅,e,Set.notMem_empty _⟩
  change (negative C x).ncard ≤ 2 * (opposite C x y).ncard at a
  have g : 0 < (opposite C x y).ncard := by omega
  obtain ⟨S,s⟩ := (Set.ncard_pos (Set.toFinite _)).mp g
  exact fun b => lastNo_absent C y (b.le (on_opposite s s.2))

theorem maximal_opposite (u : UnionClosed C) (e : ∅ ∈ C)
    (p : lastNo C x ∈ minimalProfiles C R) (q : lastNo C y ∈ minimalProfiles C R)
    (j : lastNo C x ≠ lastNo C y) : lastNo C x ∈ opposite C x y :=
  ⟨⟨lastNo_row u e x,lastNo_absent C x⟩,by_contra fun n =>
    j (below_test q p.1 ((below_lastNo (lastNo_row u e x)).mpr n))⟩

theorem covered (l : ∀ S ∈ C, S ⊆ R) (s : S ∈ bothNo C x y) (m : S.Nonempty) :
    ∃ P ∈ tests C R x y, ¬ S ⊆ P := by
  obtain ⟨z,v⟩ := m
  let A := {P ∈ profiles C R | ¬ S ⊆ P}
  have g : lastNo C z ∈ A :=
    ⟨⟨z,l _ s.1.1 v,rfl⟩,fun t => lastNo_absent C z (t v)⟩
  obtain ⟨P,⟨p,n⟩,r⟩ := (Set.toFinite A).exists_minimal ⟨_,g⟩
  refine ⟨P,⟨⟨p,fun Q q w => r ⟨q,fun b => n (b.trans w)⟩ w⟩,?_,?_⟩,n⟩
  · exact fun b => n ((on_zero s).1.trans b.ge)
  exact fun b => n ((on_zero s).2.trans b.ge)

theorem profile_lower (u : UnionClosed C) (e : ∅ ∈ C) (r : R ∈ C)
    (v : x ∈ R) (w : y ∈ R)
    (p : lastNo C x ∈ minimalProfiles C R) (q : lastNo C y ∈ minimalProfiles C R)
    (j : lastNo C x ≠ lastNo C y) :
    (profiles C R).ncard ≤ (bothYes C x y).ncard + 1 ∧
    ((profiles C R).ncard = (bothYes C x y).ncard + 1 →
      bothYes C x y ⊆ insert R (profiles C R)) := by
  let A := profiles C R \ {lastNo C x,lastNo C y}
  have a : insert R A ⊆ bothYes C x y := by
    rintro S (rfl|s)
    · exact ⟨⟨r,v⟩,w⟩
    have b := profile_row u e s.1
    exact ⟨⟨b,by_contra fun n => s.2 (Or.inl (below_test p s.1 ((below_lastNo b).mpr n)))⟩,
      by_contra fun n => s.2 (Or.inr (below_test q s.1 ((below_lastNo b).mpr n)))⟩
  have t : {lastNo C x,lastNo C y} ⊆ profiles C R := by
    rintro _ (rfl|rfl)
    · exact p.1
    exact q.1
  have d := Set.ncard_sdiff_add_ncard_of_subset t
  rw [Set.ncard_pair j] at d
  change A.ncard + 2 = _ at d
  have b := Set.ncard_insert_of_notMem (show R ∉ A from
    fun f => no_profile_above Set.Subset.rfl f.1)
  have c := Set.ncard_le_ncard a
  refine ⟨by omega,fun h => ?_⟩
  have g := Set.eq_of_subset_of_ncard_le a (by omega)
  exact g.ge.trans (fun _ s => s.elim (fun t => Or.inl t) (fun t => Or.inr t.1))

#print axioms tests_comm
#print axioms below_test
#print axioms outside_test
#print axioms on_opposite
#print axioms on_zero
#print axioms not_profile_zero
#print axioms not_profile_trim
#print axioms profile_row
#print axioms minimal_of_frequency
#print axioms win_profile
#print axioms maximal_opposite
#print axioms covered
#print axioms profile_lower

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary
