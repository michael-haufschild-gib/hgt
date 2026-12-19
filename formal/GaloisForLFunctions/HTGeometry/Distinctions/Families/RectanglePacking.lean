import GaloisForLFunctions.HTGeometry.Distinctions.Families.RowBarrier

/-!
# Opposite rectangles and incidences

Each test P marks rows not contained in P. A class of pairs avoiding
P is a rectangle. When the rectangles are disjoint, their total area
bounds all incidences with the marked rows of a third class. Equality
forces a zero mark count on at least one side of each rectangle.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary

variable {I : Type*} {U A B D : Set (Set I)} {P : Set I} {k : ℕ}

def marks (A : Set (Set I)) (P : Set I) := {S ∈ A | ¬ S ⊆ P}

def incidence (U A : Set (Set I)) :=
  {r : Set I × Set I | r.1 ∈ U ∧ r.2 ∈ marks A r.1}

def rectangles (U B D : Set (Set I)) :=
  {r : Set I × Set I | ∃ P ∈ U, r.1 ∈ below B P ∧ r.2 ∈ below D P}

private theorem area {a b c p q : ℕ} (r : p + b = k) (s : q + c = k)
    (t : a + b + c ≤ k) : k * a + b * c ≤ p * q := by
  have h := Nat.mul_le_mul_left k t
  have m : k * k = (p + b) * (q + c) := by rw [r,s]
  have n : k * b = (q + c) * b := by rw [s]
  have j : k * c = (p + b) * c := by rw [r]
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at m
  rw [Nat.add_mul,Nat.mul_comm q b,Nat.mul_comm c b] at n
  rw [Nat.add_mul] at j
  omega

variable [Finite I]

theorem marks_split (A : Set (Set I)) (P : Set I) :
    (below A P).ncard + (marks A P).ncard = A.ncard := by
  have e : below A P ∪ marks A P = A := Set.ext fun S =>
    ⟨fun b => b.elim (fun t => t.1) (fun t => t.1),fun s =>
      (em (S ⊆ P)).elim (fun l => Or.inl ⟨s,l⟩) (fun n => Or.inr ⟨s,n⟩)⟩
  exact (Set.ncard_union_eq (show Disjoint (below A P) (marks A P) from
    Set.disjoint_left.mpr fun _ l r => r.2 l.2)).symm.trans (congrArg Set.ncard e)

private theorem inc_insert (n : P ∉ U) (A : Set (Set I)) :
    (incidence (insert P U) A).ncard = (marks A P).ncard + (incidence U A).ncard := by
  have e : incidence (insert P U) A = ({P} ×ˢ marks A P) ∪ incidence U A := by
    refine Set.ext fun ⟨Q,S⟩ => ⟨?_,?_⟩
    · rintro ⟨(rfl|q),s⟩
      · exact Or.inl ⟨rfl,s⟩
      exact Or.inr ⟨q,s⟩
    rintro (⟨rfl,s⟩|⟨q,s⟩)
    · exact ⟨Or.inl rfl,s⟩
    exact ⟨Or.inr q,s⟩
  have d : Disjoint ({P} ×ˢ marks A P) (incidence U A) :=
    Set.disjoint_left.mpr fun r p q => n ((show r.1 = P from p.1) ▸ q.1)
  rw [e,Set.ncard_union_eq d,Set.ncard_prod,Set.ncard_singleton,Nat.one_mul]

private theorem rect_insert
    (n : ∀ Q ∈ U, ∀ S ∈ below B P, ∀ T ∈ below D P,
      S ∈ below B Q → T ∈ below D Q → False) :
    (rectangles (insert P U) B D).ncard =
      (below B P).ncard * (below D P).ncard + (rectangles U B D).ncard := by
  have e : rectangles (insert P U) B D =
      (below B P ×ˢ below D P) ∪ rectangles U B D := by
    refine Set.ext fun r => ⟨?_,?_⟩
    · rintro ⟨Q,(rfl|q),s,t⟩
      · exact Or.inl ⟨s,t⟩
      exact Or.inr ⟨Q,q,s,t⟩
    rintro (⟨s,t⟩|⟨Q,q,s,t⟩)
    · exact ⟨P,Or.inl rfl,s,t⟩
    exact ⟨Q,Or.inr q,s,t⟩
  have d : Disjoint (below B P ×ˢ below D P) (rectangles U B D) := by
    refine Set.disjoint_left.mpr ?_
    rintro r ⟨s,t⟩ ⟨Q,q,a,b⟩
    exact n Q q _ s _ t a b
  rw [e,Set.ncard_union_eq d,Set.ncard_prod]

private theorem pack_all (b : B.ncard = k) (d : D.ncard = k)
    (h : ∀ P ∈ U, (marks A P).ncard + (marks B P).ncard + (marks D P).ncard ≤ k)
    (f : ∀ P ∈ U, ∀ Q ∈ U, ∀ S ∈ below B P, ∀ T ∈ below D P,
      S ∈ below B Q → T ∈ below D Q → P = Q) (V : Set (Set I)) (l : V ⊆ U) :
    k * (incidence V A).ncard ≤ (rectangles V B D).ncard ∧
    ((rectangles V B D).ncard ≤ k * (incidence V A).ncard →
      ∀ P ∈ V, (marks B P).ncard = 0 ∨ (marks D P).ncard = 0) := by
  have v := Set.toFinite V
  induction V, v using Set.Finite.induction_on with
  | empty =>
    have a : incidence ∅ A = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨_,q⟩ =>
      Set.notMem_empty _ q.1
    rw [a,Set.ncard_empty,Nat.mul_zero]
    exact ⟨Nat.zero_le _,fun _ _ p => (Set.notMem_empty _ p).elim⟩
  | @insert P V n _ ih =>
    have a := l (Set.mem_insert P V)
    have g : V ⊆ U := fun _ p => l (Or.inr p)
    obtain ⟨r,t⟩ := ih g
    have m := area ((marks_split B P).trans b) ((marks_split D P).trans d) (h P a)
    have w := rect_insert (P := P) (U := V) (B := B) (D := D)
      (fun Q q S s T j z i => n ((f P a Q (g q) S s T j z i).symm ▸ q))
    rw [inc_insert n,w,Nat.mul_add]
    refine ⟨by omega,fun h' Q q => ?_⟩
    rcases q with eq|q
    · rw [show Q = P from eq]
      exact Nat.mul_eq_zero.mp (show (marks B P).ncard * (marks D P).ncard = 0 by omega)
    exact t (by omega) Q q

theorem packing (p : 0 < k) (b : B.ncard = k) (d : D.ncard = k)
    (h : ∀ P ∈ U, (marks A P).ncard + (marks B P).ncard + (marks D P).ncard ≤ k)
    (f : ∀ P ∈ U, ∀ Q ∈ U, ∀ S ∈ below B P, ∀ T ∈ below D P,
      S ∈ below B Q → T ∈ below D Q → P = Q) :
    (incidence U A).ncard ≤ k ∧ ((incidence U A).ncard = k →
      ∀ P ∈ U, (marks B P).ncard = 0 ∨ (marks D P).ncard = 0) := by
  obtain ⟨v,w⟩ := pack_all b d h f U Set.Subset.rfl
  have l : rectangles U B D ⊆ B ×ˢ D := by
    rintro _ ⟨_,_,s,t⟩
    exact ⟨s.1,t.1⟩
  have r := Set.ncard_le_ncard l
  rw [Set.ncard_prod,b,d] at r
  exact ⟨Nat.le_of_mul_le_mul_left (v.trans r) p,fun a => w (by rw [a]; exact r)⟩

#print axioms marks_split
#print axioms packing

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Boundary
