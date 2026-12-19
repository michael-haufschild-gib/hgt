import GaloisForLFunctions.HTGeometry.Distinctions.Families.Basis

/-!
# Missing reports and singleton traces

On the generators avoiding x, the report omitting just K needs a
column private to K. Each missing private column therefore removes
a different report. A double count bounds the number of singleton
traces by the spare incidence capacity of the other columns.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families.Basis

section Incidence

variable {X : Type*} [Finite X] {U : Set X} {A : Set (Set X)} {d : ℕ}

theorem mass_lower (h : ∀ K ∈ U, 3 ≤ (affirmative A K).ncard) :
    3 * U.ncard ≤ sumOn A (fun P => (U ∩ P).ncard) := by
  have l := sumOn_le (A := U) (f := fun _ => 3)
    (g := fun K => (affirmative A K).ncard) h
  rw [sumOn_const,Nat.mul_comm] at l
  exact l.trans_eq (sumOn_swap U A (fun K P => K ∈ P))

theorem mass_bound (l : ∀ K ∈ U, 3 ≤ (affirmative A K).ncard)
    (m : ∀ P ∈ A, P.ncard ≤ d) : 3 * U.ncard ≤ d * A.ncard := by
  have h := sumOn_le (A := A) (f := fun P => (U ∩ P).ncard)
    (g := fun _ => d) (fun P p => (Set.ncard_le_ncard Set.inter_subset_right).trans (m P p))
  rw [sumOn_const,Nat.mul_comm] at h
  exact (mass_lower l).trans h

def smallTraces (U : Set X) (A : Set (Set X)) :=
  {P ∈ A | (U ∩ P).ncard ≤ 1}

theorem spare (l : ∀ K ∈ U, 3 ≤ (affirmative A K).ncard)
    (m : ∀ P ∈ A, P.ncard ≤ 3) :
    3 * U.ncard + 2 * (smallTraces U A).ncard ≤ 3 * A.ncard := by
  refine (Nat.add_le_add_right (mass_lower l) _).trans ?_
  rw [smallTraces,← sumOn_indicator,← sumOn_mul,← sumOn_add,
    Nat.mul_comm 3 A.ncard,← sumOn_const]
  refine sumOn_le fun P p => ?_
  have b : (U ∩ P).ncard ≤ 3 := (Set.ncard_le_ncard Set.inter_subset_right).trans (m P p)
  split <;> omega

end Incidence

variable {I : Type*} [Finite I] {B : Set (Set I)} {R K : Set I} {x : I}

theorem row_degree (t : ∀ K ∈ B, K ⊆ R ∧ K.Nonempty)
    (n : ∀ i, ¬ Abundant (unions B) i) (K) (k : K ∈ B) :
    3 ≤ (affirmative (labels B R) K).ncard := by
  rw [label_row k (t K k).1,label_rank]
  exact three_profiles (generated_closed _) (empty_generated _) n (in_unions k) (t K k).2

theorem avoidance_degree (t : ∀ K ∈ B, K ⊆ R ∧ K.Nonempty)
    (n : ∀ i, ¬ Abundant (unions B) i) (K) (k : K ∈ negative B x) :
    3 ≤ (affirmative (labels B R \ {affirmative B x}) K).ncard := by
  have e : affirmative (labels B R \ {affirmative B x}) K = affirmative (labels B R) K := by
    refine Set.ext fun P => ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,?_⟩,p.2⟩⟩
    exact fun (w : P = affirmative B x) => k.2 (show K ∈ affirmative B x from w.le p.2).2
  rw [e]
  exact row_degree t n _ k.1

def missing (B : Set (Set I)) (x : I) :=
  𝒫 (negative B x) \ report B '' negative (unions B) x

theorem missing_count (B : Set (Set I)) (x : I) :
    (missing B x).ncard + (negative (unions B) x).ncard = 2 ^ (negative B x).ncard := by
  have e := Set.ncard_sdiff_add_ncard_of_subset (negative_reports B x)
  rwa [negative_report_count,Set.ncard_powerset] at e

/-- The omitted-generator test either costs a missing report or a
column whose incidence set meets the surviving generators only at K. -/
theorem singleton_charge (l : ∀ K ∈ B, K ⊆ R) (x : I) :
    (negative B x).ncard ≤
      (smallTraces (negative B x) (labels B R \ {affirmative B x})).ncard +
        (missing B x).ncard := by
  let U := negative B x
  let W := smallTraces U (labels B R \ {affirmative B x})
  have j : Set.InjOn (fun K => ({K} : Set (Set I))) U :=
    fun K _ T _ e => show K = T from (Set.ext_iff.mp e K).mp rfl
  have a : (fun K => ({K} : Set (Set I))) '' U ⊆
      (fun P => U ∩ P) '' W ∪ (fun Q => U \ Q) '' missing B x := by
    rintro _ ⟨K,k,rfl⟩
    by_cases p : U \ {K} ∈ report B '' negative (unions B) x
    · obtain ⟨S,_,e⟩ := p
      have c : ¬ K ⊆ S := fun v => ((Set.ext_iff.mp e K).mp ⟨k.1,v⟩).2 rfl
      obtain ⟨z,m,w⟩ := Set.not_subset.mp c
      have s : U ∩ affirmative B z = {K} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨⟨k,k.1,m⟩,fun T f =>
          by_contra fun b => w (((Set.ext_iff.mp e T).mpr ⟨f.1,b⟩).2 f.2.2)⟩
      have q : affirmative B z ≠ affirmative B x :=
        fun r => k.2 (show K ∈ affirmative B x from r.le ⟨k.1,m⟩).2
      exact Or.inl ⟨affirmative B z,⟨⟨⟨z,l _ k.1 m,rfl⟩,q⟩,by rw [s,Set.ncard_singleton]⟩,s⟩
    refine Or.inr ⟨U \ {K},⟨Set.mem_powerset Set.sdiff_subset,p⟩,?_⟩
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨⟨k,fun c => c.2 rfl⟩,
      fun T t => by_contra fun w => t.2 ⟨t.1,w⟩⟩
  have b := (Set.ncard_le_ncard a).trans (Set.ncard_union_le _ _)
  rw [j.ncard_image] at b
  exact b.trans (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le)

theorem three_capacity (t : ∀ K ∈ B, K ⊆ R ∧ K.Nonempty)
    (n : ∀ i, ¬ Abundant (unions B) i) (v : x ∈ R)
    (m : ∀ P ∈ labels B R, P.ncard ≤ 3) :
    5 * (negative B x).ncard + 2 * (negative (unions B) x).ncard ≤
      3 * ((labels B R).ncard - 1) + 2 * 2 ^ (negative B x).ncard := by
  have h := spare (avoidance_degree (x := x) t n) (fun P p => m _ p.1)
  rw [Set.ncard_sdiff_singleton_of_mem (show affirmative B x ∈ labels B R from ⟨x,v,rfl⟩)] at h
  have a := singleton_charge (fun K k => (t K k).1) x
  have b := missing_count B x
  omega

#print axioms mass_lower
#print axioms mass_bound
#print axioms spare
#print axioms row_degree
#print axioms avoidance_degree
#print axioms missing_count
#print axioms singleton_charge
#print axioms three_capacity

end GaloisForLFunctions.HTGeometry.Distinctions.Families.Basis
