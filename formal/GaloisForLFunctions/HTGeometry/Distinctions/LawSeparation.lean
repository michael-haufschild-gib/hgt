import GaloisForLFunctions.HTGeometry.Distinctions.LawClassification

/-!
# Separating general inputs from first distinctions

The unrestricted inputs give an ideal of negligible differences.
The first distinctions give a subspace for disagreement. No mixed
constraint survives. For finitely many unrestricted inputs, every
law is parallel reading of a uniquely determined subset of inputs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I : Type u} {B : Set I} {K V J : Set (Set I)}

theorem zero_toggle (S : Set I) : toggle ∅ S = S := by ext i; simp [mem_toggle]

theorem toggle_zero (S : Set I) : toggle S ∅ = S := by ext i; simp [mem_toggle]

theorem toggle_same (S : Set I) : toggle S S = ∅ := by ext i; simp [mem_toggle]

theorem toggle_commute (S T : Set I) : toggle S T = toggle T S := by
  ext i; simp only [mem_toggle]; tauto

theorem toggle_twice (S T : Set I) : toggle S (toggle S T) = T := by
  ext i; simp only [mem_toggle]; tauto

theorem toggle_assoc (S T U : Set I) : toggle (toggle S T) U = toggle S (toggle T U) := by
  ext i; simp only [mem_toggle]; tauto

theorem toggle_parts (D B : Set I) : toggle (D ∩ B) (D \ B) = D := by
  ext i; simp only [mem_toggle,Set.mem_sdiff,Set.mem_inter_iff]; tauto

theorem toggle_subset (S T : Set I) : toggle S T ⊆ S ∪ T := by
  intro i k
  exact or_iff_not_imp_left.mpr fun n => by_contra fun h => k (iff_of_false n h)

theorem Linear.shift (l : Linear K) {S : Set I} (h : S ∈ K) (T : Set I) :
    toggle S T ∈ K ↔ T ∈ K :=
  ⟨fun k => toggle_twice S T ▸ l.2 h k,fun k => l.2 h k⟩

/-- Ideals may contain the whole index set. -/
def Down (K : Set (Set I)) : Prop :=
  ∀ ⦃D S⦄, D ∈ K → S ⊆ D → S ∈ K

def Ideal (K : Set (Set I)) : Prop :=
  ∅ ∈ K ∧ Down K ∧ ∀ ⦃D S⦄, D ∈ K → S ∈ K → D ∪ S ∈ K

theorem ideal_iff : Ideal K ↔ Linear K ∧ Down K := by
  constructor
  · rintro ⟨z,d,v⟩
    exact ⟨⟨z,fun _ _ i j => d (v i j) (toggle_subset _ _)⟩,d⟩
  rintro ⟨l,d⟩
  refine ⟨l.1,d,fun S T i j => ?_⟩
  have w := l.2 i (d j (Set.sdiff_subset (t := S)))
  rwa [show toggle S (T \ S) = S ∪ T from by
    ext x; simp only [mem_toggle,Set.mem_sdiff,Set.mem_union]; tauto] at w

theorem linear_iff : Valid Set.univ K ↔ Linear K := by
  refine ⟨And.left,fun l => ⟨l,?_⟩⟩
  intro D S _ _ k
  rw [Set.eq_empty_iff_forall_notMem.mpr (show ∀ i, i ∉ S from
    fun _ v => k v (Set.mem_univ _))]
  exact l.1

theorem unrestricted_iff : Valid ∅ K ↔ Ideal K := by
  rw [ideal_iff]
  exact ⟨fun g => ⟨g.1,fun _ _ i j => g.2 i j (fun _ _ k => k.elim)⟩,
    fun g => ⟨g.1,fun _ _ i j _ => g.2 i j⟩⟩

def part (B : Set I) (K : Set (Set I)) : Set (Set I) := {S | S ∈ K ∧ S ⊆ B}

def combine (B : Set I) (V J : Set (Set I)) : Set (Set I) :=
  {S | S ∩ B ∈ V ∧ S \ B ∈ J}

theorem Linear.part (l : Linear K) (B : Set I) : Linear (Laws.part B K) := by
  refine ⟨⟨l.1,Set.empty_subset _⟩,?_⟩
  rintro S T ⟨i,u⟩ ⟨j,v⟩
  exact ⟨l.2 i j,fun _ h => (toggle_subset S T h).elim (fun k => u k) (fun k => v k)⟩

theorem Valid.outside (k : Valid B K) : Ideal (part Bᶜ K) := by
  apply ideal_iff.mpr
  refine ⟨k.1.part _,?_⟩
  rintro D S ⟨i,u⟩ l
  exact ⟨k.2 i l (l.trans u),l.trans u⟩

theorem Valid.inner (k : Valid B K) {D : Set I} (i : D ∈ K) : D ∩ B ∈ K := by
  have j := k.2 i (show D \ B ⊆ D from Set.sdiff_subset) (fun _ v => v.2)
  have w := k.1.2 i j
  rwa [show toggle D (D \ B) = D ∩ B from by
    ext x; simp only [mem_toggle,Set.mem_inter_iff,Set.mem_sdiff]; tauto] at w

theorem Valid.split (k : Valid B K) : K = combine B (part B K) (part Bᶜ K) := by
  ext D
  constructor
  · intro i
    exact ⟨⟨k.inner i,Set.inter_subset_right⟩,
      k.2 i Set.sdiff_subset (fun _ v => v.2),fun _ v => v.2⟩
  rintro ⟨⟨u,_⟩,v,_⟩
  exact toggle_parts D B ▸ k.1.2 u v

theorem combine_valid (B : Set I) (l : Linear V) (d : Ideal J) : Valid B (combine B V J) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change ∅ ∩ B ∈ V ∧ ∅ \ B ∈ J
    simpa using And.intro l.1 d.1
  · rintro S T ⟨i,j⟩ ⟨u,v⟩
    have a : toggle S T ∩ B = toggle (S ∩ B) (T ∩ B) := by
      ext x; simp only [Set.mem_inter_iff,mem_toggle]; tauto
    have b : toggle S T \ B = toggle (S \ B) (T \ B) := by
      ext x; simp only [Set.mem_sdiff,mem_toggle]; tauto
    exact ⟨a.symm ▸ l.2 i u,b.symm ▸ (ideal_iff.mp d).1.2 j v⟩
  rintro D S ⟨_,j⟩ i k
  have z : S ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ u => k u.1 u.2
  exact ⟨z.symm ▸ l.1,d.2.1 j (fun _ v => ⟨i v.1,v.2⟩)⟩

theorem decomposition :
    Valid B K ↔ Linear (part B K) ∧ Ideal (part Bᶜ K) ∧
      K = combine B (part B K) (part Bᶜ K) := by
  refine ⟨fun h => ⟨h.1.part _,h.outside,h.split⟩,?_⟩
  rintro ⟨l,d,k⟩
  exact k.symm ▸ combine_valid B l d

def kept (K : Set (Set I)) := {i | ({i} : Set I) ∉ K}

theorem Ideal.finite {S : Set I} (d : Ideal K) (s : S.Finite) :
    S ∈ K ↔ ∀ i ∈ S, {i} ∈ K := by
  refine ⟨fun h i p => d.2.1 h (Set.singleton_subset_iff.mpr p),?_⟩
  induction S, s using Set.Finite.induction_on with
  | empty => exact fun _ => d.1
  | @insert i S _ _ ih =>
    intro u
    have p := d.2.2 (u i (.inl rfl)) (ih fun j t => u j (.inr t))
    simpa only [Set.singleton_union] using p

theorem finite_select [Finite I] {F : Operation (∅ : Set I)} (h : Natural F)
    {X : Type u} (a : Family ∅ X) (x y : X) :
    (F X a) x y ↔ ∀ i ∈ kept (kernel F), a.val i x y := by
  rw [h.formula,(unrestricted_iff.mp h.valid).finite (Set.toFinite _)]
  exact ⟨fun p i k => by_contra fun n => k (p i n),
    fun g i m => by_contra fun n => m (g i n)⟩

#print axioms ideal_iff
#print axioms linear_iff
#print axioms unrestricted_iff
#print axioms Valid.split
#print axioms combine_valid
#print axioms decomposition
#print axioms Ideal.finite
#print axioms finite_select

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
