import GaloisForLFunctions.HTGeometry.Distinctions.QuestionAddition
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Minimal information distinguishing a weighted population

The histories and every reading are arbitrary. A signed weight is
a difference between populations, or more generally takes values
in any abelian group. A collection detects it if the sum on some
joint answer class is nonzero. Every detection on finitely many
histories contains a finite inclusion-minimal detection, even
when the supply of readings is infinite.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o : X}

def total (w : X → R) (C : Set X) : R := ∑ x, if x ∈ C then w x else 0

def block (F : I → Setoid X) (A : Set I) (o : X) : Set X :=
  {x | ∀ i ∈ A, F i o x}

def Detects (F : I → Setoid X) (w : X → R) (A : Set I) :=
  ∃ o, total w (block F A o) ≠ 0

def Essential (F : I → Setoid X) (w : X → R) (A : Set I) :=
  Detects F w A ∧ ∀ B ⊆ A, Detects F w B → A ⊆ B

def Readable (F : I → Setoid X) (A : Set I) (C : Set X) :=
  ∀ o x, x ∈ block F A o → (o ∈ C ↔ x ∈ C)

omit [Fintype X] in
theorem block_eq {x : X} : block F A x = block F A o ↔ x ∈ block F A o := by
  refine ⟨fun e => e ▸ (show x ∈ block F A x from fun i _ => (F i).refl x),?_⟩
  intro h
  ext y
  exact ⟨fun a i l => (F i).trans (h i l) (a i l),
    fun a i l => (F i).trans ((F i).symm (h i l)) (a i l)⟩

/-- Testing entire classes or arbitrary unions of them gives the same criterion. -/
theorem invisible (n : ¬Detects F w A) {C : Set X} (h : Readable F A C) :
    total w C = 0 := by
  let f := block F A
  unfold total
  rw [← Finset.sum_fiberwise Finset.univ f]
  apply Finset.sum_eq_zero
  intro S _
  rw [Finset.sum_filter]
  by_cases r : S ∈ Set.range f
  · obtain ⟨o,rfl⟩ := r
    by_cases v : o ∈ C
    · have e : total w (block F A o) = 0 := by_contra fun t => n ⟨o,t⟩
      refine Eq.trans ?_ e
      apply Finset.sum_congr rfl
      intro x _
      by_cases g : f x = f o
      · have u := block_eq.mp g
        rw [if_pos g,if_pos ((h _ _ u).mp v),if_pos u]
      rw [if_neg g,if_neg (mt block_eq.mpr g)]
    apply Finset.sum_eq_zero
    intro x _
    by_cases g : f x = f o
    · rw [if_pos g,if_neg (mt (h _ _ (block_eq.mp g)).mpr v)]
    rw [if_neg g]
  exact Finset.sum_eq_zero fun x _ => if_neg fun e => r ⟨x,e⟩

theorem detects_iff : Detects F w A ↔ ∃ C, Readable F A C ∧ total w C ≠ 0 := by
  constructor
  · rintro ⟨o,g⟩
    refine ⟨block F A o,fun x y i => ?_,g⟩
    exact ⟨fun j a h => (F a).trans (j a h) (i a h),
      fun j a h => (F a).trans (j a h) ((F a).symm (i a h))⟩
  rintro ⟨_,h,n⟩
  exact by_contra fun i => n (invisible i h)

theorem Detects.mono (d : Detects F w A) (k : A ⊆ B) : Detects F w B := by
  obtain ⟨C,h,n⟩ := detects_iff.mp d
  exact detects_iff.mpr ⟨C,fun o x g => h o x (fun i a => g i (k a)),n⟩

theorem finite_block (F : I → Setoid X) (A : Set I) (o : X) :
    ∃ B ⊆ A, B.Finite ∧ block F B o = block F A o := by
  let U := {x : X // x ∉ block F A o}
  have g (x : U) : ∃ i ∈ A, ¬F i o x.val :=
    by_contra fun k => x.property fun i l => by_contra fun n => k ⟨_,l,n⟩
  choose a h j using g
  refine ⟨Set.range a,by rintro _ ⟨x,rfl⟩; exact h x,Set.finite_range _,?_⟩
  ext x
  constructor
  · intro l
    exact by_contra fun n => j ⟨x,n⟩ (l _ (Set.mem_range_self _))
  rintro z _ ⟨y,rfl⟩
  exact z _ (h y)

theorem Detects.reduce (d : Detects F w A) : ∃ B ⊆ A, B.Finite ∧ Essential F w B := by
  obtain ⟨o,g⟩ := d
  obtain ⟨S,l,r,e⟩ := finite_block F A o
  let U := {B | B ⊆ S ∧ Detects F w B}
  have f : U.Finite := r.finite_subsets.subset fun _ k => k.1
  obtain ⟨B,⟨a,h⟩,q⟩ := f.exists_minimal ⟨S,Set.Subset.rfl,o,by rw [e]; exact g⟩
  exact ⟨B,a.trans l,r.subset a,h,fun C p k => q ⟨p.trans a,k⟩ p⟩

theorem Essential.finite (d : Essential F w A) : A.Finite := by
  obtain ⟨B,l,t,h⟩ := d.1.reduce
  exact t.subset (d.2 _ l h.1)

theorem Essential.nonempty (d : Essential F w A) (h : total w Set.univ = 0) : A.Nonempty := by
  obtain ⟨o,g⟩ := d.1
  by_contra n
  have l : block F A o = Set.univ := Set.eq_univ_of_forall fun _ i k => (n ⟨i,k⟩).elim
  exact g (l.symm ▸ h)

#print axioms invisible
#print axioms detects_iff
#print axioms Detects.mono
#print axioms finite_block
#print axioms Detects.reduce
#print axioms Essential.finite
#print axioms Essential.nonempty

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
