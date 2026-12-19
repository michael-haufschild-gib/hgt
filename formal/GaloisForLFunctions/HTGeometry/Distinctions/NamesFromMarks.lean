import GaloisForLFunctions.HTGeometry.Distinctions.SymmetryRecoversTheCuts

/-!
# Question names reconstructed from the marks

The two sides give a question without orientation.
A symmetric family of different columns with a third
column available never contains a complementary pair.
Thus all question labels can be replaced by intrinsic
ones.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}

open Statements.Experiments Statements.Experiments.Rows

variable {p q : X → X} {s t : Q → Q} {D E J : Set Q}


def Different (a : Q → Set X) :=
  ∀ i j, a i = a j ∨ a i = (a j)ᶜ → i = j

def Third (Q : Type*) := ∀ i j : Q, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k

def cut (A : Set X) := ({A,Aᶜ} : Set (Set X))

def questions (M : Set (Set X)) := cut '' forced M

theorem cut_compl (A : Set X) : cut Aᶜ = cut A := by
  rw [cut,cut,compl_compl]
  ext T
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_comm]

theorem same_cut : cut A = cut B ↔ A = B ∨ A = Bᶜ := by
  constructor
  · intro e
    exact (show A ∈ cut B from e ▸ (show A ∈ cut A from .inl rfl))
  rintro (rfl|rfl)
  · rfl
  exact cut_compl _

theorem Different.injective (a₀ : Different a) : Function.Injective a :=
  fun i j t => a₀ i j (.inl t)

theorem third (h : Symmetric a) (m : Function.Injective a) (n : Third Q) : Different a := by
  rintro i j (e|e)
  · exact m e
  by_contra d
  obtain ⟨k,p,u⟩ := n _ _ d
  obtain ⟨f,t⟩ := valid.mp (h i k)
  have q : f ⁻¹' a i = (f ⁻¹' a j)ᶜ := by rw [e]; rfl
  rw [t,t,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm d) u] at q
  exact p (m (e.trans q.symm))

theorem names (h : Symmetric a) :
    Set.range (fun i => cut (a i)) = questions (missing a) := by
  rw [questions,← from_one_bit h]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨a i,⟨i,.inl rfl⟩,rfl⟩
  rintro _ ⟨A,⟨i,rfl|rfl⟩,rfl⟩
  · exact ⟨i,rfl⟩
  exact ⟨i,(cut_compl _).symm⟩

def identify (h : Symmetric a) (m : Different a) : Q ≃ questions (missing a) :=
  Equiv.ofBijective (fun i => ⟨cut (a i),(names h).le (Set.mem_range_self i)⟩) (by
    constructor
    · intro i j e
      exact m i j (same_cut.mp (congrArg Subtype.val e))
    intro C
    obtain ⟨i,k⟩ := (names h).ge C.property
    exact ⟨i,Subtype.ext k⟩)

theorem identify_at (h : Symmetric a) (m : Different a) (i : Q) :
    (identify h m i).val = cut (a i) := rfl

theorem correspondence (h : Symmetric a) (k : Symmetric c) (m : Different a) (n : Different c)
    (w : missing a = missing c) :
    ∃! e : Q ≃ P, ∀ i, a i = c (e i) ∨ a i = (c (e i))ᶜ := by
  have p := (symmetric_unique h k).mp w
  have l (i : Q) : ∃ j, a i = c j ∨ a i = (c j)ᶜ :=
    p.le (show a i ∈ sides a from ⟨i,.inl rfl⟩)
  choose e t using l
  have z (i) := same_cut.mpr (t i)
  have u : Function.Bijective e := by
    refine ⟨fun i j b => m i j (same_cut.mp ((z i).trans ?_)),fun j => ?_⟩
    · rw [b,← z]
    obtain ⟨i,b⟩ := p.ge (show c j ∈ sides c from ⟨j,.inl rfl⟩)
    exact ⟨i,n _ _ (same_cut.mp ((z i).symm.trans (same_cut.mpr b).symm))⟩
  refine ⟨Equiv.ofBijective _ u,t,fun f b => Equiv.ext fun i => ?_⟩
  exact n _ _ (same_cut.mp ((same_cut.mpr (b i)).symm.trans (z i)))


#print axioms cut_compl
#print axioms same_cut
#print axioms Different.injective
#print axioms third
#print axioms names
#print axioms identify_at
#print axioms correspondence

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
