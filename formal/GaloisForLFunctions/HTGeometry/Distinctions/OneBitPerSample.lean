import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeFromCounts
import GaloisForLFunctions.HTGeometry.Distinctions.OneClosure

/-!
# One bit for a sample

Mark each sample that still lacks an answer. For binary
questions this family is the downward closure of the
answer classes. Both extreme candidate systems of classes
are readable directly from the marks.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}


def below (H : Set (Set X)) := {A | ∃ B ∈ H, A ⊆ B}

def Paired (H : Set (Set X)) := ∀ ⦃A⦄, A ∈ H → Aᶜ ∈ H

def Explains (M H : Set (Set X)) := Paired H ∧ M = below H

def largest (M : Set (Set X)) := {A | A ∈ M ∧ Aᶜ ∈ M}

def frontier (M : Set (Set X)) := {A | A ∈ M ∧ ∀ B ∈ M, A ⊆ B → B = A}

def forced (M : Set (Set X)) := {A | A ∈ frontier M ∨ Aᶜ ∈ frontier M}

def Down (M : Set (Set X)) := ∀ ⦃A B⦄, A ∈ M → B ⊆ A → B ∈ M

theorem below_down (H : Set (Set X)) : Down (below H) := by
  rintro _ _ ⟨A,t,b⟩ c
  exact ⟨A,t,c.trans b⟩

theorem below_mono (h : H ⊆ N) : below H ⊆ below N := by
  rintro _ ⟨A,t,b⟩
  exact ⟨A,h t,b⟩

theorem Paired.both (t : Paired H) : Aᶜ ∈ H ↔ A ∈ H :=
  ⟨fun k => compl_compl A ▸ t k,fun k => t k⟩

theorem paired_largest (M : Set (Set X)) : Paired (largest M) :=
  fun _ p => ⟨p.2,by rw [compl_compl]; exact p.1⟩

theorem paired_forced (M : Set (Set X)) : Paired (forced M) := by
  rintro A (t|t)
  · exact .inr (by rw [compl_compl]; exact t)
  exact .inl t

theorem Explains.down (h : Explains M H) : Down M := h.2.symm ▸ below_down _

theorem Explains.sub (h : Explains M H) : H ⊆ M :=
  fun A t => h.2.ge (show A ∈ below H from ⟨A,t,Set.Subset.rfl⟩)

theorem Explains.upper (h : Explains M H) : H ⊆ largest M :=
  fun _ t => ⟨h.sub t,h.sub (h.1 t)⟩

theorem Explains.boundary (h : Explains M H) : frontier M ⊆ H := by
  intro A t
  obtain ⟨B,k,p⟩ := show A ∈ below H from h.2.le t.1
  exact t.2 _ (h.sub k) p ▸ k

theorem Explains.lower (h : Explains M H) : forced M ⊆ H := by
  rintro _ (t|t)
  · exact h.boundary t
  exact h.1.both.mp (h.boundary t)

theorem Explains.extend (h : Explains M H) (k : Paired N) (p : H ⊆ N) (q : N ⊆ largest M) :
    Explains M N := by
  refine ⟨k,Set.Subset.antisymm (h.2.le.trans (below_mono p)) ?_⟩
  rintro _ ⟨A,t,b⟩
  exact h.down (q t).1 b

theorem recognized :
    (∃ H, Explains M H) ↔ M = below (largest M) :=
  ⟨fun ⟨_,t⟩ => (t.extend (paired_largest _) t.upper Set.Subset.rfl).2,
    fun e => ⟨_,paired_largest _,e⟩⟩

theorem recognized_local :
    (∃ H, Explains M H) ↔ Down M ∧ ∀ A ∈ M, ∃ B ∈ M, Bᶜ ∈ M ∧ A ⊆ B := by
  constructor
  · rintro ⟨H,t⟩
    refine ⟨t.down,fun A k => ?_⟩
    obtain ⟨B,p,e⟩ := show A ∈ below H from t.2.le k
    exact ⟨B,t.sub p,t.sub (t.1 p),e⟩
  rintro ⟨d,l⟩
  apply recognized.mpr
  refine Set.Subset.antisymm (fun A k => ?_) ?_
  · obtain ⟨B,t,p,q⟩ := l A k
    exact ⟨B,⟨t,p⟩,q⟩
  rintro _ ⟨B,t,p⟩
  exact d t.1 p


#print axioms below_down
#print axioms below_mono
#print axioms Paired.both
#print axioms paired_largest
#print axioms paired_forced
#print axioms Explains.down
#print axioms Explains.sub
#print axioms Explains.upper
#print axioms Explains.boundary
#print axioms Explains.lower
#print axioms Explains.extend
#print axioms recognized
#print axioms recognized_local

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
