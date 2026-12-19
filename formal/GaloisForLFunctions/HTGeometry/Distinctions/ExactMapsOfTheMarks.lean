import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicCompatibility

/-!
# Maps preserving a single bit of information

Any map retaining this bit on all samples must reproduce every
compulsory question by pullback. This already forces injectivity
on a separating symmetric table.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}

open Statements.Experiments Statements.Experiments.Rows

variable {p q : X → X} {s t : Q → Q} {D E J : Set Q}


open Records Laws Equiv

variable {R S T' : Set Q} {e f : Equiv.Perm Q}

open Statements.Readings.Incidence.Changes

variable {u v w : X → X}

/-- Exact preservation of the single bit, with arbitrary changes of items. -/
def Keeps (M : Set (Set X)) (p : X → X) :=
  ∀ S : Set X, p '' S ∈ M ↔ S ∈ M

/-- No nontrivial change can agree with the identity on more inputs. -/
def Least (M : Set (Set X)) (p : X → X) :=
  Keeps M p ∧ p ≠ id ∧ ∀ q, Keeps M q → q ≠ id → moved q ⊆ moved p → moved p ⊆ moved q

theorem Keeps.comp (g : Keeps M p) (h : Keeps M q) : Keeps M (p ∘ q) := by
  intro S
  change (fun x => p (q x)) '' S ∈ M ↔ S ∈ M
  rw [← Set.image_image p q,g,h]

theorem Keeps.inverse (h : Keeps M p) (k : Function.Bijective p) :
    ∃ q, Keeps M q ∧ q ∘ p = id ∧ p ∘ q = id := by
  let b := Equiv.ofBijective p k
  have e : p ∘ b.symm = id := funext fun x => b.apply_symm_apply x
  refine ⟨b.symm,?_,funext (fun x => b.symm_apply_apply x),e⟩
  intro S
  rw [← h (b.symm '' S),Set.image_image]
  change (p ∘ b.symm) '' S ∈ M ↔ S ∈ M
  rw [e,Set.image_id]

def pulled (p : X → X) (a : Q → Set X) := fun i => p ⁻¹' a i

theorem pulled_marks : Keeps (missing a) p ↔ missing a = missing (pulled p a) := by
  have e (S : Set X) : p '' S ∈ missing a ↔ S ∈ missing (pulled p a) := by
    constructor
    · rintro ⟨i,t⟩
      exact ⟨i,fun x b y c => t _ ⟨x,b,rfl⟩ _ ⟨y,c,rfl⟩⟩
    rintro ⟨i,t⟩
    refine ⟨i,?_⟩
    rintro _ ⟨x,b,rfl⟩ _ ⟨y,c,rfl⟩
    exact t x b y c
  exact ⟨fun k => Set.ext fun S => ((k S).symm.trans (e S)),
    fun k S => (e S).trans (Set.ext_iff.mp k S).symm⟩

/-- The interval of explanations controls even non-surjective changes. -/
theorem preservation (h : Symmetric a) :
    Keeps (missing a) p ↔
      sides a ⊆ sides (pulled p a) ∧ sides (pulled p a) ⊆ largest (missing a) := by
  rw [pulled_marks]
  constructor
  · intro k
    have b : Explains (missing a) (sides (pulled p a)) := k.symm ▸ by_sides _
    exact ⟨(from_one_bit h).le.trans b.lower,b.upper⟩
  rintro ⟨g,u⟩
  exact ((by_sides a).extend (sides_closed _) g u).2.trans (by_sides _).2.symm

theorem recovers (h : Symmetric a) (g : Keeps (missing a) p) (i : Q) :
    ∃ j, cut (a i) = cut (p ⁻¹' a j) := by
  obtain ⟨j,e⟩ := ((preservation h).mp g).1 (show a i ∈ sides a from ⟨i,.inl rfl⟩)
  exact ⟨j,same_cut.mpr e⟩

theorem injects (d : Reduced a) (h : Symmetric a) (g : Keeps (missing a) p) :
    Function.Injective p := by
  intro x y b
  apply d.2
  apply Set.ext
  intro i
  obtain ⟨j,e⟩ := recovers h g i
  change x ∈ a i ↔ y ∈ a i
  rcases same_cut.mp e with t|t <;> simp only [t,Set.mem_compl_iff,Set.mem_preimage,b]

theorem reversible [Finite Q] (d : Reduced a) (h : Symmetric a) (g : Keeps (missing a) p) :
    ∃ q, Keeps (missing a) q ∧ q ∘ p = id ∧ p ∘ q = id := by
  letI := Finite.of_injective _ d.2
  exact g.inverse (injects d h g).bijective_of_finite

#print axioms Keeps.comp
#print axioms Keeps.inverse
#print axioms pulled_marks
#print axioms preservation
#print axioms recovers
#print axioms injects
#print axioms reversible

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
