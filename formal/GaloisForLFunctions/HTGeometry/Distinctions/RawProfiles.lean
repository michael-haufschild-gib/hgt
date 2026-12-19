import GaloisForLFunctions.HTGeometry.Distinctions.WhenCompositionIsForced

/-!
# Reading a function from its effect on questions

Each item has a profile of affirmative questions. If both
rows and columns are distinct, an admissible change is the
same thing as a substitution of questions whose inverse
image preserves the available profiles.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

def row (a : Q → Set X) (x : X) := {i | x ∈ a i}

def Reduced (a : Q → Set X) := Function.Injective a ∧ Function.Injective (row a)

def Code (a : Q → Set X) (f : X → X) (s : Q → Q) :=
  ∀ i, f ⁻¹' a i = a (s i)

def Pattern (a : Q → Set X) (U : Set Q) := ∃ x, row a x = U

def Valid (a : Q → Set X) (s : Q → Q) :=
  ∀ U, Pattern a U → Pattern a (s ⁻¹' U)

theorem Reduced.separates (h : Reduced a) : Separates (Set.range a) :=
  fun x y t => h.2 (Set.ext fun i => t _ (Set.mem_range_self i))

theorem code : Code a f s ↔ ∀ x, row a (f x) = s ⁻¹' row a x :=
  ⟨fun h x => Set.ext fun i => Set.ext_iff.mp (h i) x,
    fun h i => Set.ext fun x => Set.ext_iff.mp (h x) i⟩

theorem Code.rows (t : Code a f s) (x : X) (i : Q) :
    i ∈ row a (f x) ↔ s i ∈ row a x := Set.ext_iff.mp (t i) x

theorem admissible_iff : Admissible (Set.range a) f ↔ ∃ s, Code a f s := by
  constructor
  · intro h
    have e (i : Q) : ∃ j, a j = f ⁻¹' a i := h _ (Set.mem_range_self i)
    choose s l using e
    exact ⟨s,fun i => (l i).symm⟩
  rintro ⟨s,l⟩ _ ⟨i,rfl⟩
  exact ⟨s i,(l i).symm⟩

theorem valid : Valid a s ↔ ∃ f, Code a f s := by
  constructor
  · intro h
    have e (x : X) : ∃ y, row a y = s ⁻¹' row a x := h _ ⟨x,rfl⟩
    choose f t using e
    exact ⟨_,code.mpr t⟩
  rintro ⟨f,t⟩ _ ⟨x,rfl⟩
  exact ⟨_,code.mp t x⟩

theorem Code.admissible (b : Code a f s) : Admissible (Set.range a) f := admissible_iff.mpr ⟨_,b⟩

theorem Code.valid (b : Code a f s) : Valid a s := Rows.valid.mpr ⟨_,b⟩

theorem Code.unique (d : Reduced a) (b : Code a f s) (k : Code a g s) : f = g :=
  funext fun x => d.2 ((code.mp b x).trans (code.mp k x).symm)

theorem Code.faithful (d : Reduced a) (b : Code a f s) (k : Code a f t) : s = t :=
  funext fun i => d.1 ((b i).symm.trans (k i))

theorem Code.comp (b : Code a f s) (h : Code a g t) : Code a (f ∘ g) (t ∘ s) := by
  intro i
  rw [Set.preimage_comp,b i,h]
  rfl

theorem Valid.comp (b : Valid a s) (h : Valid a t) : Valid a (s ∘ t) :=
  fun U p => h _ (b _ p)

theorem unit (a : Q → Set X) : Code a id id := fun _ => rfl

theorem Code.trivial (d : Reduced a) (b : Code a f s) : f = id ↔ s = id := by
  constructor
  · rintro rfl
    exact b.faithful d (unit a)
  rintro rfl
  exact b.unique d (unit a)

def split (a : Q → Set X) (i j : Q) := {x | ¬ (i ∈ row a x ↔ j ∈ row a x)}

theorem Code.inside (b : Code a f s) (i : Q) : split a i (s i) ⊆ moved f := by
  intro x m h
  have k := b.rows x i
  rw [show f x = x from h] at k
  exact m k

#print axioms Reduced.separates
#print axioms code
#print axioms admissible_iff
#print axioms valid
#print axioms Code.unique
#print axioms Code.faithful
#print axioms Code.comp
#print axioms Code.trivial
#print axioms Code.inside

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
