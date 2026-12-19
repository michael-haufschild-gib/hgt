import GaloisForLFunctions.HTGeometry.Distinctions.RenamingsOfAtoms

/-!
# Enlarging a family while preserving a given answer

Fix a statement. Add as many coherent movements preserving
that statement as possible. In any binary extension, whatever
remains beyond a proposed bound has no internal movement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions

open Loss Elementary

variable {B : Type*} [BooleanAlgebra B] {x y z r s : B} {u v w : Loss B}
  {S T : Set (Loss B)}

def Extendible (B : Type*) [BooleanAlgebra B] :=
  ∀ S : Set (Loss B), Coherent S → ∃ w : Loss B, w.Binary ∧ w ∈ upperBounds S

def Rigid (r : B) := ∀ u : Loss B, u.Binary → u ≤ forget r → u = ⊥

def Augments (S : Set (Loss B)) (x : B) (T : Set (Loss B)) :=
  Coherent T ∧ ∀ u ∈ T, u ∈ S ∨ u.Keeps x

theorem enlarge (k : Coherent S) (x : B) :
    ∃ T, S ⊆ T ∧ Maximal (Augments S x) T := by
  refine zorn_subset_nonempty {T | Augments S x T} ?_ S
    ⟨k,fun _ m => .inl m⟩
  intro c l h _
  refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ a => Set.subset_sUnion_of_mem a⟩
  · rintro u ⟨s,m,a⟩ v ⟨t,n,b⟩
    obtain ⟨r,p,q,d⟩ := h.directedOn _ m _ n
    exact (l p).1 u (q a) v (d b)
  rintro u ⟨t,m,a⟩
  exact (l m).2 u a

theorem insert_apart (k : Coherent T) (b : u.Binary) (h : ∀ v ∈ T, u.Apart v) :
    Coherent (insert u T) := by
  rintro _ (rfl|m) _ (rfl|n)
  · exact monotone_two.mp (Loss.binary.mpr b)
  · exact apart_cross (h _ n)
  · exact apart_cross (h _ m).symm
  exact k _ m _ n

theorem fixed_rigid (k : Maximal (Augments S x) T) (l : r ≤ xᶜ)
    (h : ∀ v ∈ T, v.ExactOn r) : Rigid r := by
  intro u a b
  have m (v) (t : v ∈ T) : u.Apart v := fun y z =>
    Disjoint.mono (under_forget.mp b y) le_rfl ((h _ t).disjoint z)
  have g : Augments S x (insert u T) := by
    refine ⟨insert_apart k.1.1 a m,?_⟩
    rintro v (rfl|p)
    · exact .inr (weaker.mp b _ (forget_keeps.mpr (.inr l)))
    exact k.1.2 _ p
  have n : u ∈ T := k.le_of_ge g (Set.subset_insert u T) (Set.mem_insert u T)
  apply exact_iff.mpr
  intro y
  have d := ((h _ n).disjoint y).symm.eq_bot_of_le (under_forget.mp b y)
  exact fixed.mpr (by rw [range,d,sup_bot_eq])

theorem rigid_excess (k : Maximal (Augments S x) T)
    (a : w.Binary) (b : w ∈ upperBounds T) (p : y ∈ upperBounds (reports S x)) :
    Rigid (w.may x ⊓ yᶜ) := by
  have d : x ≤ y := p (.inl rfl)
  apply fixed_rigid k (inf_le_right.trans (compl_le_compl d))
  intro u m
  apply excess a (b m)
  rcases k.1.2 u m with t|t
  · exact p (.inr ⟨_,t,rfl⟩)
  exact t.eq.le.trans d

#print axioms enlarge
#print axioms insert_apart
#print axioms fixed_rigid
#print axioms rigid_excess

end Statements.Readings.Incidence.Unions

end GaloisForLFunctions.HTGeometry.Distinctions
