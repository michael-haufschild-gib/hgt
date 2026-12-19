import GaloisForLFunctions.HTGeometry.UniformObservations.SharedReplacement
import Mathlib.Data.Sym.Sym2

/-!
# The involution on unordered pairs

A region is a set closed under all replacements. A pair is itself a
region exactly when the involution fixes it. A compatible pair is sent
to its unique replacement. No enumeration or order of the two roles
affects the involution.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

variable {E : Type*} {N : Set (Set E)} {m : E → E → E} {S : Set E}

/-- Closure in the original language of the shared tests. -/
def Region (N : Set (Set E)) (S : Set E) : Prop :=
  ∀ ⦃x y T⦄, x ∈ S → y ∈ S → ¬ Touch N x y → Replacement N x y T → T ⊆ S

theorem region_iff (h : Binary.Responds N m) :
    Region N S ↔ ∀ ⦃x y⦄, x ∈ S → y ∈ S → m x y ∈ S := by
  constructor
  · intro r x y u v
    by_cases t : Touch N x y
    · rcases h.1 _ _ t with e|e
      · rwa [e]
      rwa [e]
    exact r u v t (supplies h t) (by simp)
  intro r x y T u v n t
  rw [(t.determined n).trans ((supplies h n).determined n).symm]
  exact Set.insert_subset (r u v) (Set.singleton_subset_iff.mpr (r v u))

theorem pair_region (h : Binary.Responds N m) (x y : E) :
    Region N {x,y} ↔ Touch N x y := by
  rw [region_iff h]
  constructor
  · intro t
    have e := t (x := x) (y := y) (by simp) (by simp)
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with a|a
    · exact a ▸ (h.reversed.reaches y x).flip
    exact a ▸ h.reaches _ _
  intro t a b u v
  have w : Touch N a b := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
      first | exact .inl rfl | exact t | exact t.flip
  rcases h.1 a b w with e|e
  · rwa [e]
  rwa [e]

namespace Replaces

variable (r : Replaces N)

/-- Exchange the two diagonals. Any order chosen in the construction
disappears on unordered pairs, including repeated sites. -/
def exchange : Sym2 E → Sym2 E :=
  let f := r.rectangle.choose
  Sym2.lift ⟨fun x y => s(f x y,f y x),fun _ _ => Sym2.eq_swap⟩

theorem on_pair (h : Binary.Responds N m) (x y : E) :
    r.exchange s(x,y) = s(m x y,m y x) := by
  change s(r.rectangle.choose x y,r.rectangle.choose y x) = _
  rcases h.classification r.rectangle.choose_spec with e|e
  · rw [e]
  rw [e]
  exact Sym2.eq_swap

theorem involutive : Function.Involutive r.exchange := by
  obtain ⟨_,h⟩ := r.rectangle
  intro p
  induction p using Sym2.ind with
  | _ x y => rw [r.on_pair h,r.on_pair h,h.exchange_back,h.exchange_back]

def symmetry : Equiv.Perm (Sym2 E) := r.involutive.toPerm _

theorem fixed (x y : E) : r.exchange s(x,y) = s(x,y) ↔ Touch N x y := by
  obtain ⟨m,h⟩ := r.rectangle
  rw [r.on_pair h,Sym2.eq_iff]
  constructor
  · rintro (⟨u,_⟩|⟨u,_⟩)
    · exact u ▸ (h.reversed.reaches y x).flip
    exact u ▸ h.reaches x y
  intro t
  rcases h.1 _ _ t with e|e
  · exact .inl ⟨e,h.reversed.symm e⟩
  exact .inr ⟨e,h.symm e⟩

theorem replaces_pair {x y : E} (n : ¬ Touch N x y) :
    Replacement N x y S ↔ S = {a | a ∈ r.exchange s(x,y)} := by
  obtain ⟨m,h⟩ := r.rectangle
  have e : {a | a ∈ r.exchange s(x,y)} = {m x y,m y x} := by
    ext a
    rw [Set.mem_setOf_eq,r.on_pair h,Sym2.mem_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [e]
  exact ⟨fun t => (t.determined n).trans ((supplies h n).determined n).symm,
    by rintro rfl; exact supplies h n⟩

theorem regions (S : Set E) : Region N S ↔
    ∀ ⦃x y⦄, x ∈ S → y ∈ S → ∀ a ∈ r.exchange s(x,y), a ∈ S := by
  obtain ⟨_,h⟩ := r.rectangle
  rw [region_iff h]
  constructor
  · intro t x y u v a p
    rw [r.on_pair h,Sym2.mem_iff] at p
    rcases p with rfl|rfl
    · exact t u v
    exact t v u
  intro t x y u v
  exact t u v _ (by rw [r.on_pair h,Sym2.mem_iff]; exact .inl rfl)

end Replaces

#print axioms region_iff
#print axioms pair_region
#print axioms Replaces.on_pair
#print axioms Replaces.involutive
#print axioms Replaces.fixed
#print axioms Replaces.replaces_pair
#print axioms Replaces.regions

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
