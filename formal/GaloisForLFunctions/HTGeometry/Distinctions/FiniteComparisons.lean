import GaloisForLFunctions.HTGeometry.Distinctions.OrdinaryPlaces

/-!
# A comparison can be read on a finite set of generalized places

Isolate one ultrafilter from any finite list by a single original
question. The triangle identity for the answers then determines
the symmetric differences of the finite comparison sets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

namespace Boundary

open Maps
variable {X Y : Type*} {T : Bit Y →+ Bit X} {p q : Ultrafilter Y}
  {U D : Set (Ultrafilter Y)}

theorem separate (n : p ≠ q) : ∃ S : Set Y, S ∈ p ∧ S ∉ q := by
  by_contra k
  have d (S : Set Y) (i : S ∈ p) : S ∈ q := by_contra fun j => k ⟨_,i,j⟩
  exact n (Ultrafilter.ext fun S => ⟨d S,fun j => by_contra fun l =>
    Ultrafilter.compl_mem_iff_notMem.mp (d _ (Ultrafilter.compl_mem_iff_notMem.mpr l)) j⟩)

theorem isolate (p : Ultrafilter Y) (f : U.Finite) :
    ∃ S : Set Y, ∀ q ∈ U, q ∈ cl S ↔ q = p := by
  suffices h : ∃ S : Set Y, S ∈ p ∧ ∀ q ∈ U, S ∈ q → q = p by
    obtain ⟨S,i,g⟩ := h
    exact ⟨S,fun q j => ⟨g q j,fun e => e.symm ▸ i⟩⟩
  induction U,f using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ, Filter.univ_mem (f := p.toFilter),fun _ k => k.elim⟩
  | @insert q U _ _ ih =>
    obtain ⟨S,i,g⟩ := ih
    by_cases n : p = q
    · exact ⟨S,i,by rintro r (rfl|j) l; exact n.symm; exact g r j l⟩
    obtain ⟨B,j,k⟩ := separate n
    refine ⟨S ∩ B,intersection_mem.mpr ⟨i,j⟩,?_⟩
    rintro r (rfl|u) v
    · exact (k (intersection_mem.mp v).2).elim
    exact g r u (intersection_mem.mp v).1

theorem read_isolated {S : Set Y} (s : Short D)
    (i : ∀ q ∈ D, q ∈ cl S ↔ q = p) :
    p ∈ D ↔ ¬Together (questionOf (cl S)) D := by
  rcases s with rfl|⟨a,b,n,rfl⟩
  · exact iff_of_false (fun w => w.elim) (not_not.mpr (together_empty _))
  rw [together_pair,asks,i a (.inl rfl),i b (.inr rfl),
    Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨by rintro (rfl|rfl) h; exact n.symm (h.mp rfl); exact n (h.mpr rfl),
    fun k => by_contra fun w =>
      k (iff_of_false (fun l => w (.inl l.symm)) (fun l => w (.inr l.symm)))⟩

/-- Each observable comparison has a support of zero or two generalized places. -/
def Reads (T : Bit Y →+ Bit X) (x y : X) (D : Set (Ultrafilter Y)) : Prop :=
  Short D ∧ ∀ S, (T (cut S)).obs x y ↔ Together (questionOf (cl S)) D

theorem read_exists (h : FiniteTest T) (x y : X) : ∃ D, Reads T x y D := by
  rcases (finite_iff (accepts_character T x y) (accepts_all T x y)).mp (h x y) with
    k|⟨a,b,n,k⟩
  · refine ⟨∅,.inl rfl,fun S => iff_of_true ?_ (together_empty _)⟩
    exact (show S ∈ accepts T x y by rw [k]; exact Set.mem_univ _)
  refine ⟨{a,b},.inr ⟨a,b,n,rfl⟩,fun S => ?_⟩
  rw [together_pair,asks]
  exact Set.ext_iff.mp k S

theorem Reads.unique {x y : X} (h : Reads T x y U) (g : Reads T x y D) : U = D := by
  ext p
  obtain ⟨S,i⟩ := isolate p (h.1.finite.union g.1.finite)
  rw [read_isolated h.1 (fun q j => i q (.inl j)),read_isolated g.1 (fun q j => i q (.inr j)),
    ← h.2,← g.2]

theorem cocycle {V : X → X → Set (Ultrafilter Y)} (h : ∀ x y, Reads T x y (V x y))
    (o x y : X) : toggle (V o x) (V o y) = V x y := by
  ext p
  obtain ⟨S,i⟩ := isolate p ((h o x).1.finite.union ((h o y).1.finite.union (h x y).1.finite))
  have aux {a b : X} (j : V a b ⊆ V o x ∪ (V o y ∪ V x y)) :
      p ∈ V a b ↔ ¬(T (cut S)).obs a b := by
    rw [read_isolated (h a b).1 (fun q k => i q (j k)),(h a b).2]
  rw [mem_toggle,aux (a := o) (b := x) (fun _ j => .inl j),
    aux (a := o) (b := y) (fun _ j => .inr (.inl j)),
    aux (a := x) (b := y) (fun _ j => .inr (.inr j)),
    narrow_triangle (T (cut S)).small o x y]
  tauto

#print axioms isolate
#print axioms read_isolated
#print axioms read_exists
#print axioms Reads.unique
#print axioms cocycle

end Boundary

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
