import GaloisForLFunctions.HTGeometry.Distinctions.SmallFibres

/-!
# Classification of the first ambiguities

There is no assumed replacement rule. Irredundant explanation
alone produces the two branches of a square or the three of a
triangle. A free reversal of all first ambiguities is possible
exactly for observations with at most two attained values.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y E : Type*} {f : X → Y} {s : Set X}

theorem Triangle.branches (h : Triangle f s) :
    ∃ a b c : Move f, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      explanations f s = {{a,b},{a,c},{b,c}} := by
  obtain ⟨x,y,z,i,j,k,rfl⟩ := h
  refine ⟨Move.make i,Move.make j,Move.make k,
    Move.fork i j (fun e => k (congrArg f e)),?_,?_,triangle_fibre i j k⟩
  · rw [← Move.rev i]
    exact Move.fork i.symm k (fun e => j (congrArg f e))
  rw [← Move.rev j,← Move.rev k]
  exact Move.fork j.symm k.symm (fun e => i (congrArg f e))

theorem Triangle.three (h : Triangle f s) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ explanations f s = {A,B,C} := by
  obtain ⟨a,b,c,i,j,k,t⟩ := h.branches
  refine ⟨_,_,_,?_,?_,?_,t⟩
  · rw [Ne,Set.pair_eq_pair_iff]
    exact fun e => e.elim (fun l => k l.2) (fun l => j l.1)
  · rw [Ne,Set.pair_eq_pair_iff]
    exact fun e => e.elim (fun l => i l.1) (fun l => j l.1)
  rw [Ne,Set.pair_eq_pair_iff]
  exact fun e => e.elim (fun l => i l.1) (fun l => j l.1)

theorem Square.two (h : Square f s) :
    ∃ A B, A ≠ B ∧ explanations f s = {A,B} := by
  obtain ⟨x,y,z,w,u,v,i,p,q,rfl⟩ := h
  have j : f x ≠ f w := fun e => i (e.trans v.symm)
  have k : f y ≠ f z := fun e => i (u.trans e)
  have l : f y ≠ f w := fun e => j (u.trans e)
  refine ⟨_,_,?_,square_fibre u v i j k l⟩
  rw [Ne,Set.pair_eq_pair_iff]
  rintro (r|r)
  · exact Move.fork i j q r.1
  exact Move.fork i.symm k.symm p ((Move.rev i).trans (r.1.trans (Move.rev k).symm))

theorem shape_ambiguous (h : Triangle f s ∨ Square f s) : Ambiguous f s := by
  rcases h with h|h
  · obtain ⟨A,B,C,n,_,_,e⟩ := h.three
    exact ⟨h.possible,A,by rw [e]; simp,B,by rw [e]; simp,n⟩
  obtain ⟨A,B,n,e⟩ := h.two
  exact ⟨h.possible,A,by rw [e]; simp,B,by rw [e]; simp,n⟩

theorem minimal_iff : MinimalAmbiguity f s ↔ Triangle f s ∨ Square f s := by
  constructor
  · rintro ⟨p,k⟩
    obtain ⟨t,u,r⟩ := p.1.contains_shape p.nonempty p.composite
    exact k _ u (shape_ambiguous r) ▸ r
  exact fun h => ⟨shape_ambiguous h,
    fun _ l p => shape_minimal h l p.1 p.nonempty p.composite⟩

/-- Exchanging every explanation with a different one twice returns it. -/
def Reversible (D : Set E) : Prop :=
  ∃ j : E → E, ∀ a ∈ D, j a ∈ D ∧ j a ≠ a ∧ j (j a) = a

theorem Square.reversible (h : Square f s) : Reversible (explanations f s) := by
  obtain ⟨A,B,n,e⟩ := h.two
  rw [e]
  refine ⟨Equiv.swap A B,?_⟩
  intro T p
  refine ⟨?_,?_,Equiv.swap_apply_self _ _ _⟩ <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p <;>
    rcases p with rfl|rfl <;> simp [n,n.symm]

theorem Triangle.no_reversal (h : Triangle f s) : ¬ Reversible (explanations f s) := by
  obtain ⟨a,b,c,i,j,k,e⟩ := h.three
  rw [e]
  rintro ⟨g,t⟩
  have alt (x) (hx : x ∈ ({a,b,c} : Set (Set (Move f)))) :
      g x = a ∨ g x = b ∨ g x = c := by
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using (t x hx).1
  have A := t a (by simp)
  have B := t b (by simp)
  have C := t c (by simp)
  have back {x y} (p : g x = y) (q : g (g x) = x) : g y = x := p ▸ q
  rcases (alt a (by simp)).resolve_left A.2.1 with u|u
  · have v := back u A.2.2
    rcases alt c (by simp) with r|r|r
    · exact k (u.symm.trans (back r C.2.2))
    · exact j (v.symm.trans (back r C.2.2))
    exact C.2.1 r
  have v := back u A.2.2
  rcases alt b (by simp) with r|r|r
  · exact k ((back r B.2.2).symm.trans u)
  · exact B.2.1 r
  exact i (v.symm.trans (back r B.2.2))

theorem First.only_squares (h : First f) : MinimalAmbiguity f s ↔ Square f s :=
  minimal_iff.trans (or_iff_right (fun r => r.not_first h))

theorem first_no_triangles :
    First f ↔ ¬ Silent f ∧ ∀ s, ¬ Triangle f s := by
  refine ⟨fun h => ⟨h.1,fun _ r => r.not_first h⟩,fun ⟨v,t⟩ => ?_⟩
  obtain ⟨x,y,n⟩ := detected.mp v
  refine first_iff.mpr ⟨x,y,n,fun z => ?_⟩
  by_contra p
  exact t {x,y,z} ⟨x,y,z,n,fun e => p (.inl e.symm),fun e => p (.inr e.symm),rfl⟩

/-- No connectivity or compatibility requirement occurs on the right. -/
theorem first_iff_reversible :
    First f ↔ ¬ Silent f ∧ ∀ s, MinimalAmbiguity f s → Reversible (explanations f s) := by
  refine ⟨fun h => ⟨h.1,fun _ p => (h.only_squares.mp p).reversible⟩,fun ⟨v,t⟩ => ?_⟩
  exact first_no_triangles.mpr ⟨v,fun _ k => k.no_reversal (t _ (minimal_iff.mpr (.inl k)))⟩

#print axioms Triangle.three
#print axioms Square.two
#print axioms minimal_iff
#print axioms Triangle.no_reversal
#print axioms First.only_squares
#print axioms first_iff_reversible

end GaloisForLFunctions.HTGeometry.Distinctions
