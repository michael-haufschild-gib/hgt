import GaloisForLFunctions.HTGeometry.Distinctions.FrameTriangle

/-!
# The unique exception to point maps in higher rank

Every map preserving simultaneous experiments and the first level
is a threshold, a pullback, or the parity construction on all four
even subsets of a triple. In the third case opposite comparisons
agree identically. No such map is a pullback or surjective.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y : Type*} {F : Setoid Y → Setoid X} {v : X → Set Y}

def FromPoints (F : Setoid Y → Setoid X) := ∃ f : X → Y, F = Setoid.comap f

theorem high (h : Lawful F) (k : ¬Narrow (F ⊥)) :
    FromPoints F ∨ ∃ v, Exceptional v ∧ F = model v := by
  have m : F ⊥ ≠ ⊤ := fun e => k (top_or_coatom.mp (.inl e))
  obtain ⟨o,x,n⟩ := visible.mp m
  have t := h.frame k o
  have d : delta F o x ≠ ∅ := fun e =>
    n ((h.read k _ _ _).mpr (e.symm ▸ together_empty _))
  rcases t.dichotomy (delta_self _ _) ⟨_,d⟩ with ⟨a,i⟩|j
  · obtain ⟨f,e⟩ := t.points (delta_self _ _) i
    have b := h.reconstruct k o
    rw [e,model_points] at b
    exact .inl ⟨f,b⟩
  exact .inr ⟨_,j,h.reconstruct k o⟩

theorem hub_comap (f : X → Y) (o : X) : Hub (delta (Setoid.comap f) o) (f o) := by
  intro x n
  rw [delta_comap] at n ⊢
  by_cases e : f o = f x
  · rw [e,toggle_same] at n; exact (n rfl).elim
  rw [singleton_sum e]; exact .inl rfl

namespace Exceptional
variable (h : Exceptional v)
include h

theorem zero : ∃ o, v o = ∅ := by
  obtain ⟨a,b,c,_,_,_,w⟩ := h
  exact (show (∅ : Set Y) ∈ Set.range v from w.symm ▸ (.inl rfl : (∅ : Set Y) ∈ triangle a b c))

theorem not_points : ¬FromPoints (model v) := by
  rintro ⟨f,p⟩
  obtain ⟨o,e⟩ := h.zero
  have k : delta (Setoid.comap f) o = v := by
    funext x; rw [← p,h.frame.recover,e,zero_toggle]
  exact h.no_hub _ (k ▸ hub_comap f o)

theorem wide : ¬Narrow (model v ⊥) := by
  have m := h.frame
  obtain ⟨o,z⟩ := h.zero
  obtain ⟨a,b,c,p,q,r,w⟩ := h
  obtain ⟨x,i⟩ := (show ({a,b} : Set Y) ∈ Set.range v by rw [w,triangle_mem]; exact .inr (.inl rfl))
  obtain ⟨y,j⟩ := (show ({a,c} : Set Y) ∈ Set.range v by rw [w,triangle_mem]; exact .inr (.inr (.inl rfl)))
  intro k
  have l := k o x y
  rw [m.exact,m.exact,m.exact,z,i,j,Set.pair_eq_pair_iff] at l
  rcases l with g|(⟨_,g⟩|⟨g,_⟩)|g
  · exact Set.eq_empty_iff_forall_notMem.mp g.symm a (.inl rfl)
  · exact r g
  · exact q g
  exact Set.eq_empty_iff_forall_notMem.mp g.symm a (.inl rfl)

/-- One output comparison is repeated on two disjoint sets of places. -/
theorem opposite :
    ∃ o x y z, o ≠ x ∧ o ≠ y ∧ o ≠ z ∧ ∀ r, model v r o x ↔ model v r y z := by
  have m := h.frame
  obtain ⟨o,u⟩ := h.zero
  obtain ⟨a,b,c,p,q,r,w⟩ := h
  obtain ⟨x,i⟩ := (show ({a,b} : Set Y) ∈ Set.range v by rw [w,triangle_mem]; exact .inr (.inl rfl))
  obtain ⟨y,j⟩ := (show ({a,c} : Set Y) ∈ Set.range v by rw [w,triangle_mem]; exact .inr (.inr (.inl rfl)))
  obtain ⟨z,k⟩ := (show ({b,c} : Set Y) ∈ Set.range v by rw [w,triangle_mem]; exact .inr (.inr (.inr rfl)))
  have nz {d e : Y} {t : X} (l : v t = {d,e}) : o ≠ t := fun a' =>
    Set.eq_empty_iff_forall_notMem.mp (l.symm.trans (a' ▸ u)) d (.inl rfl)
  refine ⟨o,x,y,z,nz i,nz j,nz k,fun s => ?_⟩
  rw [m.formula,m.formula,u,i,j,k,zero_toggle,Set.pair_comm a c,Set.pair_comm b c,
    ← singleton_sum q.symm,← singleton_sum r.symm,two_copies,singleton_sum p]

theorem not_surjective : ¬Function.Surjective (model v) := by
  intro g
  obtain ⟨o,x,y,z,i,j,k,w⟩ := h.opposite
  obtain ⟨r,t⟩ := g (questionOf {o})
  have a := w r
  rw [t,asks,asks] at a
  exact i.symm ((a.mpr (iff_of_false j.symm k.symm)).mp rfl)

end Exceptional

theorem classify :
    Lawful F ↔ (∃ p q, Narrow q ∧ F = step p q) ∨ FromPoints F ∨
      ∃ v, Exceptional v ∧ F = model v := by
  constructor
  · intro h
    by_cases k : Narrow (F ⊥)
    · obtain ⟨p,e⟩ := low h.1 k
      exact .inl ⟨p,_,k,e⟩
    exact .inr (high h k)
  rintro (⟨p,q,k,rfl⟩|⟨f,rfl⟩|⟨v,k,rfl⟩)
  · exact lawful_step p k
  · exact pullback f
  exact k.frame.lawful

theorem exception_exists {a b c : Y} (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) :
    ∃ F : Setoid Y → Setoid (triangle a b c),
      Lawful F ∧ F ⊥ = ⊥ ∧ ¬Narrow (F ⊥) ∧ ¬FromPoints F ∧ ¬Function.Surjective F := by
  have h : Exceptional (Subtype.val : triangle a b c → Set Y) :=
    ⟨a,b,c,p,q,r,Set.ext fun A => ⟨by rintro ⟨t,rfl⟩; exact t.property,fun l => ⟨⟨A,l⟩,rfl⟩⟩⟩
  exact ⟨_,h.frame.lawful,exact_iff_bot.mpr fun _ _ k => Subtype.ext (h.frame.exact.mp k),
    h.wide,h.not_points,h.not_surjective⟩

#print axioms high
#print axioms Exceptional.not_points
#print axioms Exceptional.wide
#print axioms Exceptional.opposite
#print axioms Exceptional.not_surjective
#print axioms classify
#print axioms exception_exists

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
