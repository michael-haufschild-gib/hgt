import GaloisForLFunctions.HTGeometry.UniformObservations.ExchangeGeometry

/-!
# All maps preserving the exchange geometry

The inverse image test makes every target coordinate depend on one
source coordinate. The two choices can agree in a collapse. Direct
images of two-point regions exclude such collapses unless one target
coordinate is constant. Thus one order works globally for every map.
No injectivity, surjectivity or size assumptions are needed.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

variable {E F G : Type*} {N : Set (Set E)} {M : Set (Set F)} {P : Set (Set G)}
    {m : E → E → E} {n : F → F → F} {f : E → F}

def Preserves (N : Set (Set E)) (M : Set (Set F)) (f : E → F) : Prop :=
  (∀ S, Region N S → Region M (f '' S)) ∧ ∀ T, Region M T → Region N (f ⁻¹' T)

def Respects (m : E → E → E) (n : F → F → F) (f : E → F) : Prop :=
  ∀ x y, f (m x y) = n (f x) (f y)

def First (m : E → E → E) (g : E → G) : Prop := ∀ x y, g (m x y) = g x
def Second (m : E → E → E) (g : E → G) : Prop := ∀ x y, g (m x y) = g y

/-- One failure to follow the first input forces the second globally. -/
theorem projection (h : Binary.Responds N m) (g : E → G)
    (a : ∀ x y, g (m x y) = g x ∨ g (m x y) = g y) :
    First m g ∨ Second m g := by
  by_cases t : ∀ x y, g (m x y) = g x
  · exact .inl t
  push Not at t
  obtain ⟨u,v,p⟩ := t
  have b (z) : g (m u z) = g z := by
    rcases a u z with q|q
    · have c := a (m u v) z
      rw [(h.collapse _ _ _).1] at c
      exact c.resolve_left (fun e => p (e.symm.trans q))
    exact q
  right
  intro x y
  have c := b (m x y)
  rw [(h.collapse _ _ _).2,b] at c
  exact c.symm

theorem along (h : Binary.Responds N m) (k : Binary.Responds M n)
    (p : ∀ T, Region M T → Region N (f ⁻¹' T)) (g : F → G)
    (u : ∀ a b, g (n a b) = g a ∨ g (n a b) = g b) :
    First m (g ∘ f) ∨ Second m (g ∘ f) := by
  apply projection h
  intro x y
  let T := {a | g a = g (f x) ∨ g a = g (f y)}
  have t : Region M T := by
    apply (region_iff k).mpr
    intro a b ha hb
    change g (n a b) = g (f x) ∨ g (n a b) = g (f y)
    rcases u a b with e|e
    · rw [e]
      exact ha
    rw [e]
    exact hb
  exact (region_iff h).mp (p T t) (x := x) (y := y) (.inl rfl) (.inr rfl)

theorem adjacent (h : Binary.Responds N m) (k : Binary.Responds M n)
    (p : Preserves N M f) ⦃x y⦄ (t : Touch N x y) : Touch M (f x) (f y) := by
  have u := p.1 _ ((pair_region h x y).mpr t)
  rw [Set.image_insert_eq,Set.image_singleton] at u
  exact (pair_region k _ _).mp u

private theorem constant_side (k : Binary.Responds M n)
    (a : ∀ x y, Touch M (f x) (f y)) :
    (∀ x y, k.roles.left (f x) (f y)) ∨ (∀ x y, k.roles.right (f x) (f y)) := by
  by_cases l : ∀ x y, k.roles.left (f x) (f y)
  · exact .inl l
  push Not at l
  obtain ⟨x,y,u⟩ := l
  have b (z w : E) := (k.roles.cover _ _).mp (a z w)
  have v := (b x y).resolve_left u
  have all (z) : k.roles.right (f x) (f z) := by
    rcases b x z with q|q
    · exact k.roles.right.iseqv.trans v ((b y z).resolve_left fun g =>
        u (k.roles.left.iseqv.trans q (k.roles.left.iseqv.symm g)))
    exact q
  exact .inr fun i j => k.roles.right.iseqv.trans (k.roles.right.iseqv.symm (all i)) (all j)

private theorem uniform (h : Binary.Responds N m) (k : Binary.Responds M n)
    (p : ∀ ⦃x y⦄, Touch N x y → Touch M (f x) (f y))
    (t : First m f ∨ Second m f) :
    Respects m n f ∨ Respects m (Binary.reverse n) f := by
  have all (x y) : Touch M (f x) (f y) := by
    rcases t with e|e
    · rw [← e x y]
      exact p (h.reversed.reaches y x).flip
    rw [← e x y]
    exact p (h.reaches x y)
  rcases constant_side k all with l|r <;> rcases t with u|u
  · exact .inr fun x y => (u x y).trans (k.output_iff.mpr ⟨l y x,k.roles.right.iseqv.refl _⟩).symm
  · exact .inl fun x y => (u x y).trans (k.output_iff.mpr ⟨l x y,k.roles.right.iseqv.refl _⟩).symm
  · exact .inl fun x y => (u x y).trans (k.output_iff.mpr ⟨k.roles.left.iseqv.refl _,r y x⟩).symm
  exact .inr fun x y => (u x y).trans (k.output_iff.mpr ⟨k.roles.left.iseqv.refl _,r x y⟩).symm

theorem classification (h : Binary.Responds N m) (k : Binary.Responds M n)
    (p : Preserves N M f) : Respects m n f ∨ Respects m (Binary.reverse n) f := by
  have l := along h k p.2 k.roles.row (fun x y => .inl (Quotient.sound (k.incident x y).1).symm)
  have r := along h k p.2 k.roles.col (fun x y => .inr (Quotient.sound (k.incident x y).2).symm)
  rcases l with u|u <;> rcases r with v|v
  · exact uniform h k (adjacent h k p) (.inl (fun x y =>
      k.roles.separates (Prod.ext (u x y) (v x y))))
  · exact .inl fun x y => (k.output_iff.mpr
      ⟨Quotient.exact (u x y).symm,Quotient.exact (v x y).symm⟩).symm
  · exact .inr fun x y => (k.output_iff.mpr
      ⟨Quotient.exact (u x y).symm,Quotient.exact (v x y).symm⟩).symm
  exact uniform h k (adjacent h k p) (.inr (fun x y =>
    k.roles.separates (Prod.ext (u x y) (v x y))))

theorem respects_preserves (h : Binary.Responds N m) (k : Binary.Responds M n)
    (p : Respects m n f) : Preserves N M f := by
  constructor
  · intro S a
    apply (region_iff k).mpr
    rintro _ _ ⟨x,u,rfl⟩ ⟨y,v,rfl⟩
    exact ⟨m x y,(region_iff h).mp a u v,p x y⟩
  intro T b
  apply (region_iff h).mpr
  intro x y u v
  rw [Set.mem_preimage,p]
  exact (region_iff k).mp b u v

theorem maps_iff (h : Binary.Responds N m) (k : Binary.Responds M n) :
    Preserves N M f ↔ Respects m n f ∨ Respects m (Binary.reverse n) f :=
  ⟨classification h k,fun t => t.elim (respects_preserves h k) (respects_preserves h k.reversed)⟩

theorem Preserves.comp {g : F → G} (a : Preserves N M f) (b : Preserves M P g) :
    Preserves N P (g ∘ f) := by
  refine ⟨fun S h => ?_,fun T h => a.2 _ (b.2 T h)⟩
  rw [Set.image_comp]
  exact b.1 _ (a.1 S h)

#print axioms projection
#print axioms along
#print axioms adjacent
#print axioms classification
#print axioms maps_iff
#print axioms Preserves.comp

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
