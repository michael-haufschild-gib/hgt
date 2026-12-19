import GaloisForLFunctions.HTGeometry.Distinctions.FiniteComparisons

/-!
# The universal extension from finite to arbitrary union tests

An additive map passing the finite tests is the restriction of a
unique geometric map on all questions about generalized places.
Its extension to the full order of those observations is unique too.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

namespace Boundary

open Maps
variable {X Y : Type*} {T : Bit Y →+ Bit X}
  {G H : Bit (Ultrafilter Y) →+ Bit X}

def Completes (T : Bit Y →+ Bit X) (G : Bit (Ultrafilter Y) →+ Bit X) :=
  Geometric G ∧ G.comp lift = T

theorem Completes.read (k : Completes T G) (x y : X) :
    ∃ D, Reads T x y D ∧ ∀ b, (G b).obs x y ↔ Together b.obs D := by
  suffices h : ∃ D, Short D ∧ ∀ b, (G b).obs x y ↔ Together b.obs D by
    obtain ⟨D,s,r⟩ := h
    refine ⟨D,⟨s,fun S => ?_⟩,r⟩
    rw [← k.2,AddMonoidHom.comp_apply,lift_cut,r]; exact Iff.rfl
  rcases k.1 x y with i|⟨p,q,i⟩
  · exact ⟨∅,.inl rfl,fun b => iff_of_true (i b) (together_empty _)⟩
  by_cases n : p = q
  · exact ⟨∅,.inl rfl,fun b => iff_of_true ((i b).mpr (n ▸ b.obs.refl _)) (together_empty _)⟩
  exact ⟨{p,q},.inr ⟨_,_,n,rfl⟩,fun b => (i b).trans (together_pair _ _ _).symm⟩

theorem Completes.unique (k : Completes T G) (l : Completes T H) : G = H := by
  apply AddMonoidHom.ext
  intro b
  apply Bit.ext
  intro x y
  obtain ⟨D,r,i⟩ := k.read x y
  obtain ⟨E,s,j⟩ := l.read x y
  rw [i,j,r.unique s]

theorem Completes.finite (k : Completes T G) : FiniteTest T := by
  intro x y
  obtain ⟨D,⟨s,r⟩,_⟩ := k.read x y
  rcases s with rfl|⟨a,b,_,rfl⟩
  · exact fun _ _ _ _ => (r _).mpr (together_empty _)
  have e : accepts T x y = agreement a b := by
    ext S
    change (T (cut S)).obs x y ↔ _
    rw [r,together_pair,asks]
    exact Iff.rfl
  rw [e]
  exact agreement_finite _ _

theorem frame_additive {Z : Type*} {v : X → Set Z} (f : Frame v) : Additive (model v) := by
  intro p q x y
  rw [f.formula,f.formula,f.formula]
  rcases f.2 x y with e|⟨a,b,_,e⟩
  · rw [e]
    exact iff_of_true (together_empty _) (iff_of_true (together_empty _) (together_empty _))
  rw [e,together_pair,together_pair,together_pair,add_at]

theorem completion (h : FiniteTest T) : ∃ G, Completes T G := by
  by_cases m : Nonempty X
  · obtain ⟨o⟩ := m
    choose V k using read_exists h
    have f : Frame (V o) := by
      refine ⟨fun x => (k o x).1.finite,fun x y => ?_⟩
      rw [cocycle k]
      exact (k x y).1
    let G := (frame_additive f).linear f.lawful
    have l : Extends G (model (V o)) := ⟨f.lawful,fun _ => rfl⟩
    refine ⟨G,l.geometric,AddMonoidHom.ext fun b => ?_⟩
    obtain ⟨S,rfl⟩ := b.covers
    rw [AddMonoidHom.comp_apply,lift_cut]
    apply Bit.ext
    intro x y
    rw [← l.2,f.formula,cocycle k,(k x y).2]
    exact Iff.rfl
  exact ⟨0,fun x => (m ⟨x⟩).elim,AddMonoidHom.ext fun _ => Bit.ext fun x => (m ⟨x⟩).elim⟩

theorem completion_iff : FiniteTest T ↔ ∃! G, Completes T G := by
  refine ⟨fun h => ?_,fun ⟨_,k,_⟩ => k.finite⟩
  obtain ⟨G,k⟩ := completion h
  exact ⟨G,k,fun _ l => l.unique k⟩

def orderCompletion (T : Bit Y →+ Bit X) (F : Setoid (Ultrafilter Y) → Setoid X) :=
  Lawful F ∧ Additive F ∧ ∀ b, F (lift b).obs = (T b).obs

theorem order_iff : FiniteTest T ↔ ∃! F, orderCompletion T F := by
  have aux {F} (u : orderCompletion T F) :
      ∃ G, Completes T G ∧ Extends G F := by
    let G := u.2.1.linear u.1
    have k : Extends G F := ⟨u.1,fun _ => rfl⟩
    exact ⟨G,⟨k.geometric,AddMonoidHom.ext fun b => Bit.ext fun x y => by
      rw [AddMonoidHom.comp_apply,← k.2,u.2.2]⟩,k⟩
  constructor
  · intro h
    obtain ⟨G,d⟩ := completion h
    have k := d.1.extends
    refine ⟨_,⟨k.1,k.additive,fun b => by rw [k.2,← d.2]; rfl⟩,?_⟩
    intro F u
    obtain ⟨H,l,r⟩ := aux u
    rw [l.unique d] at r
    exact r.unique k
  rintro ⟨_,u,_⟩
  obtain ⟨_,d,_⟩ := aux u
  exact d.finite

#print axioms Completes.unique
#print axioms Completes.finite
#print axioms frame_additive
#print axioms completion_iff
#print axioms order_iff

end Boundary

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
