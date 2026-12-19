import GaloisForLFunctions.HTGeometry.Distinctions.AdditiveMaps

/-!
# Recovering the observation order from the algebra of questions

An additive map extends to all observations exactly when each output
comparison tests one source comparison or is constantly true. Such
an extension is unique. This identifies the extra geometric structure
on the abelian group of questions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

open Maps
variable {X Y : Type*} {T : Bit Y →+ Bit X} {F : Setoid Y → Setoid X}

def Extends (T : Bit Y →+ Bit X) (F : Setoid Y → Setoid X) :=
  Lawful F ∧ ∀ p, F p.obs = (T p).obs

def Geometric (T : Bit Y →+ Bit X) : Prop :=
  ∀ x y, (∀ p, (T p).obs x y) ∨ ∃ a b, ∀ p, (T p).obs x y ↔ p.obs a b

theorem Extends.additive (k : Extends T F) : Additive F := by
  intro p q x y
  rw [k.2,k.2,k.2,map_add,add_at]

theorem Extends.geometric (k : Extends T F) : Geometric T := by
  intro x y
  rcases (additive_iff k.1).mp k.additive x y with e|i
  · exact .inl fun p => by rw [← k.2,k.1.1.comparison,e]; exact bot_le
  obtain ⟨d,h⟩ := atom_iff.mp i
  obtain ⟨a,b,n,l⟩ := Set.ncard_eq_two.mp d.property
  rw [show d = duo n from Subtype.ext l] at h
  exact .inr ⟨a,b,fun p => by rw [← k.2,k.1.1.comparison,← h,collapse_le]⟩

theorem Extends.unique {G : Setoid Y → Setoid X} (k : Extends T F) (h : Extends T G) :
    F = G := k.1.1.ext h.1.1 fun S => (k.2 (cut S)).trans (h.2 (cut S)).symm

abbrev extend (T : Bit Y →+ Bit X) (s : Setoid Y) : Setoid X :=
  sInf ((fun p => (T p).obs) '' {p | s ≤ p.obs})

theorem extend_test (T : Bit Y →+ Bit X) (s : Setoid Y) (x y : X) :
    extend T s x y ↔ ∀ p, s ≤ p.obs → (T p).obs x y := by
  rw [extend,Setoid.sInf_iff]
  exact ⟨fun u p l => u _ ⟨_,l,rfl⟩,by rintro w _ ⟨p,l,rfl⟩; exact w _ l⟩

theorem extend_comparison {x y : X} {a b : Y} (k : ∀ p, (T p).obs x y ↔ p.obs a b)
    (s : Setoid Y) : extend T s x y ↔ s a b := by
  rw [extend_test]
  refine ⟨fun t => ?_,fun v p l => (k p).mpr (l v)⟩
  exact by_contra fun n => separates n ((k (cut {z | s a z})).mp (t _ (recognizes s a)))

theorem Geometric.questions (g : Geometric T) (p : Bit Y) :
    extend T p.obs = (T p).obs := by
  apply Setoid.ext
  intro x y
  rcases g x y with h|⟨a,b,k⟩
  · exact iff_of_true ((extend_test _ _ _ _).mpr fun q _ => h q) (h p)
  exact (extend_comparison k _).trans (k p).symm

theorem Geometric.extends (g : Geometric T) : Extends T (extend T) := by
  refine ⟨⟨?_,?_⟩,g.questions⟩
  · intro A x y
    rcases g x y with h|⟨a,b,k⟩
    · have w (s) := (extend_test T s x y).mpr fun p _ => h p
      exact iff_of_true (w _) (fun r _ => w r)
    simp only [extend_comparison k,Setoid.sInf_iff]
  intro r n
  rw [g.questions ⟨r,n⟩]
  exact (T _).small

theorem extension_iff : (∃! F, Extends T F) ↔ Geometric T :=
  ⟨fun ⟨_,k,_⟩ => k.geometric,fun g => ⟨_,g.extends,fun _ i => i.unique g.extends⟩⟩

def extensions (Y X : Type*) :
    {T : Bit Y →+ Bit X // Geometric T} ≃
      {F : Setoid Y → Setoid X // Lawful F ∧ Additive F} where
  toFun t := ⟨_,t.property.extends.1,t.property.extends.additive⟩
  invFun f := ⟨f.property.2.linear f.property.1,
    Extends.geometric (F := f.val) ⟨f.property.1,fun _ => rfl⟩⟩
  left_inv t := Subtype.ext (AddMonoidHom.ext fun p =>
    Bit.ext fun x y => by
      change extend t.val p.obs x y ↔ (t.val p).obs x y
      rw [t.property.questions])
  right_inv f := by
    have h : Extends (f.property.2.linear f.property.1) f.val := ⟨f.property.1,fun _ => rfl⟩
    exact Subtype.ext (h.geometric.extends.unique h)

#print axioms Extends.geometric
#print axioms Extends.unique
#print axioms Geometric.questions
#print axioms Geometric.extends
#print axioms extension_iff
#print axioms extensions

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
