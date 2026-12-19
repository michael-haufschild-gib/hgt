import GaloisForLFunctions.HTGeometry.Distinctions.MapsOfOrbits

/-!
# Classification up to a change of state labels

Two systems of commuting involutions are equivalent precisely when
their orbits can be matched with the same stabilizers, including
multiplicities. Changes need not act independently or faithfully.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {Y : Type*} {G : I → Y → Y} {q : X → Y} {e : X ≃ Y}

theorem Respects.inverse (t : Respects F G A e) : Respects G F A e.symm := by
  intro i a y
  apply e.injective
  rw [e.apply_symm_apply,t i a,e.apply_symm_apply]

theorem Respects.region_of (t : Respects F G A q) (h : CommutingInvolutions F A)
    (g : CommutingInvolutions G A) (x : X) :
    region G A (q (origin (region F A x))) = region G A (q x) := by
  obtain ⟨D,d,p⟩ := (show x ∈ orbit F A (origin (region F A x)) from
    h.same_region.mpr (region_origin _).symm)
  have u := t.at_move g d (origin (region F A x))
  rw [p] at u
  exact (g.same_region.mp ⟨D,d,u.symm⟩).symm

def regionEquiv (h : CommutingInvolutions F A) (g : CommutingInvolutions G A)
    (t : Respects F G A e) : orbits F A ≃ orbits G A where
  toFun u := region G A (e (origin u))
  invFun v := region F A (e.symm (origin v))
  left_inv u := by
    simpa only [e.symm_apply_apply,region_origin] using t.inverse.region_of g h (e (origin u))
  right_inv v := by
    simpa only [e.apply_symm_apply,region_origin] using t.region_of h g (e.symm (origin v))

theorem Respects.exact_stabilizer (t : Respects F G A e) (h : CommutingInvolutions F A)
    (g : CommutingInvolutions G A) (x : X) : stabilizer F A x = stabilizer G A (e x) := by
  refine Set.Subset.antisymm (t.stable g x) ?_
  simpa only [e.symm_apply_apply] using t.inverse.stable h (e x)

theorem type_preserved (h : CommutingInvolutions F A) (g : CommutingInvolutions G A)
    (t : Respects F G A e) (u : orbits F A) :
    types F A u = types G A (regionEquiv h g t u) := by
  apply (t.exact_stabilizer h g (origin u)).trans
  exact stable_along g (g.same_region.mpr (region_origin (regionEquiv h g t u)))

theorem classification (h : CommutingInvolutions F A) (g : CommutingInvolutions G A) :
    (∃ e : X ≃ Y, Respects F G A e) ↔
      ∃ t : orbits F A ≃ orbits G A, ∀ u, types F A u = types G A (t u) := by
  refine ⟨fun ⟨_,p⟩ => ⟨_,type_preserved h g p⟩,?_⟩
  rintro ⟨t,m⟩
  let f := fun u => origin (t u)
  let b := fun v => origin (t.symm v)
  have a : Admissible F G A f := fun u => (m u).le
  have c : Admissible G F A b := fun v => by
    change types G A v ⊆ types F A (t.symm v)
    rw [m,t.apply_symm_apply]
  have p := on_origins h g a
  have q := on_origins g h c
  have l : extend F b ∘ extend G f = id := by
    refine respects_ext h (p.comp q) (fun _ _ _ => rfl) fun u => ?_
    rw [Function.comp_apply,extend_origin h g a]
    exact (extend_origin g h c (t u)).trans (congrArg origin (t.symm_apply_apply _))
  have r : extend G f ∘ extend F b = id := by
    refine respects_ext g (q.comp p) (fun _ _ _ => rfl) fun v => ?_
    rw [Function.comp_apply,extend_origin g h c]
    exact (extend_origin h g a (t.symm v)).trans (congrArg origin (t.apply_symm_apply _))
  exact ⟨⟨_,_,congrFun l,congrFun r⟩,p⟩

#print axioms Respects.inverse
#print axioms regionEquiv
#print axioms Respects.exact_stabilizer
#print axioms type_preserved
#print axioms classification

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
