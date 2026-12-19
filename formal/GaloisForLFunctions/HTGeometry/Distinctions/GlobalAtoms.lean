import GaloisForLFunctions.HTGeometry.Distinctions.Unrestricted

/-!
# The elementary global changes

If there are two infinite answer classes, every point of every
infinite class can change alone. All remaining elementary global
changes are the usual crossings between points which cannot change
alone. The characterization includes the case of only one infinite
class.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open Cardinal
variable {X Y : Type*} {f : X → Y} {s t : Set X} {c : Y} {x : X}

/-- An answer with an infinite population and another such population. -/
def Mobile (f : X → Y) (c : Y) : Prop :=
  Infinite (Fibre f c) ∧ Nonempty (Receivers f c)

theorem mobile_iff :
    Mobile f c ↔ Infinite (Fibre f c) ∧ ∃ d, d ≠ c ∧ Infinite (Fibre f d) := by
  constructor
  · rintro ⟨k,⟨⟨x,p,q⟩⟩⟩
    exact ⟨k,_,p,q⟩
  rintro ⟨k,d,p,q⟩
  obtain ⟨x⟩ := Infinite.nonempty (Fibre f d)
  exact ⟨k,⟨x.val,fun h => p (x.property.symm.trans h),by rw [x.property]; exact q⟩⟩

theorem Mobile.finite (m : Mobile f c) (t : s.Finite) : Absorbs f s c := by
  haveI : Finite s := Set.finite_coe_iff.mpr t
  have e := Cardinal.infinite_iff.mp m.1
  have k := (Cardinal.mk_lt_aleph0 (α := s)).trans_le e
  let w := {z : Fibre f c | z.val ∈ s}
  have b : #w ≤ #s := Cardinal.mk_le_of_injective
    (f := fun z : w => (⟨z.val.val,z.property⟩ : s))
    (fun _ _ p => Subtype.ext (Subtype.ext (congrArg (fun x : s => x.val) p)))
  have l := Cardinal.infinite_iff.mp (receivers_infinite m.2)
  refine ⟨m.1,le_of_not_gt fun r => ?_,(Cardinal.mk_subtype_le _).trans
    (Cardinal.mk_lt_aleph0.le.trans l)⟩
  exact (Cardinal.add_lt_of_lt e (lt_of_le_of_lt b k) r).ne (Cardinal.mk_sum_compl w)

theorem Dominates.occupied (d : Dominates f s c) : Nonempty (Portion f s c) :=
  Cardinal.mk_ne_zero_iff.mp ((lt_of_le_of_lt zero_le d).ne')

theorem Global.mobile (v : Global f s) (d : Dominates f s c) : Mobile f c := by
  have a := v.absorbs d
  obtain ⟨x⟩ := d.occupied
  obtain ⟨k⟩ := (Cardinal.le_def _ _).mp a.2.2
  exact ⟨a.1,⟨k x⟩⟩

theorem mono_dominates (p : ∀ x ∈ s, f x = c) (t : s.Nonempty) : Dominates f s c := by
  obtain ⟨x,k⟩ := t
  have u : IsEmpty (Rest f s c) := ⟨fun a => a.property (p _ a.val.property)⟩
  have v : Nonempty (Portion f s c) := ⟨⟨x,k⟩,p _ k⟩
  unfold Dominates
  rw [Cardinal.mk_eq_zero_iff.mpr u]
  exact lt_of_le_of_ne zero_le (Cardinal.mk_ne_zero_iff.mpr v).symm

theorem global_singleton :
    Global f {x} ↔ Mobile f (f x) := by
  have t : ∀ z ∈ ({x} : Set X), f z = f x := fun _ h =>
    congrArg f (Set.mem_singleton_iff.mp h)
  exact ⟨fun v => v.mobile (mono_dominates t ⟨x,rfl⟩),
    fun m => (m.finite (Set.finite_singleton x)).mono_support t⟩

theorem Global.local_if_still (v : Global f s) (k : ∀ x ∈ s, ¬ Mobile f (f x)) :
    Possible f s := by
  apply local_balance.mpr
  intro c
  by_contra! d
  have t : Dominates f s c := d
  obtain ⟨x⟩ := t.occupied
  exact k _ x.val.property (by rw [show f x.val.val = c from x.property]; exact v.mobile d)

def GlobalAtom (f : X → Y) (s : Set X) : Prop :=
  s.Nonempty ∧ Global f s ∧ ∀ t ⊆ s, t.Nonempty → Global f t → t = s

theorem singleton_atom (m : Mobile f (f x)) : GlobalAtom f {x} := by
  refine ⟨⟨x,rfl⟩,global_singleton.mpr m,fun t l p _ => Set.Subset.antisymm l ?_⟩
  obtain ⟨z,k⟩ := p
  exact Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (l k)) ▸ k)

theorem global_atom_iff :
    GlobalAtom f s ↔ (∃ x, Mobile f (f x) ∧ s = {x}) ∨
      (Elementary f s ∧ ∀ x ∈ s, ¬ Mobile f (f x)) := by
  constructor
  · rintro ⟨p,v,t⟩
    by_cases h : ∃ x ∈ s, Mobile f (f x)
    · obtain ⟨x,k,m⟩ := h
      exact .inl ⟨x,m,(t _ (Set.singleton_subset_iff.mpr k)
        ⟨x,rfl⟩ (global_singleton.mpr m)).symm⟩
    have u : ∀ x ∈ s, ¬ Mobile f (f x) := fun x k m => h ⟨x,k,m⟩
    exact .inr ⟨⟨p,v.local_if_still u,fun _ l a g => t _ l a g.global⟩,u⟩
  rintro (⟨_,m,rfl⟩|⟨e,w⟩)
  · exact singleton_atom m
  exact ⟨e.1,e.2.1.global,fun _ l a g =>
    e.2.2 _ l a (g.local_if_still (fun _ p => w _ (l p)))⟩

/-- An irreducible support lies inside every nonempty global change. -/
theorem Global.has_atom (v : Global f s) (p : s.Nonempty) :
    ∃ t ⊆ s, GlobalAtom f t := by
  by_cases h : ∃ y ∈ s, Mobile f (f y)
  · obtain ⟨y,u,n⟩ := h
    exact ⟨{y},Set.singleton_subset_iff.mpr u,singleton_atom n⟩
  have w : ∀ y ∈ s, ¬ Mobile f (f y) := fun y u n => h ⟨y,u,n⟩
  obtain ⟨_,z⟩ := p
  obtain ⟨t,l,r,_⟩ := (v.local_if_still w).through z
  exact ⟨t,l,global_atom_iff.mpr (.inr ⟨r,fun _ a => w _ (l a)⟩)⟩

#print axioms mobile_iff
#print axioms Mobile.finite
#print axioms global_singleton
#print axioms Global.local_if_still
#print axioms global_atom_iff
#print axioms Global.has_atom

end GaloisForLFunctions.HTGeometry.Distinctions
