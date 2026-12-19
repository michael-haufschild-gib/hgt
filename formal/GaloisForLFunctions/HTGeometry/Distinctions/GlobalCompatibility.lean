import GaloisForLFunctions.HTGeometry.Distinctions.GlobalAtoms

/-!
# The full compatibility test for unrestricted changes

The elementary supports split into ordinary crossings and singletons.
The crossings obey their original matching test. All further conditions
are cardinal conditions on the singletons, one class at a time.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open Cardinal
variable {X Y : Type*} {f : X → Y} {s t : Set X} {c : Y} {A B : Set (Set X)}

/-- Every subfamily has a globally realizable union. -/
def GlobalJoint (f : X → Y) (A : Set (Set X)) : Prop :=
  ∀ B ⊆ A, Global f (⋃₀ B)

def AtomsOf (f : X → Y) (A : Set (Set X)) : Prop := ∀ s ∈ A, GlobalAtom f s

def doubles (f : X → Y) (A : Set (Set X)) := {a : Move f | a.val ∈ A}

def singles (A : Set (Set X)) := {x | {x} ∈ A}

def inClass (f : X → Y) (A : Set (Set X)) (c : Y) := {x | x ∈ singles A ∧ f x = c}

theorem GlobalAtom.still (p : GlobalAtom f s) (a : Elementary f s) :
    ∀ x ∈ s, ¬ Mobile f (f x) := by
  rcases global_atom_iff.mp p with ⟨x,_,rfl⟩|k
  · obtain ⟨y,q,n⟩ := a.2.1.crossing (x := x) rfl
    exact (n (congrArg f (Set.mem_singleton_iff.mp q).symm)).elim
  exact k.2

theorem AtomsOf.split (h : AtomsOf f A) :
    ⋃₀ A = singles A ∪ extent (doubles f A) := by
  ext x
  constructor
  · rintro ⟨s,p,q⟩
    rcases global_atom_iff.mp (h _ p) with ⟨y,_,rfl⟩|⟨e,_⟩
    · rw [Set.mem_singleton_iff] at q
      subst x
      exact .inl p
    exact .inr ⟨⟨s,e⟩,p,q⟩
  rintro (p|⟨a,p,q⟩)
  · exact Set.mem_sUnion_of_mem (Set.mem_singleton _) p
  exact Set.mem_sUnion_of_mem q p

theorem AtomsOf.disjoint (h : AtomsOf f A) :
    Disjoint (singles A) (extent (doubles f A)) := by
  apply Set.disjoint_left.mpr
  rintro x p ⟨a,k,r⟩
  exact (h _ k).still a.property _ r (global_singleton.mp (h _ p).2.1)

theorem GlobalJoint.double_part (u : GlobalJoint f A) (h : AtomsOf f A) :
    doubles f A ∈ joint f := by
  intro C sub
  have e : ⋃₀ (Subtype.val '' C) = extent C := by
    ext x
    constructor
    · rintro ⟨_,⟨a,p,rfl⟩,q⟩
      exact ⟨a,p,q⟩
    rintro ⟨a,p,q⟩
    exact ⟨a.val,⟨a,p,rfl⟩,q⟩
  have t := u (Subtype.val '' C) (by rintro _ ⟨a,p,rfl⟩; exact sub p)
  rw [e] at t
  apply t.local_if_still
  rintro x ⟨a,p,q⟩
  exact (h _ (sub p)).still a.property _ q

theorem GlobalJoint.single_part (u : GlobalJoint f A) (l : t ⊆ singles A) :
    Global f t := by
  let C := (fun x : X => ({x} : Set X)) '' t
  have e : ⋃₀ C = t := by
    ext x
    constructor
    · rintro ⟨_,⟨z,p,rfl⟩,q⟩
      exact (Set.mem_singleton_iff.mp q).symm ▸ p
    intro p
    exact ⟨{x},⟨x,p,rfl⟩,rfl⟩
  rw [← e]
  exact u C (by rintro _ ⟨_,p,rfl⟩; exact l p)

theorem GlobalJoint.absorb (u : GlobalJoint f A) (c : Y)
    (p : (inClass f A c).Nonempty) : Absorbs f (inClass f A c) c :=
  (u.single_part (show inClass f A c ⊆ singles A from fun _ q => q.1)).absorbs
    (mono_dominates (fun _ q => q.2) p)

/-- Conditions on just the selected elements of the dominant class
suffice on the whole region. -/
theorem absorb_from (h : Absorbs f t c) (k : ∀ x ∈ s, f x = c → x ∈ t) :
    Absorbs f s c := by
  refine ⟨h.1,h.2.1.trans (Cardinal.mk_subtype_le_of_subset
    (fun a q p => q (k _ p a.property))),?_⟩
  let j : Portion f s c → Portion f t c := fun a =>
    ⟨⟨a.val.val,k _ a.val.property a.property⟩,a.property⟩
  exact (Cardinal.mk_le_of_injective (f := j) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun a : Portion f t c => a.val.val) e))).trans h.2.2

theorem global_singles (v : ∀ c, (inClass f A c).Nonempty → Absorbs f (inClass f A c) c)
    (k : t ⊆ singles A) : Global f t := by
  apply global_iff.mpr
  intro c d
  obtain ⟨x⟩ := d.occupied
  exact absorb_from (v c ⟨x.val.val,k x.val.property,x.property⟩)
    (fun _ p e => ⟨k p,e⟩)

/-- The only tests of unrestricted coexistence beyond the local pair
conditions are one cardinal comparison per occupied singleton class. -/
theorem global_joint_iff (h : AtomsOf f A) :
    GlobalJoint f A ↔ doubles f A ∈ joint f ∧
      ∀ c, (inClass f A c).Nonempty → Absorbs f (inClass f A c) c := by
  refine ⟨fun u => ⟨u.double_part h,u.absorb⟩,fun ⟨u,v⟩ B sub => ?_⟩
  have w : AtomsOf f B := fun _ p => h _ (sub p)
  rw [w.split]
  exact (global_singles v (show singles B ⊆ singles A from fun _ p => sub p)).add_local
    (u _ (show doubles f B ⊆ doubles f A from fun _ p => sub p)) w.disjoint

#print axioms AtomsOf.split
#print axioms GlobalJoint.double_part
#print axioms GlobalJoint.absorb
#print axioms global_singles
#print axioms global_joint_iff

end GaloisForLFunctions.HTGeometry.Distinctions
