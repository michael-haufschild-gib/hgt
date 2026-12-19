import GaloisForLFunctions.HTGeometry.Distinctions.CompatibilityIsAMixedObservation

/-!
# Finite paths of observed bits

Given arbitrary partial specifications, close them under reversed observations and taking the outside of extensions. If all loops return the bit with labels forgotten, every pair joined by a path has a unique inferred record.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {req : I → I → Set (Set (Set (Bool × X)))} {k : I}

/-- Partial specifications may omit both directions or give conflicting records. -/
def Fits (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X))))
    (K : Set (Set (I × X))) :=
  Exhaustive M K ∧ Complete K ∧ ∀ i j B, B ∈ req i j → pair K i j = B

/-- Close the specifications under reading backwards and taking the outside
of a minimum three-copy extension. Every derivation is finite. -/
inductive Path (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X)))) :
    I → I → Set (Set (Bool × X)) → Prop where
  | stay (i : I) : Path M req i i (eraseIndex M)
  | given {i j : I} {B : Set (Set (Bool × X))} (b : B ∈ req i j) : Path M req i j B
  | back {i j : I} {B : Set (Set (Bool × X))} (p : Path M req i j B) : Path M req j i (reverse B)
  | follow {i j k : I} {B C D : Set (Set (Bool × X))} (p : Path M req i j B) (q : Path M req j k C)
      (w : Then M B C D) : Path M req i k D

def Legal (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X)))) :=
  ∀ i j B, B ∈ req i j → Minimum M B

def Flat (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X)))) :=
  Legal M req ∧ ∀ i B, Path M req i i B → B = eraseIndex M

def Joined (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X)))) (i j : I) :=
  ∃ B, Path M req i j B

theorem link_minimum [Finite X] (g : Complete M) (h : Symmetry M e) :
    Minimum M (link g e) := (h.linked g).1.minimum false

theorem unit_minimum [Finite X] (M : Set (Set X)) : Minimum M (eraseIndex M) :=
  by rw [← link_id (finite_complete M)]; exact link_minimum _ (identity_symmetry M)

theorem Path.valid [Finite X] (a : Legal M req) (p : Path M req i j B) :
    Minimum M B := by
  induction p with
  | stay => exact unit_minimum _
  | given h => exact a _ _ _ h
  | back _ ih => exact ((both_directions _ _).mp ih).1.valid.2.1
  | follow _ _ w _ _ => exact w.valid.2.2

theorem Flat.unique [Finite X] (a : Flat M req) (p : Path M req i j B)
    (q : Path M req i j C) : B = C := by
  obtain ⟨D,w,_⟩ := (unique_product _ _ _).mp ⟨(Path.back p).valid a.1,q.valid a.1⟩
  rw [a.2 _ _ ((Path.back p).follow q w)] at w
  exact (((reversal _ _ _).mp ((both_directions _ _).mp (p.valid a.1)).2).2).trans
    ((reversal _ _ _).mp w).2.symm

theorem Joined.refl (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X))))
    (i : I) : Joined M req i i := ⟨_,.stay _⟩

theorem Joined.symm (p : Joined M req i j) : Joined M req j i := by
  obtain ⟨_,t⟩ := p
  exact ⟨_,t.back⟩

theorem Joined.trans [Finite X] (a : Legal M req) (p : Joined M req i j)
    (q : Joined M req j k) : Joined M req i k := by
  obtain ⟨_,w⟩ := p
  obtain ⟨_,b⟩ := q
  obtain ⟨_,l,_⟩ := (unique_product _ _ _).mp ⟨w.valid a,b.valid a⟩
  exact ⟨_,w.follow b l⟩

theorem Legal.representatives [Finite X] (a : Legal M req) :
    ∃ r : I → I, (∀ i, Joined M req (r i) i) ∧ ∀ i j, Joined M req i j → r i = r j := by
  let C := fun i => {j | Joined M req j i}
  have t (i) : (C i).Nonempty := ⟨i,Joined.refl _ _ _⟩
  refine ⟨fun i => (t i).choose,fun i => (t i).choose_spec,?_⟩
  intro i j p
  have l : C i = C j := Set.ext fun _ =>
    ⟨fun h => Joined.trans a h p,fun h => Joined.trans a h p.symm⟩
  exact congrArg (fun w : {s : Set I // s.Nonempty} => w.property.choose)
    (show (⟨C i,t i⟩ : {s : Set I // s.Nonempty}) = ⟨C j,t j⟩ from Subtype.ext l)

#print axioms link_minimum
#print axioms unit_minimum
#print axioms Path.valid
#print axioms Flat.unique
#print axioms Joined.refl
#print axioms Joined.symm
#print axioms Joined.trans
#print axioms Legal.representatives

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
