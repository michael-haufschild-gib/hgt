import GaloisForLFunctions.HTGeometry.Distinctions.Components
import GaloisForLFunctions.HTGeometry.Distinctions.Realizations

/-!
# Complete assemblies are exactly the involutive realizations

At a first distinction no two simultaneously realizable elementary
changes compete for a place. Hence putting them together acts on
every point without an order or a convergence prescription. This
construction is inverse to decomposing an involution into its
visible minimal supports.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s : Set X}

abbrev Assembly (f : X → Y) (s : Set X) :=
  {A : Set (Move f) // A ∈ joint f ∧ extent A = s}

/-- An elementary change occurs when the permutation realizes it
on its whole support. -/
def pieces (f : X → Y) (e : Equiv.Perm X) : Set (Move f) :=
  {a | ∀ x ∈ a.val, e x = a.turn x}

namespace Reversals

variable (r : Reversals f s)

theorem from_point (x : X) (p : x ∈ s) :
    Move.make (r.val.property.1 x p).symm ∈ pieces f r.val.val := by
  intro y q
  rw [Move.turn_make]
  change y ∈ ({x,r.val.val x} : Set X) at q
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
  rcases q with rfl|rfl
  · exact (Equiv.swap_apply_left _ _).symm
  exact (r.property x).trans (Equiv.swap_apply_right _ _).symm

theorem total : extent (pieces f r.val.val) = s := by
  ext x
  constructor
  · rintro ⟨a,u,v⟩
    apply (r.val.property.support x).mpr
    rw [u x v]
    exact a.realizes.1 _ v
  exact fun p => ⟨_,r.from_point x p,.inl rfl⟩

theorem partials : pieces f r.val.val ∈ joint f :=
  joint_iff.mpr fun _ u _ v x p q _ =>
    Move.partner_eq p q ((u x p).symm.trans (v x q))

def assembly : Assembly f s := ⟨_,r.partials,r.total⟩

theorem extensional (q : Reversals f s) (e : r.assembly = q.assembly) : r = q := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases p : x ∈ s
  · have u : Move.make (r.val.property.1 x p).symm ∈ q.assembly.val := by
      rw [← e]
      exact r.from_point x p
    exact ((r.from_point x p) x (.inl rfl)).trans (u x (.inl rfl)).symm
  exact (r.val.property.2 _ p).trans (q.val.property.2 _ p).symm

end Reversals

namespace Assembly

variable (A : Assembly f s)

theorem within {a : Move f} (p : a ∈ A.val) : a.val ⊆ s :=
  A.property.2 ▸ inside_change p
where
  inside_change {B : Set (Move f)} {a : Move f} (k : a ∈ B) : a.val ⊆ extent B :=
    fun _ q => ⟨a,k,q⟩

theorem through (x : X) (p : x ∈ s) : ∃ a ∈ A.val, x ∈ a.val := by
  change x ∈ extent A.val
  rwa [A.property.2]

def apply (x : X) : X :=
  if p : x ∈ s then (A.through x p).choose.turn x else x

theorem exterior (x : X) (p : x ∉ s) : A.apply x = x := by rw [apply,dif_neg p]

theorem hits (x : X) (p : x ∈ s) : f (A.apply x) ≠ f x := by
  rw [apply,dif_pos p]
  exact (A.through x p).choose.realizes.1 x (A.through x p).choose_spec.2

variable (h : First f)

include h in
theorem unique {a b : Move f} (u : a ∈ A.val) (v : b ∈ A.val)
    {x} (p : x ∈ a.val) (q : x ∈ b.val) : a = b :=
  unique_at A.property.1 u v p q (joined_iff.mp ((first_connected.mp h).2 a b))

include h in
theorem on_piece {a : Move f} (u : a ∈ A.val) {x} (p : x ∈ a.val) :
    A.apply x = a.turn x := by
  have k := A.within u p
  rw [apply,dif_pos k,A.unique h (A.through x k).choose_spec.1 u (A.through x k).choose_spec.2 p]

include h in
theorem twice : Function.Involutive A.apply := by
  intro x
  by_cases p : x ∈ s
  · obtain ⟨a,u,v⟩ := A.through x p
    rw [A.on_piece h u v,A.on_piece h u (Move.partner v).1,a.involutive x]
  rw [A.exterior _ p,A.exterior _ p]

def reversal (h : First f) : Reversals f s :=
  ⟨⟨(A.twice h).toPerm _,A.hits,A.exterior⟩,A.twice h⟩

theorem recovers :
    (A.reversal h).assembly = A := by
  apply Subtype.ext
  change pieces f (A.reversal h).val.val = A.val
  ext a
  constructor
  · intro u
    obtain ⟨x,p⟩ := a.property.1
    have q : x ∈ s := ((A.reversal h).val.property.support x).mpr (by
      rw [u x p]; exact a.realizes.1 _ p)
    obtain ⟨b,v,w⟩ := A.through x q
    have e : a = b := Move.partner_eq p w ((u x p).symm.trans (A.on_piece h v w))
    rwa [e]
  exact fun p _ q => A.on_piece h p q

end Assembly

def First.decompose (h : First f) (s : Set X) : Reversals f s ≃ Assembly f s where
  toFun r := r.assembly
  invFun A := A.reversal h
  left_inv r := Reversals.extensional _ _ (r.assembly.recovers h)
  right_inv A := A.recovers h

def First.pairings (h : First f) (s : Set X) (o : X) :
    Assembly f s ≃ Pairing f s o :=
  (h.decompose s).symm.trans (h.reversals s o)

def First.full (h : First f) (s : Set X) (o : X) :
    Actual f s ≃ Assembly f s × Assembly f s :=
  (h.realizations s o).trans ((h.pairings s o).symm.prodCongr (h.pairings s o).symm)

theorem First.full_back (h : First f) (s : Set X) (o : X) (a : Actual f s) :
    h.full s o a.back = (h.full s o a).swap := rfl

theorem First.assembles (h : First f) :
    Possible f s ↔ Nonempty (Assembly f s) := by
  obtain ⟨x,_,_⟩ := detected.mp h.1
  rw [h.possible x]
  exact ⟨fun ⟨p⟩ => ⟨(h.pairings s x).symm p⟩,fun ⟨p⟩ => ⟨h.pairings s x p⟩⟩

#print axioms Reversals.extensional
#print axioms Assembly.recovers
#print axioms First.decompose
#print axioms First.pairings
#print axioms First.full
#print axioms First.full_back
#print axioms First.assembles

end GaloisForLFunctions.HTGeometry.Distinctions
