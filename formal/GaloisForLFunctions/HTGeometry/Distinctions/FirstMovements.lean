import GaloisForLFunctions.HTGeometry.Distinctions.ComparingMovements
import GaloisForLFunctions.HTGeometry.Distinctions.LocalInvolution

/-!
# The first nonidentity motions

No support, pairs, assignments or inverse are specified.
Among all maps that preserve tests under inverse image, take
those moving an inclusion-minimal nonempty set of items.
They are exactly the unique local exchanges.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Changes

variable {X : Type*} {H : Set (Set X)} {P D : Set X} {φ ψ : X → X}

variable {A : Set (Item B)} {σ τ : Item B → Item B}

variable {Y : Type*} {K : Set (Set Y)} {α : Item B → Item C} {β : Item C → Item B}

theorem ample_of_move (k : σ ≠ id) : Ample B := by
  by_contra n
  exact k (funext fun i => (n ⟨_,i.property⟩).elim)

theorem smaller_involution (m : Admissible (family B) σ) (k : σ ≠ id) :
    ∃ u : Loss B, ∃ a : u.Binary, u ≠ ⊥ ∧ moved (rename a.orderIso) ⊆ moved σ := by
  have h := ample_of_move k
  obtain ⟨l,rfl⟩ := realize h m
  have n : l ≠ OrderIso.refl B := fun e => k ((renamed_identity h).mpr
    fun x => congrArg (fun f : B ≃o B => f x) e)
  obtain ⟨x,t,r⟩ := different_images n
  obtain ⟨u,a,b,_,z⟩ := localized t (show Disjoint x (l x) from r.symm)
  exact ⟨u,a,b,(comparison h).mpr fun x p => stationary.mpr (z x p)⟩

theorem unique_below (m : Admissible (family B) σ) (k : σ ≠ id)
    (p : IsAtom u) (a : u.Binary) (t : moved σ ⊆ moved (rename a.orderIso)) :
    σ = rename a.orderIso := by
  have h := ample_of_move k
  obtain ⟨l,rfl⟩ := realize h m
  have i : u.Invisible l := fun _ r => (comparison h).mp t _ (stationary.mpr r)
  have e := ((minimal_symmetry p).mp i).resolve_left (mt (renamed_identity h).mpr k)
  exact funext fun x => Subtype.ext (congrFun e x.val).symm

theorem first_move (h : Ample B) : FirstMove (family B) σ ↔
    ∃ u : Loss B, ∃ a : u.Binary, IsAtom u ∧ σ = rename a.orderIso := by
  constructor
  · rintro ⟨m,k,r⟩
    obtain ⟨u,a,b,t⟩ := smaller_involution m k
    have e := r _ (rename_ok _) (mt (trivial h a).mp b) t
    have p : IsAtom u := by
      refine ⟨b,fun v l => by_contra fun n => ?_⟩
      have c := a.down l.le
      have q := (binary_comparison h c a).mpr l.le
      exact l.not_ge ((binary_comparison h a c).mp
        (t.trans (r _ (rename_ok _) (mt (trivial h c).mp n) (q.trans t))))
    exact ⟨u,a,p,unique_below m k p a e⟩
  rintro ⟨u,a,p,rfl⟩
  exact ⟨rename_ok _,mt (trivial h a).mp p.1,fun ψ z n b => by rw [unique_below z n p a b]⟩

theorem first_local (h : Ample B) (p : IsAtom u) (a : u.Binary) :
    Change (family B) (yes u) σ ↔ σ = rename a.orderIso := by
  rw [change_iff h p (show Acts (assign a.orderIso) u from ⟨a,rfl⟩),perm_assign]

theorem local_characterization : FirstMove (family B) σ ↔
    ∃! P, First (family B) P ∧ Change (family B) P σ := by
  constructor
  · intro q
    have h := ample_of_move q.2.1
    obtain ⟨u,a,p,rfl⟩ := (first_move h).mp q
    refine ⟨_,⟨(first_reading h).mpr ⟨u,p,rfl⟩,(first_local h p a).mpr rfl⟩,?_⟩
    rintro D ⟨j,k⟩
    obtain ⟨v,b,rfl⟩ := (first_reading h).mp j
    have l := elementary_binary b
    have e := (first_local h b l).mp k
    have r := (binary_comparison h a l).mp (by rw [e])
    exact congrArg yes ((b.le_iff_eq p.1).mp r).symm
  rintro ⟨P,⟨m,k⟩,_⟩
  have h := ample_of_move k.2
  obtain ⟨u,p,rfl⟩ := (first_reading h).mp m
  exact (first_move h).mpr ⟨u,elementary_binary p,p,(first_local h p (elementary_binary p)).mp k⟩

#print axioms smaller_involution
#print axioms unique_below
#print axioms first_move
#print axioms first_local
#print axioms local_characterization

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
