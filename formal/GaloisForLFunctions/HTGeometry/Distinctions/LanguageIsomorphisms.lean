import GaloisForLFunctions.HTGeometry.Distinctions.RecoveredIncidence

/-!
# Actions of order isomorphisms on reduced languages

Changing the names of statements transports every strongest
consequence by conjugation. It also transports each restriction
that forgets a whole region, including trivial ones.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

def relabelLoss (e : B ≃o C) (u : Loss B) : Loss C := by
  refine ⟨fun y => e (u.may (e.symm y)),?_,e.monotone.comp (u.mono.comp e.symm.monotone),?_,?_⟩
  · intro y
    exact (e.apply_symm_apply _).ge.trans (e.monotone (u.above _))
  · intro y
    dsimp only
    rw [e.symm_apply_apply,twice]
  intro y h
  obtain ⟨x,rfl⟩ := e.surjective y
  dsimp only at h ⊢
  rw [e.symm_apply_apply] at h
  have k : u.Keeps x := e.injective h
  rw [← map_not e,e.symm_apply_apply,k.neg.eq]

theorem renamed (e : B ≃o C) (u : Loss B) (x : B) :
    (relabelLoss e u).may (e x) = e (u.may x) := by
  change e (u.may (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem rename_back (e : B ≃o C) (u : Loss B) : relabelLoss e.symm (relabelLoss e u) = u := by
  apply Loss.ext
  intro x
  change e.symm ((relabelLoss e u).may (e x)) = _
  rw [renamed,e.symm_apply_apply]

theorem rename_mono (e : B ≃o C) : Monotone (relabelLoss e) :=
  fun _ _ l => Loss.order.mpr fun _ => e.monotone (Loss.order.mp l _)

def liftOrder (e : B ≃o C) : Loss B ≃o Loss C :=
  let p : Loss B ≃ Loss C := ⟨relabelLoss e,relabelLoss e.symm,rename_back e,rename_back e.symm⟩
  p.toOrderIso (rename_mono e) (rename_mono e.symm)

theorem lift_keeps (e : B ≃o C) (u : Loss B) (x : B) :
    (liftOrder e u).Keeps (e x) ↔ u.Keeps x := by
  change (relabelLoss e u).may (e x) = e x ↔ u.may x = x
  rw [renamed,e.injective.eq_iff]

theorem retained_identity : u = v ↔ ∀ x, u.Keeps x ↔ v.Keeps x := by
  refine ⟨by rintro rfl x; rfl,fun h => ?_⟩
  exact le_antisymm (weaker.mpr fun x => (h x).mpr) (weaker.mpr fun x => (h x).mp)

theorem lifted (e : B ≃o C) : Transports (liftOrder e) e := by
  intro x
  apply retained_identity.mpr
  intro y
  obtain ⟨t,rfl⟩ := e.surjective y
  rw [lift_keeps,forget_keeps,forget_keeps,← map_not e,e.le_iff_le,e.le_iff_le]

theorem only_transport {i : Loss B ≃o Loss C} {e : B ≃o C} (h : Transports i e) :
    liftOrder e = i := by
  apply OrderIso.ext
  funext u
  apply retained_identity.mpr
  intro y
  obtain ⟨t,rfl⟩ := e.surjective y
  rw [lift_keeps,h.keeps]

#print axioms renamed
#print axioms rename_back
#print axioms liftOrder
#print axioms lift_keeps
#print axioms retained_identity
#print axioms lifted
#print axioms only_transport

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
