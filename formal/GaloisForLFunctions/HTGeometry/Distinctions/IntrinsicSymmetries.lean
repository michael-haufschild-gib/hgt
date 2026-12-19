import GaloisForLFunctions.HTGeometry.Distinctions.QuandleOfLosses

/-!
# Symmetries intrinsic to one step

A motion assigned to a step without a choice of labels
must commute with every symmetry fixing the step. Reflecting
in any partner then forces the motion to fix that partner.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

variable {f g : Equiv.Perm (Step B)} {e : Equiv.Perm (Point B)}

def Intrinsic (u : Step B) (f : Equiv.Perm (Step B)) :=
  Triples f ∧ ∀ g : Equiv.Perm (Step B), Triples g → g u = u → Function.Commute f g

def SolePartner (u v : Step B) := Adequate {u,v} ∧ ∀ w, Adequate {u,w} → w = v

theorem together : Adequate {u,v} ↔ Adequate {v,u} := by
  rw [pair_adequate,pair_adequate,disjoint_comm]

theorem natural_reflection (u : Step B) : Intrinsic u (reflect u) := by
  refine ⟨symmetries u,?_⟩
  intro g k l v
  exact (((ternary_algebra.mp k) u v).trans (by rw [l])).symm

theorem natural_id (u : Step B) : Intrinsic u (Equiv.refl _) := ⟨fun _ _ _ => Iff.rfl,
  fun _ _ _ _ => rfl⟩

theorem Intrinsic.sequence (h : Intrinsic u f) (k : Intrinsic u g) :
    Intrinsic u (f.trans g) := by
  refine ⟨fun x y z => (k.1 _ _ _).trans (h.1 x y z),?_⟩
  intro t a l x
  change g (f (t x)) = t (g (f x))
  rw [h.2 _ a l x,k.2 _ a l (f x)]

theorem Intrinsic.fixes (a : AtLeastThree (Point B)) (h : Intrinsic u f)
    (l : v = u ∨ Adequate {u,v}) : f v = v := by
  apply reflect_faithful a
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := f.surjective x
  have k : reflect v u = u := fixed_iff.mpr (l.imp_right together.mp)
  exact (ternary_algebra.mp h.1 v y).symm.trans (h.2 _ (symmetries v) k y)

theorem SolePartner.forced (h : SolePartner u v) (t : Triples f) (m : f u = u) : f v = v :=
  h.2 _ (by simpa only [m] using (t.pair _ _).mpr h.1)

theorem SolePartner.intrinsic (h : SolePartner u v) : Intrinsic u (reflect v) :=
  ⟨symmetries v,fun g k l => (natural_reflection v).2 g k (h.forced k l)⟩

theorem sole_iff :
    SolePartner u v ↔ Adequate {u,v} ∧ ∀ p : Point B, p ∈ endpoints u ∨ p ∈ endpoints v := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,fun p => ?_⟩
    by_cases k : p ∈ endpoints u
    · exact .inl k
    by_cases l : p ∈ endpoints v
    · exact .inr l
    obtain ⟨q,b⟩ := has_endpoint v
    have n : p ≠ q := fun e => l (e.symm ▸ b)
    have z : Adequate {u,merge n} := by
      rw [pair_adequate,merge_ends]
      apply Set.disjoint_left.mpr
      rintro _ a (rfl|rfl)
      · exact k a
      exact Set.disjoint_left.mp (pair_adequate.mp t) a b
    have w : p ∈ endpoints (merge n) := by rw [merge_ends]; exact .inl rfl
    exact .inr (h _ z ▸ w)
  rintro ⟨t,h⟩
  refine ⟨t,fun w k => ?_⟩
  obtain ⟨p,q,n,rfl⟩ := presentation w
  have g (z) (l : z ∈ endpoints (merge n)) : z ∈ endpoints v :=
    (h z).resolve_left (fun m => Set.disjoint_left.mp (pair_adequate.mp k) m l)
  exact (from_ends n (g p (by rw [merge_ends]; exact .inl rfl))
    (g q (by rw [merge_ends]; exact .inr rfl))).symm

#print axioms natural_reflection
#print axioms Intrinsic.sequence
#print axioms Intrinsic.fixes
#print axioms SolePartner.forced
#print axioms SolePartner.intrinsic
#print axioms sole_iff

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
