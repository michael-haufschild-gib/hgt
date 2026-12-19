import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicSymmetries

/-!
# Reversing the interior and exterior of a step

On the two lost atoms a symmetry fixing the step either
does nothing or exchanges them. A motion outside the step
fixing each partner is possible only if there are exactly
two exterior atoms.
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

theorem Relabels.stable (k : Relabels f e) (h : f u = u) (p : Point B) :
    e p ∈ endpoints u ↔ p ∈ endpoints u := by
  have t := k.carries p u
  rwa [h] at t

theorem Relabels.within (k : Relabels f e) (h : f u = u) :
    (∀ p ∈ endpoints u, e p = p) ∨ (∀ p ∈ endpoints u, e p = action u p) := by
  obtain ⟨p,q,n,rfl⟩ := presentation u
  have l : e p ∈ endpoints (merge n) := (k.stable h p).mpr (by rw [merge_ends]; exact .inl rfl)
  have m : e q ∈ endpoints (merge n) := (k.stable h q).mpr (by rw [merge_ends]; exact .inr rfl)
  rw [merge_ends] at l m ⊢
  have t : e p ≠ e q := fun z => n (e.injective z)
  rcases (show e p = p ∨ e p = q from l) with a|a
  · have b : e q = q := m.resolve_left (fun x => t (a.trans x.symm))
    left
    rintro _ (rfl|rfl)
    · exact a
    exact b
  have b : e q = p := m.resolve_right (fun x => t (a.trans x.symm))
  right
  rintro _ (rfl|rfl)
  · exact a.trans (action_left n).symm
  exact b.trans (action_right n).symm

theorem partner_at (l : p ∉ endpoints u) (m : q ∉ endpoints u) (n : p ≠ q) :
    Adequate {u,merge n} := by
  rw [pair_adequate,merge_ends]
  apply Set.disjoint_left.mpr
  rintro _ a (rfl|rfl)
  · exact l a
  exact m a

theorem Intrinsic.outside (a : AtLeastThree (Point B)) (h : Intrinsic u f)
    (k : Relabels f e) (l : p ∉ endpoints u) (n : e p ≠ p) :
    ∃ v, SolePartner u v ∧ ∀ q, q ∉ endpoints u → e q = action v q := by
  have b := mt (k.stable (h.fixes a (.inl rfl)) p).mp l
  have t := partner_at b l n
  have g : SolePartner u (merge n) := by
    apply sole_iff.mpr
    refine ⟨t,fun q => ?_⟩
    by_cases r : q ∈ endpoints u
    · exact .inl r
    right
    rw [merge_ends]
    by_cases m : q = p
    · exact .inr m
    have c := h.fixes a (.inr (partner_at l r (Ne.symm m)))
    have d := (k.stable c p).mpr (by rw [merge_ends]; exact .inl rfl)
    rw [merge_ends] at d
    exact .inl ((show e p = p ∨ e p = q from d).resolve_left n).symm
  refine ⟨_,g,fun q r => ?_⟩
  have o := k.within (h.fixes a (.inr t))
  have i : p ∈ endpoints (merge n) := by rw [merge_ends]; exact .inr rfl
  exact (o.resolve_left (fun z => n (z p i))) q (((sole_iff.mp g).2 q).resolve_left r)

theorem transport_id : transport (Equiv.refl (Point B)) = Equiv.refl _ := by
  apply Equiv.ext
  intro u
  obtain ⟨p,q,n,rfl⟩ := presentation u
  rw [on_merge]
  rfl

theorem transport_trans (e g : Equiv.Perm (Point B)) :
    transport (e.trans g) = (transport e).trans (transport g) := by
  apply Equiv.ext
  intro u
  obtain ⟨p,q,n,rfl⟩ := presentation u
  change _ = transport g (transport e (merge n))
  rw [on_merge,on_merge,on_merge]
  rfl

#print axioms Relabels.stable
#print axioms Relabels.within
#print axioms partner_at
#print axioms Intrinsic.outside
#print axioms transport_id
#print axioms transport_trans

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
