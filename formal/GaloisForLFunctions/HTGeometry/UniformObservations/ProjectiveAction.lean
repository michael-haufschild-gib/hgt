import GaloisForLFunctions.HTGeometry.UniformObservations.ProjectiveFactors

/-!
# Composition on the locus of maximum return

A faithful map between two response geometries must preserve every
product or reverse every product. In particular the projective points
in the maximum locus acquire an operation precisely when the original
points do, with a unique extension in each prescribed order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E F : Type*} {N : Set (Set E)} {M : Set (Set F)}
  {m : E → E → E} {n : F → F → F} {f : E → F}

/-- No preservation of an operation is assumed in a faithful map. -/
theorem Faithful.actions (p : Faithful N M f) (h : Binary.Responds N m)
    (k : Binary.Responds M n) :
    (∀ x y, n (f x) (f y) = f (m x y)) ∨ (∀ x y, n (f x) (f y) = f (m y x)) := by
  rcases h.roles.unique h.connected (p.pull k.roles) with eq|eq
  · left
    intro x y
    have u := h.incident x y
    rw [eq] at u
    exact k.output_iff.mpr ⟨Quotient.exact u.1,Quotient.exact u.2⟩
  · right
    intro x y
    have u := h.incident y x
    rw [eq] at u
    exact k.output_iff.mpr ⟨Quotient.exact u.2,Quotient.exact u.1⟩

namespace Projective

variable [Fintype E] (h : Binary.Responds N m)

def mix (p q : Point N) : Point N :=
  (chart h).symm ((chart h p).1,(chart h q).2)

theorem mixed (p q : Point N) :
    chart h (mix h p q) = ((chart h p).1,(chart h q).2) :=
  (chart h).apply_symm_apply _

theorem response : Binary.Responds (family N) (mix h) := by
  refine ⟨?_,?_,?_⟩
  · intro p q t
    rw [touch_chart h] at t
    rcases t with u|v
    · right
      apply (chart h).injective
      rw [mixed]
      exact Prod.ext u rfl
    · left
      apply (chart h).injective
      rw [mixed]
      exact Prod.ext rfl v.symm
  · intro p q r
    rw [touch_chart h,touch_chart h,mixed,mixed,mixed,mixed]
    exact ⟨.inl rfl,.inr rfl⟩
  · intro p q r t
    rw [touch_chart h,mixed,mixed] at t
    rcases t with u|v
    · right
      apply (chart h).injective
      rw [mixed]
      exact Prod.ext u.symm rfl
    · left
      apply (chart h).injective
      rw [mixed]
      exact Prod.ext rfl v

/-- Existence is unchanged on forgetting all the original point labels. -/
theorem equivalent (p : Activation.Pairs N) :
    (∃ m, Binary.Responds N m) ↔ ∃ n, Binary.Responds (family N) n :=
  ⟨fun ⟨_,k⟩ => ⟨_,response k⟩,reflects p⟩

theorem sign_iff (p : Activation.Pairs N) (o : E) :
    (returned N (radial N o (-1))).re = (Fintype.card E : ℝ)^2 ↔
    ∃ n, Binary.Responds (family N) n :=
  (p.signs_decide o).trans (equivalent p)

private theorem small (s : ∀ x y : E, x = y) (p q : Point N) : p = q := by
  apply Subtype.ext
  have eq := same_line p.val.rep_nonzero q.val.rep_nonzero (by
    intro i k
    rw [s i k,mul_comm,sub_self])
  exact p.val.mk_rep.symm.trans (eq.trans q.val.mk_rep)

/-- A response on the finite set lifts to a unique operation on all
maximizing rays. The agreement test involves only the marked points. -/
theorem lift_unique (p : Activation.Pairs N) (g : Binary.Responds N m) :
    ∃! n, Binary.Responds (family N) n ∧
      ∀ x y, n (embed p x) (embed p y) = embed p (m x y) := by
  have ex : ∃ n, Binary.Responds (family N) n ∧
      ∀ x y, n (embed p x) (embed p y) = embed p (m x y) := by
    rcases (faithful p).actions g (response g) with u|u
    · exact ⟨_,response g,u⟩
    · exact ⟨_,(response g).reversed,fun x y => u y x⟩
  obtain ⟨n,k,b⟩ := ex
  refine ⟨n,⟨k,b⟩,?_⟩
  rintro a ⟨l,c⟩
  by_cases s : ∀ x y : E, x = y
  · funext x y
    exact small s _ _
  push Not at s
  obtain ⟨x,y,d⟩ := s
  exact k.orientation l (fun e => d ((faithful p).1 e)) ((c x y).trans (b x y).symm)

/-- Every order on the full locus restricts to a unique order on the marks. -/
theorem restrict_unique (p : Activation.Pairs N) {n : Point N → Point N → Point N}
    (k : Binary.Responds (family N) n) :
    ∃! m, Binary.Responds N m ∧ ∀ x y, n (embed p x) (embed p y) = embed p (m x y) := by
  obtain ⟨a,g⟩ := reflects p ⟨n,k⟩
  have ex : ∃ m, Binary.Responds N m ∧
      ∀ x y, n (embed p x) (embed p y) = embed p (m x y) := by
    rcases (faithful p).actions g k with u|u
    · exact ⟨a,g,u⟩
    exact ⟨_,g.reversed,u⟩
  obtain ⟨m,w,t⟩ := ex
  refine ⟨m,⟨w,t⟩,?_⟩
  rintro b ⟨_,l⟩
  funext x y
  exact (faithful p).1 ((l x y).symm.trans (t x y))

#print axioms Faithful.actions
#print axioms response
#print axioms equivalent
#print axioms sign_iff
#print axioms lift_unique
#print axioms restrict_unique

end Projective

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
