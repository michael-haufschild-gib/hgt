import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExtension
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JointMemory

/-!
# From joint laws to tests on unrestricted data

A compatible observation in V is presented as an element of the larger
space B. Given operations on B extending the controls of a law A, the
least possible dimension of a detector on B splits into two terms for
each candidate family H of scalar histories. The first is dim H. The
second is the least rank of the commutation errors of a linear extension
of the quotient readout. The minimum runs over the same families that
classify intermediate laws, with the one extra requirement that they
distinguish the marked datum.
-/

namespace HTGeometry.ConstraintRelativity.JointLaw
open Module Continuation
noncomputable section

variable {k V B ι α β : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup B] [Module k B] {S : System k V ι α β} {A : Submodule k V}
  {H : Submodule k (History k V α β)}

/-- Every finite invariant subspace of the tests has exactly as many
independent initial values as its dimension. -/
theorem joint_finrank [FiniteDimensional k H] (hl : Local S) (hf : Full S A)
    (i : ι) (he : H ≤ tests S A) (hs : Stable after H) :
    finrank k (V ⧸ joint H) = finrank k H := by
  have e := he.trans (tests_le S A)
  have had := finite_admissible e hs (fun j g hg => tests_faithful hl (hf j) g (he hg))
  haveI := (joint_dimension H).1
  have eq := (testsDual hl (joint_law e hs) (joint_squares e) (had.full i)).finrank_eq
  rw [had.recover hl i,Subspace.dual_finrank_eq] at eq
  exact eq.symm

/-- Whether a detector on the larger space exists at the stated dimension
with a specified family of tests on the compatible space. -/
def Fits (S : System k V ι α β) (A : Submodule k V)
    (T : Letter A α β → End k B) (f : V →ₗ[k] B)
    (H : Submodule k (History k V α β)) (n : ℕ) : Prop :=
  ∃ h : Stable (control S A) (joint H), ∃ r : B →ₗ[k] (V ⧸ joint H),
    (∀ y, r (f y) = (joint H).mkQ y) ∧
    FiniteDimensional k (LinearMap.range (errors T (induced (control S A) (joint H) h) r)) ∧
    finrank k H +
      finrank k (LinearMap.range (errors T (induced (control S A) (joint H) h) r)) ≤ n

/-- Histories count states on compatible inputs. The commutation error
counts precisely the additional states required outside that space. -/
theorem unrestricted {T : Letter A α β → End k B} {f : V →ₗ[k] B}
    (h : ∀ a y, T a (f y) = f (control S A a y))
    (hl : Local S) (hd : Separate S) (ha : Law S A) (hf : Full S A)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (x : V) (n : ℕ) :
    retains T (A.map f) (f x) n ↔
      ∃ H ≤ tests S A, Stable after H ∧ (∃ g ∈ H, g [] x ≠ 0) ∧
        FiniteDimensional k H ∧ Fits S A T f H n := by
  rw [extension_cost h]
  constructor
  · rintro ⟨Q,e,hx,hs,r,he,hfq,hfe,hn⟩
    have hb := law_of_stable hd ha hf hij e hs
    have hfull : Full S Q := by
      intro p y
      obtain ⟨z,hz,hy⟩ := hf p y
      exact ⟨z,hz,e hy⟩
    have hp := hd.squares hb hfull hij hil hjl
    let E := testsDual hl hb hp (hfull i)
    have eq := recover hb hp (hfull i)
    refine ⟨tests S Q,tests_anti S e,tests_stable S Q,?_,E.symm.finiteDimensional,?_⟩
    · have ht : x ∉ joint (tests S Q) := by rwa [eq]
      rw [mem_joint] at ht
      push Not at ht
      exact ht
    · unfold Fits
      rw [eq,E.finrank_eq,Subspace.dual_finrank_eq]
      exact ⟨hs,r,he,hfe,hn⟩
  · rintro ⟨H,he,hs,⟨g,hg,hx⟩,hfH,ht,r,hr,hfe,hn⟩
    have e := (tests_iff (he.trans (tests_le S A)) hs).mp he
    refine ⟨joint H,e,fun hm => hx (mem_joint.mp hm g hg),ht,r,hr,
      (joint_dimension H).1,hfe,?_⟩
    rwa [joint_finrank hl hf i he hs]

end
end HTGeometry.ConstraintRelativity.JointLaw
