import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three branches with two nested contacts

Fix a commuting scalar ring and ask which unital subalgebras of three
copies have exactly the specified images on each pair. The contacts
are (a), (ac) and (a). Scalars need not be cancellable in this ring.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

def triple (a c x u v : R) : Fin 3 → R := ![x,x+a*u,x+a*u+a*c*v]

@[simp] theorem first (a c x u v : R) : triple a c x u v 0 = x := rfl
@[simp] theorem middle (a c x u v : R) : triple a c x u v 1 = x+a*u := rfl
@[simp] theorem last (a c x u v : R) : triple a c x u v 2 = x+a*u+a*c*v := rfl

omit [CommRing R] in
theorem ext3 {p q : Fin 3 → R} (h : p 0 = q 0) (k : p 1 = q 1) (l : p 2 = q 2) :
    p = q := by
  funext i
  fin_cases i
  · exact h
  · exact k
  · exact l

def projected (A : Subalgebra R (Fin 3 → R)) (i j : Fin 3) (x y : R) :=
  ∃ z ∈ A, z i = x ∧ z j = y

def Pairs (a c : R) (A : Subalgebra R (Fin 3 → R)) :=
  (∀ x y : R, projected A 0 1 x y ↔ a ∣ y-x) ∧
  (∀ x y : R, projected A 1 2 x y ↔ a*c ∣ y-x) ∧
  (∀ x y : R, projected A 0 2 x y ↔ a ∣ y-x)

/-- The mixed equation that cannot be read on individual pairs. -/
def Admits (a c : R) (I : Ideal R) (r : R) (z : Fin 3 → R) :=
  ∃ x u v, z = triple a c x u v ∧ v-r*u ∈ I

def UnitMod (I : Ideal R) (r : R) := ∃ s : R, 1-r*s ∈ I

theorem unit_iff : UnitMod I r ↔ IsUnit (Ideal.Quotient.mk I r) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨Ideal.Quotient.mk I s,?_⟩
    rw [← map_mul,eq_comm,← map_one (Ideal.Quotient.mk I),Ideal.Quotient.eq]
    exact hs
  · rintro ⟨s,hs⟩
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨u,Ideal.Quotient.eq.mp (by rw [map_one,map_mul,hs])⟩

def Valid (a c : R) (I : Ideal R) (r : R) :=
  a ∈ I ∧ (∀ v, a*c*v = 0 → v ∈ I) ∧ UnitMod I r ∧ UnitMod I (1+c*r)

theorem triple_form {z : Fin 3 → R} (h : a ∣ z 1-z 0) (k : a*c ∣ z 2-z 1) :
    ∃ u v, z = triple a c (z 0) u v := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨u,v,ext3 rfl ?_ ?_⟩
  · rw [middle,← hu,add_sub_cancel]
  rw [last,← hu,← hv,add_sub_cancel,add_sub_cancel]

theorem Pairs.form (h : Pairs a c A) {z : Fin 3 → R} (hz : z ∈ A) :
    ∃ u v, z = triple a c (z 0) u v := by
  exact triple_form ((h.1 _ _).mp ⟨z,hz,rfl,rfl⟩) ((h.2.1 _ _).mp ⟨z,hz,rfl,rfl⟩)

theorem valid_triple (h : Valid a c I r) (x u v : R) :
    Admits a c I r (triple a c x u v) ↔ v-r*u ∈ I := by
  refine ⟨?_,fun e => ⟨x,u,v,rfl,e⟩⟩
  rintro ⟨y,w,z,he,hh⟩
  have h0 : x = y := congrFun he 0
  subst y
  have h1 : a*u = a*w := add_left_cancel (show x+a*u=x+a*w from congrFun he 1)
  have h2 : x+a*u+a*c*v=x+a*w+a*c*z := congrFun he 2
  rw [h1] at h2
  have hu := h.2.1 (u-w) (by rw [mul_right_comm,mul_sub,h1,sub_self,zero_mul])
  have hv := h.2.1 (v-z) (by rw [mul_sub,add_left_cancel h2,sub_self])
  rw [show v-r*u = v-z + (z-r*w) - r*(u-w) by ring]
  exact I.sub_mem (I.add_mem hv hh) (I.mul_mem_left _ hu)

end
end HTGeometry.ConstraintRelativity.ThreeBranches
