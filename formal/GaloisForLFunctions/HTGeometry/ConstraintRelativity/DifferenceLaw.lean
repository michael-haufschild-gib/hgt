import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThreeContacts

/-!
# The algebra of a congruence between two differences

Products respect the congruence because both nonlinear terms in the
normalized differences have a common factor a.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem diagonal (a c x : R) :
    triple a c x 0 0 = algebraMap R (Fin 3 → R) x := by
  change _ = fun _ => x
  exact ext3 rfl (by simp) (by simp)

theorem sum_eq (a c x u v y w z : R) :
    triple a c x u v + triple a c y w z = triple a c (x+y) (u+w) (v+z) := by
  apply ext3 <;> simp only [Pi.add_apply,first,middle,last] <;> ring

theorem product_eq (a c x u v y w z : R) :
    triple a c x u v * triple a c y w z =
      triple a c (x*y) (x*w+y*u+a*(u*w)) (x*z+y*v+a*(u*z+v*w+c*v*z)) := by
  apply ext3 <;> simp only [Pi.mul_apply,first,middle,last] <;> ring

theorem common (a c : R) (I : Ideal R) (r x : R) :
    Admits a c I r (algebraMap R (Fin 3 → R) x) :=
  ⟨x,0,0,(diagonal a c x).symm,by rw [mul_zero,sub_zero];exact I.zero_mem⟩

theorem add_rule {p q : Fin 3 → R}
    (h : Admits a c I r p) (k : Admits a c I r q) : Admits a c I r (p+q) := by
  obtain ⟨x,u,v,rfl,hv⟩ := h
  obtain ⟨y,w,z,rfl,hz⟩ := k
  refine ⟨_,_,_,sum_eq _ _ _ _ _ _ _ _,?_⟩
  rw [mul_add,add_sub_add_comm]
  exact I.add_mem hv hz

theorem mul_rule (ha : a ∈ I) {p q : Fin 3 → R}
    (h : Admits a c I r p) (k : Admits a c I r q) : Admits a c I r (p*q) := by
  obtain ⟨x,u,v,rfl,hv⟩ := h
  obtain ⟨y,w,z,rfl,hz⟩ := k
  refine ⟨_,_,_,product_eq _ _ _ _ _ _ _ _,?_⟩
  have he := I.add_mem (I.add_mem (I.mul_mem_left x hz) (I.mul_mem_left y hv))
    (I.mul_mem_right (u*z+v*w+c*v*z-r*(u*w)) ha)
  convert he using 1
  ring

def law (h : Valid a c I r) : Subalgebra R (Fin 3 → R) where
  carrier := {z | Admits a c I r z}
  add_mem' := add_rule
  mul_mem' := mul_rule h.1
  zero_mem' := by simpa only [Set.mem_setOf_eq,map_zero] using common a c I r 0
  one_mem' := by simpa only [Set.mem_setOf_eq,map_one] using common a c I r 1
  algebraMap_mem' := common a c I r

theorem law_mem (h : Valid a c I r) (z : Fin 3 → R) :
    z ∈ law h ↔ Admits a c I r z := Iff.rfl

theorem law_triple (h : Valid a c I r) (x u v : R) :
    triple a c x u v ∈ law h ↔ v-r*u ∈ I := valid_triple h x u v

end
end HTGeometry.ConstraintRelativity.ThreeBranches
