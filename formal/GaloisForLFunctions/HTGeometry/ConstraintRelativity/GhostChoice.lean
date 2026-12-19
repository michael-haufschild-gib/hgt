import GaloisForLFunctions.HTGeometry.ConstraintRelativity.IntegerPlane
import GaloisForLFunctions.AbsoluteGeometryOfSpecZ.TheGraphsAreGluedAlongTheirContacts

/-!
# The law on three Frobenius graphs

Fix the pair images of the restrictions to 1, p and p². There are
p possible unital integer orders. The transfer of the unit through
Vₚ selects exactly the actual ghost image from these alternatives.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open GaloisForLFunctions.AbsoluteGeometryOfSpecZ

variable {p : ℕ+} {D : Subalgebra ℤ (Fin 3 → ℤ)}

def indices (p : ℕ+) : Fin 3 → ℕ+ := ![1,p,p^2]

def ghostMap (p : ℕ+) : ghostRing →ₐ[ℤ] (Fin 3 → ℤ) :=
  (RingHom.pi (fun i => ghostComponent (indices p i))).toIntAlgHom

theorem ghost_value (p : ℕ+) (b : ghostRing) (i : Fin 3) :
    ghostMap p b i = ghostComponent (indices p i) b := rfl

theorem ghost_projected (p : ℕ+) (i j : Fin 3) (x y : ℤ) :
    projected (ghostMap p).range i j x y ↔
      x-y ∈ graphIdeal (indices p i) (indices p j) := by
  rw [← exists_ghostComponent_eq_iff]
  constructor
  · rintro ⟨_,⟨b,rfl⟩,hi,hj⟩
    exact ⟨b,hi,hj⟩
  rintro ⟨b,hi,hj⟩
  exact ⟨_,⟨b,rfl⟩,hi,hj⟩

theorem ghost_pairs (hp : p.Prime) :
    Pairs ((p : ℕ) : ℤ) (p : ℕ) (ghostMap p).range := by
  have h₁ := graphIdeal_one_prime_pow hp (k := 1) one_ne_zero
  rw [pow_one] at h₁
  have h₂ := graphIdeal_mul_prime_pow p hp (j := 1) one_ne_zero
  have hf : (p : ℕ).factorization (p : ℕ) = 1 := Nat.Prime.factorization_self hp
  rw [hf,pow_one,← pow_two,show (1:ℕ)+1=2 from rfl,pow_two ((p : ℕ) : ℤ)] at h₂
  have h₃ := graphIdeal_one_prime_pow hp (k := 2) two_ne_zero
  have neg (x y d : ℤ) : d ∣ x-y ↔ d ∣ y-x := by
    rw [← neg_sub,dvd_neg]
  refine ⟨fun x y => ?_,fun x y => ?_,fun x y => ?_⟩
  · rw [ghost_projected,show indices p 0 = 1 from rfl,show indices p 1 = p from rfl,
      h₁,Ideal.mem_span_singleton,neg]
  · rw [ghost_projected,show indices p 1 = p from rfl,show indices p 2 = p^2 from rfl,
      h₂,Ideal.mem_span_singleton,neg]
  rw [ghost_projected,show indices p 0 = 1 from rfl,show indices p 2 = p^2 from rfl,
    h₃,Ideal.mem_span_singleton,neg]

theorem ghost_transfer (hp : p.Prime) :
    ghostMap p (verschiebung p 1) = triple ((p : ℕ) : ℤ) (p : ℕ) 0 1 0 := by
  have hn : ¬(p : ℕ) ∣ 1 := Nat.Prime.not_dvd_one hp
  change ghostMap p (orbit p) = _
  apply ext3 <;> simp only [ghost_value,ghostComponent_apply,orbit_apply,indices,first,middle,
    last,mul_one,mul_zero,add_zero,zero_add]
  · exact if_neg hn
  · exact if_pos (dvd_refl _)
  · change (if (p : ℕ) ∣ ((p^2 : ℕ+) : ℕ) then ((p : ℕ) : ℤ) else 0) = ((p : ℕ) : ℤ)
    rw [PNat.pow_coe,pow_two,if_pos (dvd_mul_right _ _)]

theorem actual_ghost (hp : p.Prime) :
    (ghostMap p).range = law (valid_top ((p : ℕ) : ℤ) (p : ℕ) 0) :=
  (test_maximal (ghost_pairs hp)).mpr ⟨_,ghost_transfer hp⟩

theorem transfer_selects (hp : p.Prime) (h : Pairs ((p : ℕ) : ℤ) (p : ℕ) D) :
    D = (ghostMap p).range ↔ ghostMap p (verschiebung p 1) ∈ D := by
  rw [actual_ghost hp,ghost_transfer hp,test_maximal h]

theorem ghost_not_monogenic (hp : p.Prime) : ¬ Monogenic (ghostMap p).range := by
  intro h
  have e := (monogenic_prime (show (p : ℕ).Prime from hp) (ghost_pairs hp)).mp h
  have hm : triple ((p : ℕ) : ℤ) (p : ℕ) 0 1 0 ∈ (ghostMap p).range :=
    ⟨_,ghost_transfer hp⟩
  rw [e.2,e.1] at hm
  exact transfer_outside hm

end
end HTGeometry.ConstraintRelativity.ThreeBranches
