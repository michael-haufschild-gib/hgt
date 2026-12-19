import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThreeValueInterpolation

/-!
# A single generator at finite precision

At precision given by the product of the last two contacts,
polynomials in an attainable generator become affine in that
generator. Testing an attainable slope and the independent
last-coordinate changes forces the smallest correction ideal.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

def Approximates (A : Subalgebra R (Fin 3 → R)) (z : Fin 3 → R) (d : R) :=
  ∀ x ∈ A, ∃ y ∈ generated z, ∀ i, d ∣ x i-y i

theorem div_diff {x y : Fin 3 → R} {d : R} (h : ∀ i, d ∣ x i-y i) (i j : Fin 3) :
    d ∣ x j-x i-(y j-y i) := by
  rw [sub_sub_sub_comm]
  exact dvd_sub (h j) (h i)

theorem affine_residue {z x : Fin 3 → R} (h : Pairs a c A) (hz : z ∈ A)
    (g : Approximates A z (a*c*a)) (hx : x ∈ A) :
    ∃ t : R, a*c*a ∣ x 1-x 0-t*(z 1-z 0) ∧ a*c*a ∣ x 2-x 1-t*(z 2-z 1) := by
  obtain ⟨y,hy,e⟩ := g x hx
  obtain ⟨t,ht,hu⟩ := split_of_mem hy
  have hs := (h.2.2 _ _).mp ⟨z,hz,rfl,rfl⟩
  have hm := (h.2.1 _ _).mp ⟨z,hz,rfl,rfl⟩
  have hd : a*c*a ∣ (z 2-z 0)*(z 2-z 1) := by
    rw [mul_comm (a*c)]
    exact mul_dvd_mul hs hm
  refine ⟨t,by rw [← ht];exact div_diff e _ _,?_⟩
  convert dvd_add (div_diff e 1 2) (dvd_trans hd hu) using 1
  ring

theorem forces_smallest (h : Valid a c I r) {z : Fin 3 → R} (hz : z ∈ law h)
    (g : Approximates (law h) z (a*c*a)) : I = least a c := by
  refine le_antisymm ?_ (least_le h)
  have he : triple a c 0 1 r ∈ law h :=
    (law_triple h _ _ _).mpr (by rw [mul_one,sub_self];exact I.zero_mem)
  obtain ⟨t,ht,_⟩ := affine_residue (law_pairs h) hz g he
  rw [middle,first,mul_one,zero_add,sub_zero] at ht
  intro v hv
  have hs : triple a c 0 0 v ∈ law h :=
    (law_triple h _ _ _).mpr (by rw [mul_zero,sub_zero];exact hv)
  obtain ⟨s,hu,hv'⟩ := affine_residue (law_pairs h) hz g hs
  rw [middle,first,mul_zero,add_zero,sub_zero,zero_sub,dvd_neg] at hu
  rw [last,middle,add_sub_cancel_left] at hv'
  have hd : a*c*a ∣ a*s := by
    convert dvd_add (dvd_mul_of_dvd_left ht s) (dvd_mul_of_dvd_left hu t) using 1
    ring
  obtain ⟨b,hb⟩ := ((law_pairs h).2.1 _ _).mp ⟨z,hz,rfl,rfl⟩
  rw [hb] at hv'
  rw [mem_least]
  convert dvd_add hv' (dvd_mul_of_dvd_left hd (c*b)) using 1
  ring

end
end HTGeometry.ConstraintRelativity.ThreeBranches
