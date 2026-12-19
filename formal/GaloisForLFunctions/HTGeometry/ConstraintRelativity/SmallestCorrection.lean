import GaloisForLFunctions.HTGeometry.ConstraintRelativity.OneGenerator

/-!
# The smallest possible correction ideal

Every multiple of the product of the two incident contacts occurs as
an independent last-coordinate change. The smallest correction ideal
allows exactly these changes. The possible slopes of generators
satisfy two divisibilities in the ground ring itself.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

def least (a c : R) : Ideal R where
  carrier := {v | a*c*a ∣ a*c*v}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change a*c*a ∣ a*c*(u+v)
    rw [mul_add]
    exact dvd_add hu hv
  smul_mem' := by
    intro u v hv
    change a*c*a ∣ a*c*(u*v)
    rw [mul_comm u,← mul_assoc]
    exact dvd_mul_of_dvd_left hv _

theorem mem_least (a c v : R) : v ∈ least a c ↔ a*c*a ∣ a*c*v := Iff.rfl

theorem least_le (h : Valid a c I r) : least a c ≤ I := by
  intro v hv
  obtain ⟨w,hw⟩ := (mem_least a c _).mp hv
  have hm := h.2.1 (v-a*w) (by rw [mul_sub,← mul_assoc,← hw,sub_self])
  exact (I.sub_mem_iff_left (I.mul_mem_right _ h.1)).mp hm

def GeneratesPairs (a c s : R) := a*c*s ∣ a*c ∧ a*(1+c*s) ∣ a

theorem valid_least (h : GeneratesPairs a c s) : Valid a c (least a c) s := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  have hz : ∀ v, a*c*v = 0 → v ∈ least a c := by
    intro t ht
    rw [mem_least,ht]
    exact dvd_zero _
  refine ⟨dvd_refl _,hz,⟨u,hz _ ?_⟩,⟨v,hz _ ?_⟩⟩
  · rw [mul_sub,mul_one,← mul_assoc,← hu,sub_self]
  rw [mul_right_comm,mul_sub,mul_one,← mul_assoc,← hv,sub_self,zero_mul]

theorem generates_iff :
    Pairs a c (generated (triple a c 0 1 s)) ↔ GeneratesPairs a c s := by
  have d₁ : triple a c 0 1 s 1-triple a c 0 1 s 0 = a := by simp
  have d₂ : triple a c 0 1 s 2-triple a c 0 1 s 1 = a*c*s := by simp
  have d₃ : triple a c 0 1 s 2-triple a c 0 1 s 0 = a*(1+c*s) := by simp; ring
  unfold Pairs
  simp only [projection_generated,d₁,d₂,d₃]
  constructor
  · rintro ⟨_,h,k⟩
    exact ⟨by simpa only [sub_zero] using (h 0 (a*c)).mpr (by rw [sub_zero]),
      by simpa only [sub_zero] using (k 0 a).mpr (by rw [sub_zero])⟩
  · rintro ⟨h,k⟩
    exact ⟨fun _ _ => True.intro,
      fun _ _ => ⟨dvd_trans (dvd_mul_right _ _),dvd_trans h⟩,
      fun _ _ => ⟨dvd_trans (dvd_mul_right _ _),dvd_trans k⟩⟩

theorem least_domain [IsDomain R] (h : a*c ≠ 0) : least a c = Ideal.span {a} := by
  ext v
  rw [mem_least,Ideal.mem_span_singleton]
  exact ⟨fun ⟨q,hq⟩ => ⟨q,mul_left_cancel₀ h (by rw [← mul_assoc,hq])⟩,
    fun ⟨q,hq⟩ => ⟨q,by rw [hq,← mul_assoc]⟩⟩

end
end HTGeometry.ConstraintRelativity.ThreeBranches
