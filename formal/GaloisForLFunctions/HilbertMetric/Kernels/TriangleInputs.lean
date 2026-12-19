import GaloisForLFunctions.HilbertMetric.Kernels.TriangleDynamics

/-!
# The three stages of the measured triangle

The new state pair at step three is (y, −r x) from the first input
pair (x,y). Nonzero tilt therefore supplies two directions at once.
At zero tilt, the sixth direction appears one step later.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Memory Bend

def filled (r : ℝ) (n : ℕ) := (reach (depth_four r) n).map (chart r)

theorem filled_size (r : ℝ) (n : ℕ) :
    finrank ℝ (reach (depth_four r) n) = finrank ℝ (filled r n) :=
  (Submodule.equivMapOfInjective (chart r) (chart_bijective r).1 _).finrank_eq

theorem filled_next (r : ℝ) (n : ℕ) (a b c : Duo) :
    (a,b,c) ∈ filled r (n+1) ↔
      ∃ u v : Duo, (b,u,v) ∈ filled r n ∧ (u.2,v.1-r*u.1) = c := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨_,⟨y,rfl⟩,_,⟨x,hx,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add,chart_input,chart_step] at he
    obtain ⟨⟨z,u,v⟩,hz⟩ : ∃ p : Six, chart r x = p := ⟨_,rfl⟩
    rw [hz] at he
    change (pairIn y,0,0)+(0,z,u.2,v.1-r*u.1) = (a,b,c) at he
    simp only [Prod.mk_add_mk,add_zero,zero_add,Prod.mk.injEq] at he
    exact ⟨u,v,⟨x,hx,by rw [hz,he.2.1]⟩,he.2.2⟩
  · rintro ⟨u,v,⟨x,hx,hc⟩,rfl⟩
    refine ⟨_,Submodule.mem_sup.mpr ⟨_,⟨send a,rfl⟩,_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    rw [map_add,chart_input,pair_send,chart_step,hc]
    change (a,0,0)+(0,b,u.2,v.1-r*u.1) = _
    simp only [Prod.mk_add_mk,add_zero,zero_add]

theorem filled_one (r : ℝ) (a b c : Duo) :
    (a,b,c) ∈ filled r 1 ↔ b = 0 ∧ c = 0 := by
  rw [filled_next]
  have he : filled r 0 = ⊥ := by rw [filled,reach,Submodule.map_bot]
  rw [he]
  constructor
  · rintro ⟨u,v,h,hu⟩
    have hg : (b,u,v) = ((0:Duo),(0:Duo),(0:Duo)) := h
    obtain ⟨hb,hk⟩ := Prod.mk.inj hg
    obtain ⟨hu₀,hv₀⟩ := Prod.mk.inj hk
    subst b u v
    exact ⟨rfl,by rw [← hu];simp⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨0,0,Submodule.zero_mem _,by simp⟩

theorem filled_two (r : ℝ) (a b c : Duo) :
    (a,b,c) ∈ filled r 2 ↔ c = 0 := by
  rw [filled_next]
  constructor
  · rintro ⟨u,v,h,hu⟩
    obtain ⟨rfl,rfl⟩ := (filled_one _ _ _ _).mp h
    rw [← hu]
    simp
  · rintro rfl
    exact ⟨0,0,(filled_one _ _ _ _).mpr ⟨rfl,rfl⟩,by simp⟩

theorem filled_three (r : ℝ) (a b c : Duo) :
    (a,b,c) ∈ filled r 3 ↔ r ≠ 0 ∨ c.2 = 0 := by
  rw [filled_next]
  constructor
  · rintro ⟨u,v,h,rfl⟩
    obtain rfl := (filled_two _ _ _ _).mp h
    by_cases hr : r = 0
    · exact Or.inr (by simp [hr])
    exact Or.inl hr
  · rintro (hr|hc)
    · refine ⟨(-c.2/r,c.1),0,(filled_two _ _ _ _).mpr rfl,Prod.ext rfl ?_⟩
      change 0-r*(-c.2/r) = c.2
      rw [mul_div_cancel₀ _ hr,zero_sub,neg_neg]
    refine ⟨(0,c.1),0,(filled_two _ _ _ _).mpr rfl,Prod.ext rfl ?_⟩
    change 0-r*0 = c.2
    rw [mul_zero,sub_zero,hc]

end Triangle

end
end HilbertMetric.PolynomialFrame
