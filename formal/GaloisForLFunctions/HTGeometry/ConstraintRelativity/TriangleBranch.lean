import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ResidueParameter
import GaloisForLFunctions.HilbertMetric.Kernels.TriangleSignal

/-!
# The same classification for the moving triangle

The slope in the three-branch law is 1 + rX modulo X². The coefficient
r equals the shape parameter recovered from the measured lengths.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

open Polynomial HilbertMetric.PolynomialFrame

def tilt (r : ℝ) : ℝ[X] := 1 + C r * X

theorem tilt_valid (r : ℝ) :
    Valid (X^2 : ℝ[X]) 1 (Ideal.span {X^2}) (tilt r) := by
  have hn : (X^2 : ℝ[X]) * 1 ≠ 0 := by simp
  refine ⟨Ideal.subset_span (Set.mem_singleton _),separated_domain hn,?_,?_⟩
  · refine ⟨1-C r*X,Ideal.mem_span_singleton.mpr ⟨C r^2,?_⟩⟩
    unfold tilt
    ring
  · let d : ℝ[X] := C (1/2)
    have hd : 2*d=1 := by
      rw [← show C (2:ℝ) = 2 from map_ofNat _ _,show d = C (1/2:ℝ) from rfl,← map_mul]
      norm_num
    refine ⟨d-C r*X*d^2,Ideal.mem_span_singleton.mpr ⟨C r^2*d^2,?_⟩⟩
    unfold tilt
    calc
      _ = X^2*(C r^2*d^2)+(1-2*d)*(1-C r*X*d) := by ring
      _ = _ := by rw [hd,sub_self,zero_mul,add_zero]

theorem tilt_law (r : ℝ) (z : VectorPolys Triangle.Label) :
    z ∈ law (tilt_valid r) ↔ z ∈ liftLaw (Triangle.system r) := by
  rw [law_mem,lifted,Triangle.member_iff]
  constructor
  · rintro ⟨x,u,v,rfl,hv⟩
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hv
    have e := sub_eq_iff_eq_add.mp hw
    refine ⟨⟨u,by rw [middle,first,add_sub_cancel_left]⟩,w,?_⟩
    rw [Triangle.error,last,first,middle,e,tilt]
    ring
  · rintro ⟨⟨u,hu⟩,⟨w,hw⟩⟩
    refine ⟨z 0,u,tilt r*u+X^2*w,ext3 rfl ?_ ?_,?_⟩
    · rw [middle,← hu,add_sub_cancel]
    · rw [last,tilt]
      rw [Triangle.error,hu] at hw
      rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hw)]
      ring
    rw [add_sub_cancel_left,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

theorem tilt_seen (r t : ℝ) (ht : 0 < t) (hu : t < 1) :
    tilt (Triangle.decode (distanceSq (Triangle.shape r) t)).2 = tilt r := by
  rw [Triangle.identify _ ht hu]

end
end HTGeometry.ConstraintRelativity.ThreeBranches
