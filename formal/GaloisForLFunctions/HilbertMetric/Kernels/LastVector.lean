import GaloisForLFunctions.HilbertMetric.Kernels.SiteInputs
import GaloisForLFunctions.HTGeometry.RationalRankHyperplaneAvoidance

/-!
# One functional meeting every nonzero last vector

A finite set of input strings admits a common scalar measurement
nonzero on all the last surviving vectors. In each individual string
any nonzero vector can be advanced to a multiple of the last vector.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def last (L : Family ι) (b : VectorPolys ι) :=
  L.mkQ ((X:ℝ[X])^(lateness L b-1) • b)

theorem last_ne (h : Depth N L) (b : VectorPolys ι) (hb : 0 < lateness L b) :
    last L b ≠ 0 := by
  rw [last,Ne,← LinearMap.mem_ker,Submodule.ker_mkQ,← lateness_iff h]
  omega

theorem last_multiple (h : Depth N L) (b : VectorPolys ι) (p : ℝ[X]) :
    L.mkQ (p • ((X:ℝ[X])^(lateness L b-1) • b)) = p.coeff 0 • last L b := by
  by_cases he : lateness L b = 0
  · have hb := (lateness_zero h b).mp he
    have hz : L.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hb
    have hp : L.mkQ (p • b) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (h.1 _ _ hb)
    rw [last,he,Nat.zero_sub,pow_zero,one_smul,hz,hp,smul_zero]
  have hd : (X:ℝ[X]) ∣ p-C (p.coeff 0) := by rw [X_dvd_iff,coeff_sub,coeff_C_zero,sub_self]
  obtain ⟨q,hq⟩ := hd
  have e : C (p.coeff 0) • ((X:ℝ[X])^(lateness L b-1) • b) =
      p.coeff 0 • ((X:ℝ[X])^(lateness L b-1) • b) :=
    funext fun _ => (Polynomial.smul_eq_C_mul _).symm
  rw [last,← map_smul L.mkQ (p.coeff 0),← e]
  apply (Submodule.Quotient.eq L).mpr
  rw [← sub_smul,hq,mul_comm X,← mul_smul,mul_assoc,← pow_succ',
    Nat.sub_add_cancel (Nat.pos_of_ne_zero he),mul_smul]
  exact h.1 q _ (at_lateness h b)

theorem detect_string (h : Depth N L) (b : VectorPolys ι) (p : ℝ[X])
    {z : Dual ℝ (State L)} (hz : 0 < lateness L b → z (last L b) ≠ 0)
    (he : ∀ q : ℝ[X], z (L.mkQ (q • (p • b))) = 0) : p • b ∈ L := by
  have hd (d : ℕ) (hu : d ≤ lateness L b) : (X:ℝ[X])^d ∣ p := by
    induction d with
    | zero => rw [pow_zero];exact one_dvd _
    | succ d ih =>
      obtain ⟨u,hp⟩ := ih (Nat.le_of_succ_le hu)
      have hb : d ≤ lateness L b-1 := by omega
      have ha := he (X^(lateness L b-1-d))
      rw [hp,mul_comm _ u,mul_smul,smul_comm _ u,← mul_smul _ _ b,← pow_add,
        Nat.sub_add_cancel hb,last_multiple h,map_smul,smul_eq_mul] at ha
      have hn : (X:ℝ[X]) ∣ u := X_dvd_iff.mpr ((mul_eq_zero.mp ha).resolve_right (hz (by omega)))
      rw [hp,pow_succ]
      exact mul_dvd_mul_left _ hn
  exact (lateness_dvd h b p).mpr (hd _ le_rfl)

variable [DecidableEq ι] [Fintype ι]

def HitsEnds (L : Family ι) (z : Dual ℝ (State L)) :=
  ∀ i, 0 < lateness L (mark i) → z (last L (mark i)) ≠ 0

theorem choose_sensor (h : Depth N L) : ∃ z, HitsEnds L z := by
  let S := Finset.univ.filter (fun i => 0 < lateness L (mark i))
  let c := fun i => scalar h (last L (mark i))
  have hc (i) (hi : i ∈ S) : c i ≠ 0 := by
    intro he
    exact last_ne h _ (Finset.mem_filter.mp hi).2
      ((scalar_definite h _).mp (LinearMap.congr_fun he _))
  obtain ⟨x,hx⟩ := GaloisForLFunctions.HTGeometry.exists_forall_mem_apply_ne_zero c S hc
  refine ⟨scalar h x,fun i hi => ?_⟩
  rw [scalar_symm]
  exact hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
end Memory

end
end HilbertMetric.PolynomialFrame
