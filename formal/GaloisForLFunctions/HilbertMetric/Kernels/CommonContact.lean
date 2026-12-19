import GaloisForLFunctions.HilbertMetric.Kernels.ContactInterval
import GaloisForLFunctions.HilbertMetric.Kernels.ConstantDirections

/-!
# A common factor making the families into laws

The family of common readings plus corrections in X^m L has the
constant direction as each of its first m planes. If L contains the
unit the remaining family is exactly L. Thus this operation prefixes
the same normalized frame to every unital family. Taking m equal to
the original precision also makes every output closed under product.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Contact

variable {L : Family ι}

/-- The common polynomial is free. No coordinates are added. -/
def pad (m : ℕ) (L : Family ι) := cover LinearMap.id m L

theorem pad_zero (h : Depth N L) (hu : (1:VectorPolys ι) ∈ L) : pad 0 L = L := by
  apply le_antisymm
  · rintro _ ⟨p,x,hx,rfl⟩
    rw [pow_zero,one_smul]
    apply L.add_mem _ hx
    rw [show common p = p • (1:VectorPolys ι) from funext fun _ => (mul_one p).symm]
    exact h.1 _ _ hu
  intro x hx
  simpa only [pow_zero,one_smul,pad] using
    (includes_change (ρ := LinearMap.id) (L := L) (x := x) hx 0)

theorem pad_value (m : ℕ) (L : Family ι) (u : ι → ℝ) :
    u ∈ value (pad (m+1) L) ↔ ∃ a : ℝ, u = fun _ => a := by
  constructor
  · rintro ⟨_,⟨f,y,_,rfl⟩,rfl⟩
    refine ⟨eval 0 f,funext fun i => ?_⟩
    change eval 0 (f+X^(m+1)*y i) = _
    simp
  · rintro ⟨a,rfl⟩
    exact ⟨_,includes_base _ _ _ (C a),funext fun _ => eval_C⟩

theorem pad_constants (m : ℕ) (L : Family ι) : HasConstants (pad (m+1) L) := by
  intro u hu
  obtain ⟨a,rfl⟩ := (pad_value _ _ _).mp hu
  exact includes_base _ _ _ (C a)

theorem pad_depth (h : Depth N L) (m : ℕ) : Depth (N+m) (pad m L) := by
  constructor
  · rintro a _ ⟨p,x,hx,rfl⟩
    refine ⟨a*p,a • x,h.1 a _ hx,?_⟩
    rw [smul_add,smul_comm a]
    rfl
  · intro x
    rw [add_comm,pow_add,mul_smul]
    exact includes_change (ρ := LinearMap.id) (L := L) (x := (X:ℝ[X])^N • x) (h.2 x) _

variable [Nonempty ι] [Fintype ι] [DecidableEq ι]

theorem peel_pad (h : Depth N L) (m : ℕ) : peel (pad (m+1) L) = pad m L := by
  apply Submodule.ext
  intro x
  rw [pure_shift (pad_depth h _) (pad_constants _ _)]
  constructor
  · rintro ⟨p,y,hy,he⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hd : X ∣ p := by
      apply X_dvd_iff.mpr
      rw [coeff_zero_eq_eval_zero]
      have ht := congrArg (eval 0) (congrFun he i)
      simpa [Pi.smul_apply,smul_eq_mul,common] using ht.symm
    obtain ⟨p,rfl⟩ := hd
    refine ⟨p,y,hy,cancel_X ?_⟩
    rw [he,smul_add,← mul_smul,pow_succ']
    rfl
  · rintro ⟨p,y,hy,rfl⟩
    refine ⟨X*p,y,hy,?_⟩
    rw [smul_add,← mul_smul,pow_succ']
    rfl

theorem pad_frame (h : Depth N L) (hu : (1:VectorPolys ι) ∈ L) (m : ℕ) :
    frame (N+m) (pad m L) = frame m (pad m (⊤:Family ι)) * frame N L := by
  have ht : Depth 0 (⊤ : Family ι) := ⟨fun _ _ _ => trivial,fun _ => trivial⟩
  induction m with
  | zero => rw [pad_zero h hu,Nat.add_zero,frame,one_mul]
  | succ m ih =>
    have e : value (pad (m+1) L) = value (pad (m+1) (⊤:Family ι)) :=
      Submodule.ext fun u => (pad_value _ _ u).trans (pad_value _ _ u).symm
    rw [Nat.add_succ,frame,frame,peel_pad h,peel_pad ht,ih,e,Matrix.mul_assoc]

end Contact

end
end HilbertMetric.PolynomialFrame
