import GaloisForLFunctions.HilbertMetric.Kernels.LagMetric

/-!
# Transition matrices and directed triangles

The least shift gives a polynomial transition between any two frames.
These matrices are orthogonal on the unit circle, normalized at one,
and multiply with exactly the power prescribed by triangle excess.
Every transition between unital families is nonzero even at zero.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
open GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit

variable [Fintype ι] [DecidableEq ι] {L H U : Family ι} {m n : ℕ}

/-- Columns express the minimally shifted source in the target basis. -/
def transition (h : Depth N L) (k : Depth n H) : PolyMatrix ι ι :=
  ((absorbs_iff_divides h k _).mp (absorbs_lag h H)).choose

theorem transition_eq (h : Depth N L) (k : Depth n H) :
    frame N L * transition h k = (X:ℝ[X])^(lag L H) • frame n H :=
  ((absorbs_iff_divides h k _).mp (absorbs_lag h H)).choose_spec

theorem transition_unique (h : Depth N L) (k : Depth n H) {S : PolyMatrix ι ι}
    (he : frame N L * S = (X:ℝ[X])^(lag L H) • frame n H) : S = transition h k :=
  cancel_matrix (by rw [frame_det h];exact pow_ne_zero _ X_ne_zero)
    (he.trans (transition_eq h k).symm)

theorem transition_self (h : Depth N L) : transition h h = 1 := by
  symm
  apply transition_unique
  rw [(lag_zero h _).mpr le_rfl,pow_zero,one_smul,mul_one]

theorem transition_one (h : Depth N L) (k : Depth n H) :
    atScale 1 (transition h k) = 1 := by
  have he := congrArg (atScale 1) (transition_eq h k)
  rwa [scale_mul,scale_smul,frame_one,frame_one,one_mul,eval_pow,eval_X,one_pow,one_smul] at he

theorem transition_inner (h : Depth N L) (k : Depth n H) :
    InnerRows (transition h k) := by
  have hp : InnerRows (frame N L * transition h k) := by
    rw [transition_eq]
    exact inner_shift _ (frame_inner _ _) _
  intro z hz
  have hi := mul_eq_one_comm.mp (frame_inner N L z hz)
  have he := hp z hz
  have hh : atDisk z (frame N L * transition h k) =
      atDisk z (frame N L) * atDisk z (transition h k) := Matrix.map_mul
  rw [hh,conjTranspose_mul] at he
  have hr := congrArg (fun M => (atDisk z (frame N L))ᴴ * M * atDisk z (frame N L)) he
  simp only [← Matrix.mul_assoc,hi,one_mul,mul_one] at hr
  rwa [Matrix.mul_assoc,hi,mul_one] at hr

theorem transition_mul (h : Depth N L) (k : Depth n H) (u : Depth m U) :
    transition h k * transition k u =
      (X:ℝ[X])^(lag L H + lag H U - lag L U) • transition h u := by
  apply cancel_matrix (M := frame N L) (by rw [frame_det h]; exact pow_ne_zero _ X_ne_zero)
  rw [← Matrix.mul_assoc,transition_eq,smul_mul_assoc,transition_eq,mul_smul_comm,transition_eq,
    ← mul_smul,← mul_smul,← pow_add,← pow_add,Nat.sub_add_cancel (lag_triangle h k U)]

/-- An additional common factor would contradict minimality. At zero
lag the unit in the source rules out any such factor. -/
theorem transition_ne_zero [Nonempty ι] (h : Depth N L) (k : Depth n H)
    (hu : (1:VectorPolys ι) ∈ H) : atScale 0 (transition h k) ≠ 0 := by
  intro hz
  have he := transition_eq h k
  cases hd : lag L H with
  | zero =>
    rw [hd,pow_zero,one_smul] at he
    obtain ⟨x,hx⟩ := (represents k _).mp hu
    rw [← he] at hx
    have ha := congrArg (readAt 0) hx
    rw [read_mulVec,scale_mul,hz,mul_zero,zero_mulVec] at ha
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact zero_ne_one ((congrFun ha i).trans (eval_one : eval (0:ℝ) 1 = 1))
  | succ m =>
    obtain ⟨S,hs⟩ := divide_X hz
    rw [hs,hd,mul_smul_comm,pow_succ',mul_smul] at he
    have hh : frame N L * S = (X:ℝ[X])^m • frame n H :=
      Matrix.ext fun i j => mul_left_cancel₀ X_ne_zero
        (congrArg (fun M : PolyMatrix ι ι => M i j) he)
    have hb := lag_le ((absorbs_iff_divides h k m).mpr ⟨S,hh⟩)
    omega

theorem transition_product {A : κ → Family ι} (h : ∀ i, Depth N (A i))
    (i j k : κ) (t : ℝ) :
    atScale t (transition (h i) (h j)) * atScale t (transition (h j) (h k)) =
      t^(excess (lags A) i j k) • atScale t (transition (h i) (h k)) := by
  rw [← scale_mul,transition_mul,scale_smul,eval_pow,eval_X]
  rfl

theorem transition_path [Nonempty ι] {A : κ → Family ι} (h : ∀ i, Depth N (A i))
    (i j k : κ) (hu : (1:VectorPolys ι) ∈ A k) :
    atScale 0 (transition (h i) (h j)) * atScale 0 (transition (h j) (h k)) ≠ 0 ↔
      lags A i j + lags A j k = lags A i k := by
  rw [transition_product,excess]
  have ht := (directed_lags h).2 i j k
  by_cases he : lags A i j + lags A j k = lags A i k
  · rw [he,Nat.sub_self,pow_zero,one_smul]
    exact iff_of_true (transition_ne_zero _ _ hu) rfl
  · have hp : lags A i j + lags A j k - lags A i k ≠ 0 := by omega
    rw [zero_pow hp,zero_smul]
    exact iff_of_false (fun h => h rfl) he

end
end HilbertMetric.PolynomialFrame
