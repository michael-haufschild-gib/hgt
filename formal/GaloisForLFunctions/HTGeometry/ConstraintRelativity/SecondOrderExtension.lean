import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExtension
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SecondOrderMemory

/-!
# The maximal domain of scalar action in a second order algebra

Take any reading which vanishes on the attainable jets and sees the
missing quadratic coefficient. The errors in transforming that reading
by the constant character vanish after every continuation precisely on
jets with a common constant and slope in the orthogonal complement.
Thus the maximal domain is independent of the reading and the coupling.
-/

namespace HTGeometry.ConstraintRelativity.Continuation
open Module
noncomputable section
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- On the largest domain of equivariance, it suffices to kill the
present value to kill every future value. -/
theorem enlarged_scalar (T : ι → End k V) (S : ι → End k k) (f : Dual k V) :
    LinearMap.ker (enlarged T S f) = LinearMap.ker (responses T f) := by
  apply le_antisymm
  · apply stable_ker_maximal (enlarged_stable T S f)
    intro v hv
    exact LinearMap.mem_ker.mpr ((enlarged_zero v).mp (LinearMap.mem_ker.mp hv)).1
  · apply enlarged_maximal (stable_ker T f)
    intro v hv
    exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hv) [])

/-- Subtracting an eigenvector to annul the present reading converts
a commutation test to a vanishing test. -/
theorem errors_at_eigenvector {T : ι → End k V} {c : ι → k} {e : V}
    (he : ∀ a, T a e = c a • e) {f : Dual k V} (hf : f e ≠ 0) (x : V) :
    x ∈ LinearMap.ker (errors T (fun a => LinearMap.mul k k (c a)) f) ↔
      x - (f x / f e) • e ∈ LinearMap.ker (responses T f) := by
  let S := fun a => LinearMap.mul k k (c a)
  have hz : e ∈ LinearMap.ker (errors T S f) := by
    have h (a : k) : errors T S f (a • e) = 0 := by
      funext w i
      induction w generalizing a with
      | nil =>
        change f (T i (a • e)) - c i * f (a • e) = 0
        rw [map_smul,he,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
          smul_eq_mul,mul_left_comm,sub_self]
      | cons j w ih =>
        change errors T S f (T j (a • e)) w i = 0
        rw [map_smul,he,smul_smul]
        exact ih _
    rw [LinearMap.mem_ker]
    simpa only [one_smul] using h 1
  rw [← enlarged_scalar T S f,LinearMap.mem_ker (f := enlarged T S f),enlarged_zero]
  rw [map_sub f,map_smul,smul_eq_mul,div_mul_cancel₀ _ hf,sub_self,
    and_iff_right rfl,map_sub,
    map_smul,LinearMap.mem_ker.mp hz,smul_zero,sub_zero]
  rfl

end
end HTGeometry.ConstraintRelativity.Continuation

namespace HTGeometry.ConstraintRelativity.SecondOrder
open Module Continuation
noncomputable section
variable {k ι : Type*} [Field k] {U : Submodule k (V k ι)} {h β : Dual k (V k ι)}

/-- The common constant as a scalar action. -/
def character (U : Submodule k (V k ι)) (h β : Dual k (V k ι)) (i : ι) (a : jets U h β) :=
  LinearMap.mul k k (a.val.1 i)

theorem spike_eigenvector (i : ι) (a : jets U h β) (d : V k ι) :
    multiply U h β a (spike d) = a.val.1 i • spike d := by
  obtain ⟨c,hc⟩ := a.property.1
  simp [multiply,times,spike,hc]

/-- Domain of scalar action for any reading of the missing coefficient.
The second-order coupling and the choice of scalar reading both disappear. -/
theorem error_kernel [DecidableEq ι] (p : Parameters U h β)
    {d : V k ι} (hd : h d = 1) {f : Dual k (Jet k ι)}
    (hf : jets U h β ≤ LinearMap.ker f) (hn : f (spike d) ≠ 0) (i : ι) :
    LinearMap.ker (errors (multiply U h β) (character U h β i) f) =
      jets (orthogonal U h) 0 0 := by
  apply SetLike.ext
  intro x
  change x ∈ LinearMap.ker (errors (multiply U h β)
    (fun a : jets U h β => LinearMap.mul k k (a.val.1 i)) f) ↔
      (∃ c : k, x.1 = c • (1 : V k ι)) ∧ x.2.1 ∈ orthogonal U h ∧ (0 : k) = 0
  rw [errors_at_eigenvector (fun a => spike_eigenvector i a d) hn,hidden_iff p hd hf hn]
  rw [map_sub f,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  simp only [spike, Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_zero,sub_zero]

end
end HTGeometry.ConstraintRelativity.SecondOrder
