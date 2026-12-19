import GaloisForLFunctions.HTGeometry.UniformObservations.PhaseDegree
import Mathlib.Analysis.Analytic.CPolynomialDef

/-!
# Bilinear polarization from analyticity at the origin

Restrict the Taylor expansion to the line through any vector.
The second coefficient is its value under a homogeneous analytic
map of degree two. The second multilinear coefficient at the
origin therefore works on the whole space, even in infinite dimension.
-/

open Finset Complex
open scoped ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def second (v : V) : FormalMultilinearSeries ℂ ℂ V := fun n =>
  if n = 2 then ContinuousMultilinearMap.mkPiRing ℂ (Fin n) v else 0

private theorem taylor (v : V) : HasFPowerSeriesAt (fun c : ℂ => c^2 • v) (second v) 0 := by
  apply HasFiniteFPowerSeriesAt.hasFPowerSeriesAt (n := 3)
  refine ⟨1,HasFiniteFPowerSeriesOnBall.mk' (fun n e => ?_) zero_lt_one ?_⟩
  · exact if_neg (by omega)
  intro c _
  simp [sum_range_succ,second,ContinuousMultilinearMap.mkPiRing_apply]

theorem coefficient {f : V → V} {p : FormalMultilinearSeries ℂ V V}
    (h : HasFPowerSeriesAt f p 0) (d : ∀ (c : ℂ) x, f (c • x) = c^2 • f x) (x : V) :
    p 2 (fun _ => x) = f x := by
  let u := ContinuousLinearMap.toSpanSingleton ℂ x
  have q : HasFPowerSeriesAt f p (u 0) := by rw [map_zero]; exact h
  have e : f ∘ u = fun c : ℂ => c^2 • f x := funext fun c => d c x
  have k := q.compContinuousLinearMap
  rw [e] at k
  have v := k.eq_formalMultilinearSeries (taylor (f x))
  have s := congrArg (fun w : FormalMultilinearSeries ℂ ℂ V => w 2 (fun _ => 1)) v
  simpa only [FormalMultilinearSeries.compContinuousLinearMap_apply,Function.comp_def,u,
    ContinuousLinearMap.toSpanSingleton_apply,one_smul,second,if_true,
    ContinuousMultilinearMap.mkPiRing_apply,prod_const_one] using s

/-- One continuous bilinear map represents every value. Its symmetric
part is canonical even if the chosen Taylor coefficients are not. -/
theorem bilinear {f : V → V} (h : AnalyticAt ℂ f 0)
    (d : ∀ (c : ℂ) x, f (c • x) = c^2 • f x) :
    ∃ B : V →L[ℂ] V →L[ℂ] V, ∀ x, f x = B x x := by
  obtain ⟨p,t⟩ := h
  let A := (continuousMultilinearCurryFin1 ℂ V V).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨A.comp (p 2).curryLeft,fun x => ?_⟩
  change f x = continuousMultilinearCurryFin1 ℂ V V ((p 2).curryLeft x) x
  rw [continuousMultilinearCurryFin1_apply,ContinuousMultilinearMap.curryLeft_apply,
    ← coefficient t d x]
  apply congrArg (p 2)
  have tail : Fin.snoc (0 : Fin 0 → V) x = Fin.tail (fun _ : Fin 2 => x) := by
    funext i
    have e : i = Fin.last 0 := by
      apply Fin.ext
      rw [Fin.val_last]
      omega
    rw [e,Fin.snoc_last]
    exact rfl
  rw [tail]
  exact (Fin.cons_self_tail (fun _ : Fin 2 => x)).symm

namespace Response

variable {q : V → V → V} (h : Response q)
include h

/-- The input-independent contribution is the entire complex linear
part of the probe. -/
theorem reduced : Response (fun x y => q x y - q 0 y) := by
  refine ⟨fun y => (h.input y).sub (analyticOnNhd_const (v := q 0 y)),?_,?_⟩
  · intro x y z
    rw [h.probe,h.probe]
    abel
  intro u p x y
  rw [h.rotate u p,h.at_zero,smul_sub]

theorem decomposes (y : V) : ∃ B : V →L[ℂ] V →L[ℂ] V,
    ∀ x, q x y - q 0 y = B x x :=
  bilinear (h.reduced.input y _ (Set.mem_univ 0)) (fun c x => h.difference c x y)

theorem adjoint (c : ℂ) (x y : V) :
    q x (c • y) - q 0 (c • y) = conj c • (q x y - q 0 y) :=
  h.reduced.conjugates (fun _ => sub_self _) c x y

end Response

#print axioms coefficient
#print axioms bilinear
#print axioms Response.decomposes
#print axioms Response.adjoint

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Phase
