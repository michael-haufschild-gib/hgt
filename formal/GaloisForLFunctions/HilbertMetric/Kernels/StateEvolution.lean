import GaloisForLFunctions.HilbertMetric.Kernels.HistoryOutput

/-!
# Evolution on the quotient by attainable readings

Each polynomial history gives one state. Appending the latest letter
acts by a nilpotent endomorphism plus the input. Observations depend
only on the state and on that latest letter.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def advance (h : Depth N L) : End ℝ (State L) :=
  L.mapQ L ((X:ℝ[X]) • (LinearMap.id : End ℝ (VectorPolys ι))) (fun v hv => h.1 X v hv)

def input (L : Family ι) : (ι → ℝ) →ₗ[ℝ] State L := L.mkQ.comp letter

theorem advance_mk (h : Depth N L) (v : VectorPolys ι) :
    advance h (L.mkQ v) = L.mkQ ((X:ℝ[X]) • v) := rfl

theorem advance_pow (h : Depth N L) (v : VectorPolys ι) (n : ℕ) :
    (advance h ^ n) (L.mkQ v) = L.mkQ ((X:ℝ[X])^n • v) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul];rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_smul]
    change advance h ((advance h ^ n) (L.mkQ v)) = _
    rw [ih,advance_mk]

theorem nilpotent (h : Depth N L) : advance h ^ N = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  rw [advance_pow,LinearMap.zero_apply,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact h.2 _

theorem input_mk (L : Family ι) (a : ι → ℝ) : input L a = L.mkQ (letter a) := rfl

variable [Fintype ι] [DecidableEq ι]

def echo (n : ℕ) (L : Family ι) : VectorPolys ι →ₗ[ℝ] (ι → ℝ) where
  toFun v := output n L v 0
  map_add' v w := by simpa only [add_zero] using output_add n L v w 0 0
  map_smul' r v := by simpa only [smul_zero,RingHom.id_apply] using output_smul n L r v 0

def observe (h : Depth N L) : State L →ₗ[ℝ] (ι → ℝ) :=
  L.liftQ (echo N L) (fun _ hv => output_vanish h hv)

def direct (n : ℕ) (L : Family ι) : End ℝ (ι → ℝ) where
  toFun a := output n L 0 a
  map_add' a b := by simpa only [add_zero] using output_add n L 0 0 a b
  map_smul' r a := by simpa only [smul_zero,RingHom.id_apply] using output_smul n L r 0 a

theorem observe_mk (h : Depth N L) (v : VectorPolys ι) (a : ι → ℝ) :
    observe h (L.mkQ v) + direct N L a = output N L v a := by
  change output N L v 0 + output N L 0 a = _
  simpa only [add_zero,zero_add] using (output_add N L v 0 0 a).symm

def tick (h : Depth N L) : End ℝ (State L × (ι → ℝ)) where
  toFun p := (advance h p.1 + input L p.2, observe h p.1 + direct N L p.2)
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;>
      exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add]

theorem tick_mk (h : Depth N L) (v : VectorPolys ι) (a : ι → ℝ) :
    tick h (L.mkQ v,a) = (L.mkQ (enter v a),output N L v a) := by
  apply Prod.ext
  · rw [enter,map_add]
    rfl
  · exact observe_mk h v a

end Memory

end
end HilbertMetric.PolynomialFrame
