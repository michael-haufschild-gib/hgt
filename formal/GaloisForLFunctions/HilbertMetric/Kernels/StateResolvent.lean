import GaloisForLFunctions.HilbertMetric.Kernels.FramePulse

/-!
# Resolvents and one new measurement

The state response at a real control solves (1 − tT)x = Ba.
Subtracting two such equations replaces measurements at distinct
controls by a single ordinary time step, with an invertible change
of state coordinates.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def cancelAt (h : Depth N L) (t : ℝ) : End ℝ (State L) :=
  LinearMap.id - t • advance h

theorem cancel_value (h : Depth N L) (t : ℝ) (x : State L) :
    cancelAt h t x = x - t • advance h x := rfl

theorem cancel_injective (h : Depth N L) (t : ℝ) : Function.Injective (cancelAt h t) := by
  intro x y he
  have hz : cancelAt h t (x-y) = 0 := by rw [map_sub,he,sub_self]
  rw [cancel_value,sub_eq_zero] at hz
  have step (n : ℕ) : x-y = t^n • (advance h ^ n) (x-y) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul];rfl
    | succ n ih =>
      calc
        _ = t • advance h (x-y) := hz
        _ = t • advance h (t^n • (advance h ^ n) (x-y)) := by
          exact congrArg (fun z => t • advance h z) ih
        _ = _ := by rw [map_smul,← mul_smul,pow_succ',pow_succ'];rfl
  have hN := step N
  rw [nilpotent,LinearMap.zero_apply,smul_zero] at hN
  exact sub_eq_zero.mp hN

theorem cancel_response (h : Depth N L) (t : ℝ) (a : ι → ℝ) :
    cancelAt h t (response h t a) = input L a := by
  have he : L.mkQ (pulse N t a) = L.mkQ (enter (t • pulse N t a) a) :=
    (Submodule.Quotient.eq L).mpr (fixed_response h t a)
  rw [enter,smul_comm (X:ℝ[X]),map_add,map_smul] at he
  rw [cancel_value,response,advance_mk,input_mk,he,add_sub_cancel_left]

theorem cancel_other (h : Depth N L) (s t : ℝ) (a : ι → ℝ) :
    cancelAt h t (response h s a) =
      input L a + (s-t) • advance h (response h s a) := by
  rw [← cancel_response h s a,cancel_value,cancel_value,sub_smul,← add_sub_assoc,sub_add_cancel]

/-- States which can be filled with n successive input letters. -/
def reach (h : Depth N L) : ℕ → Submodule ℝ (State L)
  | 0 => ⊥
  | n+1 => LinearMap.range (input L) ⊔ (reach h n).map (advance h)

theorem grow (h : Depth N L) (n : ℕ) : reach h n ≤ reach h (n+1) := by
  induction n with
  | zero => rw [reach];exact bot_le
  | succ n ih =>
    change LinearMap.range (input L) ⊔ (reach h n).map (advance h) ≤
      LinearMap.range (input L) ⊔ (reach h (n+1)).map (advance h)
    exact sup_le_sup le_rfl (Submodule.map_mono ih)

/-- States seen by all the input letters at controls in S. -/
def seen (h : Depth N L) (S : Finset ℝ) : Submodule ℝ (State L) :=
  Submodule.span ℝ {x | ∃ t ∈ S, ∃ a, response h t a = x}

theorem seen_le (h : Depth N L) (S : Finset ℝ) (P : Submodule ℝ (State L)) :
    seen h S ≤ P ↔ ∀ t ∈ S, ∀ a, response h t a ∈ P := by
  rw [seen,Submodule.span_le]
  exact ⟨fun e t ht a => e ⟨t,ht,a,rfl⟩,fun e _ ⟨t,ht,a,hx⟩ => hx ▸ e t ht a⟩

theorem visible (h : Depth N L) {S : Finset ℝ} {t : ℝ} (ht : t ∈ S) (a : ι → ℝ) :
    response h t a ∈ seen h S := Submodule.subset_span ⟨t,ht,a,rfl⟩

end Memory

end
end HilbertMetric.PolynomialFrame
