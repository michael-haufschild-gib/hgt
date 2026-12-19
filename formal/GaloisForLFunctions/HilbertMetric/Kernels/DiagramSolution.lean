import GaloisForLFunctions.HilbertMetric.Kernels.IncomingFamilies

/-!
# Reconstructing the frames from a diagram

Complementing the incoming families produces an absolute frame at
each label with the given relative matrices. For every realization,
the image of each incoming family in its own frame recovers the sum
of all realized families delayed by the common precision.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]
namespace Diagram

variable {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι}

/-- Absolute frames satisfying the prescribed changes of basis. -/
def Carries (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (Y : κ → PolyMatrix ι ι) :=
  ∀ i j, Y i * S i j = (X:ℝ[X])^(d i j) • Y j

def solution (N : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (i : κ) :=
  complementFamily N (incoming N d S i)

theorem solution_depth (N : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (i : κ) :
    Depth N (solution N d S i) := complement_depth _ _

theorem carries (h : Diagram N d S) :
    Carries d S (fun i => frame N (solution N d S i)) := by
  intro i j
  apply (based_frame N (incoming N d S i)).cancel
  dsimp only [solution]
  rw [frame_complement,frame_complement,← Matrix.mul_assoc,frame_complete,
    smul_mul_assoc,one_mul,mul_smul_comm,← smul_mul_assoc,← h.interlace,Matrix.mul_assoc,
    frame_complete,mul_smul_comm,mul_one]

variable {Y : κ → PolyMatrix ι ι}

theorem Carries.align (c : Carries d S Y) (h : Diagram N d S) (i j : κ) :
    Y i * ((X:ℝ[X])^(N-d i j) • S i j) =
      ((X:ℝ[X])^N • (1:PolyMatrix ι ι)) * Y j := by
  rw [mul_smul_comm,c i j,← mul_smul,← pow_add,Nat.sub_add_cancel (h.bound i j),
    smul_mul_assoc,one_mul]

theorem Carries.sum (c : Carries d S Y) (h : Diagram N d S) (i : κ) :
    send (Y i) (incoming N d S i) =
      send ((X:ℝ[X])^N • (1:PolyMatrix ι ι)) (⨆ j, columns (Y j)) := by
  rw [incoming,send_iSup,send_iSup]
  exact iSup_congr fun j => by rw [send_columns,send_columns,c.align h]

theorem shift_injective (n : ℕ) :
    Function.Injective (send ((X:ℝ[X])^n • (1:PolyMatrix ι ι))) := by
  have sub {L H : Family ι}
      (he : send ((X:ℝ[X])^n • (1:PolyMatrix ι ι)) L =
        send ((X:ℝ[X])^n • (1:PolyMatrix ι ι)) H) : L ≤ H := by
    intro x hx
    have hm : (X:ℝ[X])^n • x ∈ send ((X:ℝ[X])^n • (1:PolyMatrix ι ι)) H := by
      rw [← he,in_send]
      exact ⟨x,hx,by rw [smul_mulVec,one_mulVec]⟩
    obtain ⟨y,hy,e⟩ := (in_send _ _ _).mp hm
    rw [smul_mulVec,one_mulVec] at e
    have hyx : y = x := funext fun i =>
      mul_left_cancel₀ (pow_ne_zero n X_ne_zero) (congrFun e i)
    exact hyx ▸ hy
  exact fun _ _ he => le_antisymm (sub he) (sub he.symm)

theorem spans [Nonempty κ] (h : Diagram N d S) :
    (⨆ j, solution N d S j) = ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have e := h.carries.sum h i
  simp only [frame_columns (solution_depth _ _ _ _)] at e
  apply shift_injective N
  rw [← e,← frame_columns (h.depth i),send_columns,solution,frame_complement,
    complete_frame,columns]

end Diagram

end
end HilbertMetric.PolynomialFrame
