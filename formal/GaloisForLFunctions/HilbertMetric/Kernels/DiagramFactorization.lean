import GaloisForLFunctions.HilbertMetric.Kernels.DiagramSolution

/-!
# All realizations have one common left factor

A polynomial diagram determines its normalized systems exactly up to
one simultaneous normalized left factor. That factor is a basis of
the sum of their column families. Requiring this sum to be the whole
ambient module therefore determines each frame.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {A B U : PolyMatrix ι ι}

theorem Based.cancel_right (a : Based A) (e : B * A = U * A) : B = U := by
  apply scale_ext
  intro t ht
  have eq := congrArg (fun M => atScale t M * (atScale t⁻¹ A)ᵀ) e
  rwa [scale_mul,scale_mul,Matrix.mul_assoc,Matrix.mul_assoc,a.2 t ht,mul_one,mul_one] at eq

namespace Diagram

variable {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι} {Y : κ → PolyMatrix ι ι}

theorem Carries.factor (c : Carries d S Y) (h : Diagram N d S) (hy : ∀ i, Based (Y i))
    (a : Based A) (ha : Represents A (⨆ j, columns (Y j))) (i : κ) :
    Y i = A * frame N (solution N d S i) := by
  have e := c.sum h i
  rw [← frame_columns (h.depth i),← ha.columns_eq,send_columns,send_columns,smul_mul_assoc,one_mul] at e
  have eq := ((hy i).mul (based_frame _ _)).eq_columns (a.delay N) e
  apply (based_frame N (incoming N d S i)).cancel_right
  rw [eq,solution,frame_complement,Matrix.mul_assoc,complete_frame,mul_smul_comm,mul_one]

theorem full (h : Diagram N d S) (A : PolyMatrix ι ι) :
    Carries d S (fun i => A * frame N (solution N d S i)) := by
  intro i j
  dsimp only
  rw [Matrix.mul_assoc,h.carries i j,mul_smul_comm]

theorem based_depth (a : Based A) : ∃ n, Depth n (columns A) := by
  refine ⟨Finset.univ.sup (fun p : ι × ι => (A p.1 p.2).natDegree),a.precision.mpr ?_⟩
  exact fun i j => Finset.le_sup (f := fun p : ι × ι => (A p.1 p.2).natDegree)
    (Finset.mem_univ (i,j))

theorem sum_depth [Nonempty κ] (hy : ∀ i, Based (Y i)) :
    ∃ n, Depth n (⨆ j, columns (Y j)) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  obtain ⟨n,hn⟩ := based_depth (hy i)
  exact ⟨n,stable_sum Y,fun x => Submodule.mem_iSup_of_mem i (hn.2 x)⟩

theorem classification [Nonempty κ] (h : Diagram N d S) :
    (Carries d S Y ∧ ∀ i, Based (Y i)) ↔
      ∃! A : PolyMatrix ι ι, Based A ∧
        ∀ i, Y i = A * frame N (solution N d S i) := by
  constructor
  · rintro ⟨c,hy⟩
    obtain ⟨n,hn⟩ := sum_depth hy
    have e := c.factor h hy (based_frame _ _) (represents hn)
    refine ⟨_,⟨based_frame _ _,e⟩,fun B hb => ?_⟩
    obtain ⟨i⟩ := ‹Nonempty κ›
    exact (based_frame _ _).cancel_right ((hb.2 i).symm.trans (e i))
  · rintro ⟨A,⟨ha,hY⟩,_⟩
    rw [show Y = _ from funext hY]
    exact ⟨h.full A,fun _ => ha.mul (based_frame _ _)⟩

theorem Carries.unique (c : Carries d S Y) (h : Diagram N d S) (hy : ∀ i, Based (Y i))
    (hspan : (⨆ j, columns (Y j)) = ⊤) (i : κ) :
    Y i = frame N (solution N d S i) := by
  have ha : Represents (1:PolyMatrix ι ι) (⨆ j, columns (Y j)) := by
    rw [hspan]
    exact fun v => ⟨fun _ => ⟨v,one_mulVec v⟩,fun _ => trivial⟩
  exact (c.factor h hy based_identity ha i).trans (one_mul _)

end Diagram

end
end HilbertMetric.PolynomialFrame
