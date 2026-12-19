import GaloisForLFunctions.HilbertMetric.Kernels.LocalProducts
import GaloisForLFunctions.HilbertMetric.Kernels.AnalyticFactor

/-!
# The unique local model of an analytic kernel

Every analytic two-sided nonnegative kernel with nonzero determinant
germ has a unique polynomial family. Both the uniform comparison
criterion and the analytic congruence recover that family.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

variable {Y : PolyMatrix ι ι} {L : Family ι} {M : Path ι}

theorem Factor.model (e : Factor G (frame N L) H) (a : Depth N L) :
    Model G N L := by
  let I : Path ι := fun _ => 1
  have hi : Entries I := fun _ _ => analyticAt_const
  have hp (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (I 0 *ᵥ x) := by
    have he := (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).dotProduct_mulVec_pos hx
    rwa [star_trivial] at he
  let A := evals (frame N L)
  have eg : (fun t => A t * H t * (A t)ᵀ) = G := funext fun t => (e.2.2.2 t).symm
  have ei : (fun t => A t * I t * (A t)ᵀ) = evals (metric N L) := by
    funext t
    dsimp only [A,I,evals,metric]
    rw [Matrix.mul_one,gram_scale]
  have c := (dominate e.1 hi hp).congr A
  have d := (dominate hi e.1 (positive_centre e.1 e.2.1 e.2.2.1)).congr A
  rw [eg,ei] at c d
  exact ⟨a,c,d⟩

theorem Factor.middle (e : Factor G Y H) (b : Based Y) {t : ℝ} (ht : t ≠ 0) :
    H t = (atScale t⁻¹ Y)ᵀ * G t * atScale t⁻¹ Y := by
  have hl := mul_eq_one_comm.mp (b.2 t ht)
  have hr := b.2 t⁻¹ (inv_ne_zero ht)
  rw [inv_inv] at hr
  rw [e.2.2.2,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,one_mul,
    Matrix.mul_assoc,mul_eq_one_comm.mp hr,mul_one]

theorem Factor.unique (b : Based Y) (e : Factor G Y H) (f : Factor G Y M) : H = M :=
  ext_ne e.1 f.1 fun _ ht => (e.middle b ht).trans (f.middle b ht).symm

theorem normal_form (g : Entries G) (h : Nonnegative G)
    (hn : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    ∃! L : Family ι, Model G (loss L) L ∧ detOrder G = ↑(2*loss L) ∧
      ∃! H, Factor G (frame (loss L) L) H := by
  obtain ⟨L,a,hv,H,e⟩ := factor g h hn
  have m := e.model a
  exact ⟨L,⟨m,hv,H,e,fun _ f => f.unique (based_frame _ _) e⟩,fun _ k => m.unique k.1⟩

theorem model_iff (g : Entries G) (h : Nonnegative G)
    (hn : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) (a : Depth N L) :
    Model G N L ↔ ∃ H, Factor G (frame N L) H := by
  refine ⟨fun m => ?_,fun ⟨_,e⟩ => e.model a⟩
  obtain ⟨U,d,_,H,e⟩ := factor g h hn
  have he := m.unique (e.model d)
  subst U
  have eq : frame N L = frame (loss L) L := by
    apply (based_frame _ _).eq_columns (based_frame _ _)
    rw [frame_columns a,frame_columns d]
  rw [eq]
  exact ⟨H,e⟩

/-- The unit and multiplication tests on the original kernel
characterize realization by a unital algebra of scalar jets. -/
theorem recognition (g : Entries G) (h : Nonnegative G)
    (hn : ∃ᶠ t in 𝓝 (0:ℝ), (G t).det ≠ 0) :
    ((∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ x : ι → ℝ,
      (x ⬝ᵥ 1)^2 ≤ c^2 * (x ⬝ᵥ (G t *ᵥ x))) ∧ Dominated (pair G G) G) ↔
    ∃ n : ℕ, ∃ A : Subalgebra ℝ (Orders ι n), (∀ u, (fun _ : ι => u) ∈ A) ∧
      ∃ H, Factor G (frame n (liftLaw A)) H := by
  constructor
  · intro hc
    obtain ⟨L,a,_,H,e⟩ := factor g h hn
    obtain ⟨A,ha,he⟩ := (recover_law a).mp (((e.model a).algebra h).mp hc)
    exact ⟨_,A,ha,H,by rw [he];exact e⟩
  · rintro ⟨n,A,ha,H,e⟩
    have a := lift_depth A ha
    exact ((e.model a).algebra h).mpr ((recover_law a).mpr ⟨A,ha,rfl⟩)

end LocalGram

end
end HilbertMetric.PolynomialFrame
