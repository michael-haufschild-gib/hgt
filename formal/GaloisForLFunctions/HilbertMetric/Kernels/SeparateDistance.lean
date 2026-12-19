import GaloisForLFunctions.HilbertMetric.Kernels.ContactCompression
import GaloisForLFunctions.HilbertMetric.Kernels.TriangleSignal

/-!
# The length in a separate pair experiment

In a purely congruent family with contact N the distance between
any two distinct normalized rows is √2 |t|^N. Every separate pair
of the three-site example has this length at N = 2.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Pair

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def column (i j : ι) : Matrix ι Unit ℝ :=
  Matrix.of fun a _ => (Pi.single i 1 - Pi.single j 1 : ι → ℝ) a

theorem reads_difference (i j : ι) (x : VectorPolys ι) (u : Unit) :
    (constant (column i j)ᵀ *ᵥ x) u = x i - x j := by
  change (∑ a, C ((column i j) a u) * x a) = _
  simp [column,Pi.single_apply,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem eigen (h : Depth N L) (hc : Omission.Congruent N L) (i j : ι) (t : ℝ) :
    atScale t (metric N L) *ᵥ (Pi.single i 1 - Pi.single j 1) =
      t^(2*N) • (Pi.single i 1 - Pi.single j 1) := by
  let d : Unit → ℕ := fun _ => N
  have hd : ∀ a, d a ≤ N := fun _ => le_rfl
  have hf : Preserves (column i j) (Box.family d) L := by
    intro x hx
    choose y hy using (show ∀ a, X^N ∣ x a from hx)
    rw [show x = (X:ℝ[X])^N • y from funext hy,mulVec_smul]
    exact h.2 _
  have hg : Preserves (column i j)ᵀ L (Box.family d) := by
    intro x hx a
    rw [reads_difference]
    exact hc x hx j i
  have he := (metric_intertwines (Box.depth hd) h _).mpr ⟨hf,hg⟩
  have hu := congrArg (atScale t) he.symm
  have hw : atScale t (weights d) = t^(2*N) • (1 : Matrix Unit Unit ℝ) := by
    ext u v
    cases u
    cases v
    change eval t ((weights d) _ _) = _
    rw [weights,diagonal_apply_eq,eval_pow,eval_X,Matrix.smul_apply,one_apply_eq,smul_eq_mul,
      mul_one]
  rw [Box.diagonal_metric hd,scale_mul,scale_mul,constant_scale,hw,Matrix.mul_smul,
    Matrix.mul_one] at hu
  exact congrArg (fun M : Matrix ι Unit ℝ => M.col ()) hu

theorem distance (h : Depth N L) (hc : Omission.Congruent N L) {i j : ι}
    (hne : i ≠ j) (t : ℝ) :
    distanceSq (metric N L) t i j = 2*t^(2*N) := by
  rw [distanceSq,form,eigen h hc,dotProduct_smul,smul_eq_mul,sub_dotProduct,
    single_dotProduct,single_dotProduct]
  simp [hne,hne.symm]
  ring

open Bend

variable {i j : ι} {v : ι → ℝ}

omit [Fintype ι] in
theorem separate_depth (hv : v i ≠ v j) (w : ι → ℝ) :
    Depth 2 (onSites (family 2 v w) {i,j}) := by
  refine ⟨(onSites_depth (depth 2 v w) _).1,?_⟩
  intro x
  let a : ↥({i,j} : Finset ι) := ⟨i,by simp⟩
  let b : ↥({i,j} : Finset ι) := ⟨j,by simp⟩
  have hd : (X:ℝ[X])^2 ∣ X^2*x b-X^2*x a := ⟨_,(mul_sub _ _ _).symm⟩
  obtain ⟨y,hy,ha,hb⟩ := (pair_iff hv w _ _).mpr hd
  refine ⟨y,hy,?_⟩
  funext k
  change y k.val = X^2*x k
  rcases Finset.mem_insert.mp k.property with he|he
  · rw [show k = a from Subtype.ext he]
    exact ha
  · rw [show k = b from Subtype.ext (Finset.mem_singleton.mp he)]
    exact hb

omit [Fintype ι] in
theorem separate (hv : v i ≠ v j) (w : ι → ℝ) (t : ℝ)
    {a b : ↥({i,j} : Finset ι)} (hne : a ≠ b) :
    distanceSq (metric 4 (onSites (family 2 v w) {i,j})) t a b = 2*t^4 := by
  have h := separate_depth hv w
  rw [(metric_eq h (onSites_depth (depth 2 v w) {i,j})).mpr rfl]
  apply distance h _ hne
  rintro _ ⟨x,hx,rfl⟩ u z
  exact two_conditions hx u.val z.val

end Pair

namespace Triangle

theorem factor (r t : ℝ) :
    Bend.sizeFactor lead (turn r) t = t^4 * (1-t^2) * (12/(12+r^2)) := by
  rw [Bend.sizeFactor,Bend.fraction,lead_norm,turn,smul_dotProduct,dotProduct_smul,
    normal_norm,smul_eq_mul,smul_eq_mul]
  congr 1
  have e : (2:ℝ) + r/6 * (r/6*6) = (12+r^2)/6 := by ring
  rw [e,div_div_eq_mul_div]
  norm_num

theorem separate_distance {i j : Label} (h : i ≠ j) (r t : ℝ)
    {a b : ↥({i,j} : Finset Label)} (hne : a ≠ b) :
    distanceSq (metric 4 (onSites (liftLaw (system r)) {i,j})) t a b = 2*t^4 := by
  rw [system,Bend.family_law]
  exact Pair.separate (separated.ne h) (turn r) t hne

end Triangle

end
end HilbertMetric.PolynomialFrame
