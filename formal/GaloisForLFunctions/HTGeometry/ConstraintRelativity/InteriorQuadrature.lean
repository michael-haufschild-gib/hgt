import GaloisForLFunctions.HTGeometry.GeometricKallenLehmannResponse
import GaloisForLFunctions.HTGeometry.GaussQuadrature
import GaloisForLFunctions.HTGeometry.SortedNodes

/-!
# Positive Gaussian models for the geometric response

All three moment forms weighted by 1, X and 1−X are strictly
positive. The squares of the Gauss interpolation polynomials
isolate individual nodes. Each finite model therefore has distinct
interior nodes and positive masses, and reproduces two coefficients
per node.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "w" => geometricKallenLehmannWeight
local notation "ξ" => geometricKallenLehmannNode
local notation "M" => geometricKallenLehmannMoment

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem atom_sum (p : ℝ[X]) :
    HasSum (fun k => w a k * p.eval (ξ b k)) (momentFunctional (M a b) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,mul_add,momentFunctional_add]
    exact hp.add hq
  | monomial j c =>
    have hm : HasSum (fun k => w a k * ξ b k ^ j) (M a b j) := by
      rw [geometricKallenLehmannMoment_eq_tsum ha.le hu hb.le hv.le]
      have hs := summable_geometricKallenLehmannWeight_mul_node_abs_pow ha.le hu hb.le hv.le j
      simp only [geometricKallenLehmannNode,abs_of_nonneg (pow_nonneg hb.le _)] at hs
      exact hs.hasSum
    rw [← C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul,momentFunctional_smul,
      momentFunctional_X_pow]
    simpa only [eval_smul,smul_eq_mul,eval_pow,eval_X,mul_left_comm c] using hm.mul_left c

theorem interior_test {p r : ℝ[X]} (hp : p ≠ 0)
    (hr : ∀ x : ℝ, 0 < x → x < 1 → 0 < r.eval x) (he : 0 ≤ r.eval 1) :
    0 < momentFunctional (M a b) (r*(p*p)) := by
  classical
  have hx (i : ℕ) : 0 < ξ b i := pow_pos hb _
  have hu' (i : ℕ) : ξ b i ≤ 1 := pow_le_one₀ hb.le hv.le
  have hs := atom_sum ha hu hb hv (r*(p*p))
  rw [← hs.tsum_eq]
  obtain ⟨i,hi,hw⟩ := geometricKallenLehmann_infiniteSupport ha hu hb hv (insert 1 p.roots.toFinset)
  have hn : ξ b i ≠ 1 := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
  have hne : p.eval (ξ b i) ≠ 0 := fun e => hi (Finset.mem_insert_of_mem
    (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e)))
  refine hs.summable.tsum_pos ?_ i ?_
  · intro j
    rw [eval_mul,eval_mul,← sq]
    refine mul_nonneg (geometricKallenLehmannWeight_nonneg ha.le hu.le _)
      (mul_nonneg ?_ (sq_nonneg _))
    rcases (hu' j).eq_or_lt with e|e
    · rwa [e]
    exact (hr _ (hx j) e).le
  rw [eval_mul,eval_mul,← sq]
  exact mul_pos hw (mul_pos (hr _ (hx i) (lt_of_le_of_ne (hu' i) hn)) (sq_pos_of_ne_zero hne))

theorem geo_form : PositiveMomentForm (M a b) := by
  constructor
  intro p hp
  have e := interior_test ha hu hb hv (r := 1) hp (fun _ _ _ => by simp) (by simp)
  simpa only [one_mul,momentInner_def] using e

/-- A linear weight positive inside the physical interval is positive at each node. -/
theorem at_node (n : ℕ) {x : ℝ} (hx : x ∈ gaussNodes (M a b) n)
    {r : ℝ[X]} (hd : r.degree ≤ 1) (hr : ∀ y : ℝ, 0 < y → y < 1 → 0 < r.eval y)
    (he : 0 ≤ r.eval 1) : 0 < r.eval x := by
  classical
  have hs := geo_form ha hu hb hv
  let p := gaussBasis (M a b) n x
  have hp : p.eval x = 1 := gaussBasis_eval_self hs n x
  have hn : p ≠ 0 := by
    intro e
    rw [e,eval_zero] at hp
    exact zero_ne_one hp
  have hdeg : p.degree ≤ (n : WithBot ℕ) := by
    have v : p.degree < ((n+1 : ℕ) : WithBot ℕ) := gaussBasis_degree_lt _ _ _
    rw [degree_eq_natDegree hn] at v ⊢
    have u : p.natDegree < n+1 := by exact_mod_cast v
    exact_mod_cast Nat.lt_succ_iff.mp u
  have hq : (r*(p*p)).degree < ((2*n+2 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt ((degree_mul_le _ _).trans
      (add_le_add hd ((degree_mul_le _ _).trans (add_le_add hdeg hdeg)))) ?_
    exact_mod_cast (show 1+(n+n) < 2*n+2 by omega)
  have hpos := interior_test ha hu hb hv hn hr he
  rw [momentFunctional_eq_gaussSum hs n _ hq,Finset.sum_eq_single_of_mem x hx] at hpos
  · rw [eval_mul,eval_mul,hp,one_mul,mul_one] at hpos
    exact (mul_pos_iff_of_pos_left (christoffel_pos hs n x)).mp hpos
  intro y hy hne
  have hz : p.eval y = 0 := gaussBasis_eval_of_ne hs n ((mem_gaussNodes_iff n x).mp hx)
    ((mem_gaussNodes_iff n y).mp hy) hne.symm
  rw [eval_mul,eval_mul,hz,zero_mul,mul_zero,mul_zero]

theorem node_interval (n : ℕ) (i : Fin (n+1)) :
    0 < gaussNode (geo_form ha hu hb hv) n i ∧ gaussNode (geo_form ha hu hb hv) n i < 1 := by
  have hx := gaussNode_mem (geo_form ha hu hb hv) n i
  constructor
  · simpa only [eval_X] using at_node ha hu hb hv n hx (r := X) (le_of_eq degree_X)
      (fun _ hy _ => by rwa [eval_X]) (by simp)
  have e := at_node ha hu hb hv n hx (r := 1-X)
    ((degree_sub_le _ _).trans (by simp))
    (fun y _ hy => by rw [eval_sub,eval_one,eval_X];exact sub_pos.mpr hy) (by simp)
  rwa [eval_sub,eval_one,eval_X,sub_pos] at e

/-- Probability measures on d distinct positive mass-squared nodes below one. -/
def Atomic (d : ℕ) (f : ℕ → ℝ) :=
  ∃ u x : Fin d → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧ StrictMono x ∧
    (∀ i, 0 < x i ∧ x i < 1) ∧ f = finiteSpectralMoment u x

theorem quadrature {d : ℕ} (hd : 0 < d) :
    ∃ f, Atomic d f ∧ ∀ j < 2*d, f j = M a b j := by
  cases d with
  | zero => omega
  | succ n =>
    have hs := geo_form ha hu hb hv
    let x := gaussNode hs n
    let u (i : Fin (n+1)) := christoffel (M a b) n (x i)
    have e (k : ℕ) (hk : k < 2*(n+1)) : finiteSpectralMoment u x k = M a b k := by
      have hd' : (X^k : ℝ[X]).degree < ((2*n+2 : ℕ) : WithBot ℕ) := by
        rw [degree_X_pow]
        exact_mod_cast (show k < 2*n+2 by omega)
      rw [finiteSpectralMoment,← momentFunctional_X_pow (M a b) k,
        momentFunctional_eq_gaussSum hs n _ hd']
      refine Finset.sum_bij (fun i _ => x i) (fun i _ => gaussNode_mem hs n i)
        (fun _ _ _ _ he => x.injective he) ?_ ?_
      · intro y hy
        obtain ⟨i,rfl⟩ := exists_gaussNode_eq hs n ((mem_gaussNodes_iff n y).mp hy)
        exact ⟨i,Finset.mem_univ _,rfl⟩
      intro i _
      simp only [u,eval_pow,eval_X]
    refine ⟨_,⟨u,x,fun i => christoffel_pos hs _ _,?_,x.strictMono,
      node_interval ha hu hb hv n,rfl⟩,e⟩
    have h₀ := e 0 (by omega)
    simpa only [finiteSpectralMoment,geometricKallenLehmannMoment,pow_zero,mul_one,
      div_self (sub_pos.mpr hu).ne'] using h₀

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
