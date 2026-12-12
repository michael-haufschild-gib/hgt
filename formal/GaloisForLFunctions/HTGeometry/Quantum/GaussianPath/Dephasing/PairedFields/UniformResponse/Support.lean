import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Maximal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

/-! # Reducing simultaneous perturbations to one coordinate

A pair of supporting forms, chosen at the two perturbed points,
pays for any displacement by a single coordinate of the same ℓ¹
length. No covering of a high-dimensional sphere is involved. -/

open Finset MeasureTheory Set Filter
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
noncomputable section
open scoped ENNReal
variable {I : Type} [Fintype I] [DecidableEq I]

def mass (u : I → ℝ) := ∑ i, |u i|

def along (x : I → ℝ) (i : I) (r : ℝ) := fun j => x j + if j=i then r else 0

def rise (f : (I → ℝ) → ℝ) (x y : I → ℝ) := f (x+y)+f (x-y)-2*f x

def exception (f : (I → ℝ) → ℝ) (A : ℝ) (i : I) : Set (I → ℝ) :=
  {x | ∃ r > (0:ℝ), A*r^2 < f (along x i r)+f (along x i (-r))-2*f x}

omit [Fintype I] in
theorem exception_open {f : (I → ℝ) → ℝ} (hf : Continuous f) (A : ℝ) (i : I) :
    IsOpen (exception f A i) := by
  have h (r : ℝ) : Continuous (fun x => along x i r) :=
    continuous_pi fun j => (continuous_apply j).add continuous_const
  simp only [exception,setOf_exists,setOf_and]
  refine isOpen_iUnion fun r => IsOpen.inter ?_ (isOpen_lt continuous_const
    (((hf.comp (h r)).add (hf.comp (h (-r)))).sub (continuous_const.mul hf)))
  by_cases hr : 0 < r <;> simp [hr]

def supports (f : (I → ℝ) → ℝ) (p : (I → ℝ) → (I → ℝ)) :=
  ∀ x y, f x + (∑ i, p x i*(y i-x i)) ≤ f y

omit [DecidableEq I] in
private theorem paid {f : (I → ℝ) → ℝ} {p : (I → ℝ) → (I → ℝ)} (hs : supports f p)
    (x y z : I → ℝ) :
    rise f x y + (∑ i, (p (x+y) i-p (x-y) i)*(z i-y i)) ≤ rise f x z := by
  have he : (∑ i, (p (x+y) i-p (x-y) i)*(z i-y i)) =
      (∑ i, p (x+y) i*((x+z) i-(x+y) i))+(∑ i, p (x-y) i*((x-z) i-(x-y) i)) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply,Pi.sub_apply]; ring
  rw [he,rise,rise]
  linarith only [hs (x+y) (x+z),hs (x-y) (x-z)]

omit [Fintype I] in
private theorem axis (x : I → ℝ) (i : I) (r : ℝ) :
    x+(fun j => if j=i then r else 0) = along x i r ∧
    x-(fun j => if j=i then r else 0) = along x i (-r) := by
  refine ⟨rfl,?_⟩
  funext j
  simp only [Pi.sub_apply,along]
  split <;> simp [sub_eq_add_neg]

theorem uniform [Nonempty I] {f : (I → ℝ) → ℝ} {p : (I → ℝ) → (I → ℝ)} (hs : supports f p)
    (x : I → ℝ) {A : ℝ} (h : ∀ i, x ∉ exception f A i) (y : I → ℝ) :
    rise f x y ≤ A*mass y^2 := by
  let q (i) := p (x+y) i-p (x-y) i
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |q i|) Finset.univ_nonempty
  let r := mass y
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let w := if 0 ≤ q j then r else -r
  let z (i) := if i=j then w else 0
  have hb : (∑ i, q i*y i) ≤ ∑ i, q i*z i := by
    have he : q j*w=|q j| * r := by
      unfold w
      split
      · next hq => rw [abs_of_nonneg hq]
      · next hq => rw [abs_of_neg (lt_of_not_ge hq),neg_mul,mul_neg]
    simp only [z,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,he,r,mass,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    exact (le_abs_self _).trans ((abs_mul ..).le.trans
      (mul_le_mul_of_nonneg_right (hj i hi) (abs_nonneg _)))
  have hu : rise f x y ≤ rise f x z := by
    apply le_trans _ (paid hs x y z)
    apply le_add_of_nonneg_right
    simp only [mul_sub,Finset.sum_sub_distrib]
    exact sub_nonneg.mpr hb
  have hf : f (along x j r)+f (along x j (-r))-2*f x ≤ A*r^2 := by
    rcases hr.eq_or_lt with hr|hr
    · rw [←hr,neg_zero,show along x j 0=x by ext; simp [along]]
      exact le_of_eq (by ring)
    exact le_of_not_gt (fun hk => h j ⟨r,hr,hk⟩)
  apply hu.trans
  rw [rise,show x+z=along x j w from (axis x j w).1,
    show x-z=along x j (-w) from (axis x j w).2]
  unfold w
  split
  · exact hf
  · rw [neg_neg,add_comm]; exact hf

#print axioms uniform

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.UniformResponse
