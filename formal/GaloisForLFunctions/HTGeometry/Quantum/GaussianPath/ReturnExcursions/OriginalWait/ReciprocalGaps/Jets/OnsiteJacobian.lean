import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BranchEvaluation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Numerator

/-! # Full mixed reciprocal rank on the longitudinal onsite pencil -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Finset Filter Topology SpectralJets
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Complex linear form plus a constant energy offset. -/
def affine (k : I→ℂ) (b : ℂ) (x : I→ℂ) := b+∑ i, k i*x i

private theorem on_line (k : I→ℂ) (b : ℂ) (x : I→ℂ) (i : I) (t : ℂ) :
    affine k b (coordLine x i t)=affine k b x+k i*t := by
  simp only [affine,coordLine,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,add_assoc]

/-- Signed factorial times the product of the differentiated coefficients. -/
def weight (k : I→ℂ) : List I → ℂ
  | [] => 1
  | i::w => -((w.length+1:ℕ):ℂ)*k i*weight k w

omit [Fintype I] [DecidableEq I] in
theorem weight_ne (k : I→ℂ) (w : List I) : weight k w≠0 ↔ ∀ i∈w, k i≠0 := by
  induction w with
  | nil => simp only [weight,ne_eq,one_ne_zero,not_false_eq_true,List.not_mem_nil,false_implies,implies_true]
  | cons i w ih =>
    have hn : (((w.length+1:ℕ):ℂ))≠0 := by exact_mod_cast Nat.succ_ne_zero w.length
    simp only [weight,mul_ne_zero_iff,neg_ne_zero,ih,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hn,h.1⟩,h.2⟩⟩

/-- Each differentiation supplies its own coefficient and one extra inverse gap. -/
theorem mixed_affine_inv (k : I→ℂ) (b : ℂ) (w : List I) (x : I→ℂ)
    (hn : affine k b x≠0) :
    mixed w (fun y => (affine k b y)⁻¹) x=weight k w*((affine k b x)⁻¹)^(w.length+1) := by
  induction w generalizing x with
  | nil => simp [mixed,weight]
  | cons i w ih =>
    let L := affine k b x
    have hL : L≠0 := hn
    have hder : HasDerivAt (fun t : ℂ => L+k i*t) (k i) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (k i)).const_add L
    have hne : ∀ᶠ t : ℂ in 𝓝 0, affine k b (coordLine x i t)≠0 := by
      simp only [on_line]
      exact hder.continuousAt.eventually_ne (by simpa using hL)
    have he : (fun t => mixed w (fun y => (affine k b y)⁻¹) (coordLine x i t)) =ᶠ[𝓝 0]
        fun t => weight k w*((L+k i*t)⁻¹)^(w.length+1) :=
      hne.mono fun t ht => (ih _ ht).trans (by rw [on_line])
    have hd := (((hder.inv (by simpa using hL)).fun_pow (w.length+1)).const_mul (weight k w)).deriv
    change deriv _ 0=_
    simp only [Pi.inv_apply] at hd
    rw [he.deriv_eq,hd]
    simp only [List.length_cons,weight,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,mul_zero,add_zero]
    rw [pow_succ _ (w.length+1),pow_succ _ w.length,div_eq_mul_inv,←inv_pow]
    ring

#print axioms mixed_affine_inv
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Matrix Finset
open scoped Classical
variable {I J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A permutation which contracts every support must fix every support. -/
private theorem perm_eq_one (s : J→Finset I) (hs : Function.Injective s)
    (π : Equiv.Perm J) (h : ∀ j, s (π j)⊆s j) : π=1 := by
  ext j
  apply hs
  apply eq_of_subset_of_card_le (h j)
  by_contra! hh
  have hsum := sum_lt_sum (s:=univ) (fun i _ => card_le_card (h i)) ⟨j,mem_univ j,hh⟩
  exact hsum.not_ge (Equiv.sum_comp π (fun j => (s j).card)).ge

/-- The only permutation supported by an inclusion matrix is its diagonal. -/
theorem inclusion_det (s : J→Finset I) (hs : Function.Injective s) (A : Matrix J J ℂ)
    (h : ∀ j l, ¬s j⊆s l → A j l=0) : A.det=∏ j, A j j := by
  rw [_root_.Matrix.det_apply']
  rw [sum_eq_single 1]
  · simp
  · intro π _ hp
    have hn : ¬∀ j, s (π j)⊆s j := fun hi => hp (perm_eq_one s hs π hi)
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    change _*_=0
    rw [prod_eq_zero (f:=fun i => A (π i) i) (mem_univ j) (h (π j) j hj),mul_zero]
  · simp

#print axioms inclusion_det
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Finset SpectralJets
open private base base_gap code code_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Onsite
open scoped Classical

def support {K : ℕ} (a j : Bits K) := univ.filter (fun i => a i≠j i)

def coeff {K : ℕ} (a b : Bits K) (i : Fin K) : ℂ := (spin (a i):ℂ)-spin (b i)

private theorem coeff_ne {K : ℕ} (a b : Bits K) (i : Fin K) : coeff a b i≠0 ↔ i∈support a b := by
  cases h : a i <;> cases h' : b i <;> norm_num [coeff,support,h,h',spin]

private theorem support_injective {K : ℕ} (a : Bits K) : Function.Injective (support a) := by
  intro j l h
  funext i
  have he : i∈support a j ↔ i∈support a l := h ▸ Iff.rfl
  clear h
  simp only [support,mem_filter,mem_univ,true_and] at he
  cases ha : a i <;> cases hj : j i <;> cases hl : l i <;> simp_all

private theorem affine_gap {K : ℕ} (a b : Bits K) (h : Fin K→ℝ) :
    affine (coeff a b) 0 (fun i => (h i:ℂ))=(onsite h a:ℂ)-onsite h b := by
  simp only [affine,coeff,zero_add,onsite,Complex.ofReal_sum,Complex.ofReal_mul,sub_mul,sum_sub_distrib]

/-- One real onsite spectrum has integral gaps and a squarefree longitudinal derivative
basis for every reciprocal row. The same point witnesses rank and exact common winding. -/
theorem onsite_rank_and_integral (K : ℕ) :
    ∃ h : Fin K→ℝ, Function.Injective (onsite h) ∧
      (∀ a j : Bits K, ∃ n : ℤ, onsite h a-onsite h j=(n:ℝ)) ∧
      ∀ a : Bits K, let w := fun j : Row a => (support a j.val).toList
        (∀ j, (w j).length ≤ K) ∧
        (Matrix.of fun j l : Row a => mixed (w j) (fun x => (affine (coeff a l.val) 0 x)⁻¹)
          (fun i => (h i:ℂ))).det≠0 := by
  let o : Bits K := fun _ => false
  let h := base o
  have hi : Function.Injective (onsite h) := by
    intro i j he
    apply code_injective o
    have qi := base_gap o i
    have qj := base_gap o j
    change onsite h i=onsite h j at he
    change onsite h o-onsite h i=2*(code o i:ℝ) at qi
    change onsite h o-onsite h j=2*(code o j:ℝ) at qj
    exact_mod_cast (by linarith only [qi,qj,he] : (code o i:ℝ)=code o j)
  refine ⟨h,hi,?_,?_⟩
  · intro a j
    refine ⟨2*((code o j:ℤ)-(code o a:ℤ)),?_⟩
    push_cast
    linarith only [base_gap o a,base_gap o j]
  · intro a w
    let s := fun j : Row a => support a j.val
    have hs : Function.Injective s := fun i j he => Subtype.ext (support_injective a he)
    let A := Matrix.of fun j l : Row a => mixed (w j) (fun x => (affine (coeff a l.val) 0 x)⁻¹) (fun i => (h i:ℂ))
    have hn (l : Row a) : affine (coeff a l.val) 0 (fun i => (h i:ℂ))≠0 := by
      rw [affine_gap]; exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hi.ne l.property.symm))
    have htest (j l) : A j l≠0 ↔ s j⊆s l := by
      change mixed _ _ _≠0 ↔ _
      rw [mixed_affine_inv _ _ _ _ (hn l),mul_ne_zero_iff]
      have hpow := pow_ne_zero (w j).length.succ (inv_ne_zero (hn l))
      rw [and_iff_left hpow,weight_ne]
      simp only [w,Finset.mem_toList,coeff_ne,s,Finset.subset_iff]
    refine ⟨fun j => ?_,?_⟩
    · change (support a j.val).toList.length ≤ K
      simpa using card_le_univ (support a j.val)
    · change A.det≠0
      rw [inclusion_det s hs A (fun j l hn' => not_ne_iff.mp (fun he => hn' ((htest j l).mp he)))]
      exact prod_ne_zero_iff.mpr fun j _ => (htest j j).mpr Subset.rfl

#print axioms onsite_rank_and_integral
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets Matrix Finset
open scoped Classical

private def zeroBits (K : ℕ) : Bits K := fun _ => false

private def flip {K : ℕ} (a : Bits K) : Equiv.Perm (Bits K) :=
  Function.Involutive.toPerm (fun j i => Bool.xor (a i) (j i)) (by
    intro j; funext i
    change Bool.xor (a i) (Bool.xor (a i) (j i))=j i
    cases a i <;> cases j i <;> rfl)

/-- A squarefree word for each subset of sites, independent of all energy labels. -/
def siteWord {K : ℕ} (j : Bits K) := (support (zeroBits K) j).toList

def branch {K : ℕ} (h : Fin K→ℝ) (l : Bits K) := affine (fun i => (spin (l i):ℂ)) (onsite h l:ℂ)

private theorem flip_support {K : ℕ} (a j : Bits K) : support (zeroBits K) (flip a j)=support a j := by
  ext i
  cases ha : a i <;> cases hj : j i <;> simp [support,flip,zeroBits,ha,hj]

private theorem flip_zero {K : ℕ} (a j : Bits K) : flip a j=zeroBits K ↔ j=a := by
  have ha : flip a a=zeroBits K := by funext i; cases h : a i <;> simp [flip,zeroBits,h]
  rw [←ha,Equiv.apply_eq_iff_eq]

private theorem branch_gap {K : ℕ} (h : Fin K→ℝ) (a j : Bits K) :
    (fun y => branch h a y-branch h j y)=affine (coeff a j) (onsite h a-onsite h j) := by
  funext y
  simp only [branch,affine,coeff,sub_mul,sum_sub_distrib]
  ring

/-- Distinct configurations index the nonempty flip subsets around any anchor.
Changing the anchor permutes the derivative rows but leaves the word family fixed. -/
theorem full_site_rows {K : ℕ} (h : Fin K→ℝ) (hi : Function.Injective (onsite h)) (a : Bits K) :
    (Matrix.of fun (i j : Bits K) => if i=zeroBits K then (1:ℂ) else if j=a then 0 else
      mixed (siteWord i) (fun y => (branch h a y-branch h j y)⁻¹) 0).det≠0 := by
  let A := Matrix.of fun (i j : Bits K) => if i=zeroBits K then (1:ℂ) else if j=a then 0 else
    mixed (siteWord i) (fun y => (branch h a y-branch h j y)⁻¹) 0
  let M := A.submatrix (flip a) id
  have hz (j : Bits K) (hj : j≠a) : affine (coeff a j) (onsite h a-onsite h j) 0≠0 := by
    simpa only [affine,Pi.zero_apply,mul_zero,sum_const_zero,add_zero] using
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hi.ne hj.symm))
  have hm (i j : Bits K) : M i j≠0 ↔ support a i⊆support a j := by
    change (if flip a i=zeroBits K then (1:ℂ) else if j=a then 0 else _)≠0 ↔ _
    simp only [id_eq,flip_zero]
    by_cases hi' : i=a
    · subst i; simp [support]
    · rw [if_neg hi']
      by_cases hj : j=a
      · subst j
        have hn : support a i≠∅ := fun he => hi' (support_injective a (he.trans (by simp [support])))
        have haa : support a a=∅ := by simp [support]
        simp [haa,hn]
      · rw [if_neg hj]
        have he : (fun y => (branch h a y-branch h j y)⁻¹)=fun y => (affine (coeff a j) (onsite h a-onsite h j) y)⁻¹ :=
          congrArg (fun f => fun y => (f y)⁻¹) (branch_gap h a j)
        rw [he,mixed_affine_inv _ _ _ _ (hz j hj),mul_ne_zero_iff,
          and_iff_left (pow_ne_zero _ (inv_ne_zero (hz j hj))),weight_ne]
        simp only [siteWord,flip_support,Finset.mem_toList,coeff_ne,Finset.subset_iff]
  have hm' : M.det≠0 := by
    rw [inclusion_det (support a) (support_injective a) M fun i j hnot =>
      not_ne_iff.mp fun hh => hnot ((hm i j).mp hh)]
    exact prod_ne_zero_iff.mpr fun i _ => (hm i i).mpr Subset.rfl
  intro hzero
  apply hm'
  change (A.submatrix (flip a) id).det=0
  rw [Matrix.det_permute,show A.det=0 from hzero]
  simp

#print axioms full_site_rows
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
