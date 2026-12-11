import GaloisForLFunctions.HTGeometry.SeparatedPointCount

/-! # Spacing of balanced subset sums of independent dates -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

private theorem subset_sum_injective (z : J → ℝ) (hi : LinearIndependent ℚ z) :
    Function.Injective (fun A : Finset J => ∑ j∈A, z j) := by
  let f (A : Finset J) (j : J) : ℚ := if j∈A then 1 else 0
  have hsum (A : Finset J) : ∑ j, f A j • z j=∑ j∈A, z j := by
    simp only [f,ite_smul,one_smul,zero_smul,←sum_filter]
    simp
  intro A B h
  change (∑ j∈A, z j)=(∑ j∈B, z j) at h
  have hh : ∑ j, (f A j-f B j) • z j=0 := by
    simp only [sub_smul,sum_sub_distrib,hsum,h,sub_self]
  have hcoef := Fintype.linearIndependent_iff.mp hi _ hh
  ext j
  have he := hcoef j
  constructor
  · intro ha; by_contra hb; simp [f,ha,hb] at he
  · intro hb; by_contra ha; simp [f,ha,hb] at he

private theorem interval_pair (z : J→ℝ) (hi : Function.Injective z) (hn : 1<Fintype.card J)
    {a b : ℝ} (hz : ∀ j, z j∈Set.Icc a b) :
    ∃ i j, i≠j ∧ |z i-z j| * ((Fintype.card J:ℝ)-1) ≤ b-a := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hn
  let P := (univ : Finset (J×J)).filter fun p => p.1≠p.2
  let d (p : J×J) := |z p.1-z p.2|
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image d ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  have hne := (mem_filter.mp hp).2
  have hpos : 0<d p := abs_pos.mpr (sub_ne_zero.mpr (hi.ne hne))
  let S := univ.image z
  have hsep (x) (hx : x∈S) (y) (hy : y∈S) (hxy : x≠y) : d p≤|x-y| := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact hmin (u,v) (mem_filter.mpr ⟨mem_univ _,fun he => hxy (congrArg z he)⟩)
  have hI (x) (hx : x∈S) : x∈Set.Icc a b := by obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact hz j
  have hcount := card_le_of_separated_of_subset_Icc hpos ((hz i).1.trans (hz i).2) S hsep hI
  rw [show S.card=Fintype.card J from (card_image_of_injective _ hi).trans card_univ] at hcount
  have hh := (le_div_iff₀ hpos).mp (show (Fintype.card J:ℝ)-1≤(b-a)/d p by linarith only [hcount])
  exact ⟨p.1,p.2,hne,(mul_comm ..).trans_le hh⟩

/-- Each pair of distinct balanced subset sums gives a nonzero linear form.
The nearest such sums resolve the common window on its inverse binomial scale. -/
theorem subset_spacing (z : J → ℝ) (hi : LinearIndependent ℚ z) {v R : ℝ}
    (hz : ∀ j, z j∈Set.Icc (v-R) (v+R)) (m : ℕ) (hn : 1<(Fintype.card J).choose m) :
    ∃ A B : Finset J, A.card=m ∧ B.card=m ∧
      (∑ j∈A, z j)≠(∑ j∈B, z j) ∧
      |(∑ j∈A, z j)-(∑ j∈B, z j)| * (((Fintype.card J).choose m:ℝ)-1)≤2*m*R := by
  let F := (univ : Finset J).powersetCard m
  let f (A : F) := ∑ j∈A.val, z j
  have hcard : Fintype.card F=(Fintype.card J).choose m := by simp only [Fintype.card_coe,F,card_powersetCard,card_univ]
  have hm (A : F) : A.val.card=m := (mem_powersetCard.mp A.property).2
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (subset_sum_injective z hi h)
  have hb (A : F) : f A∈Set.Icc (m*(v-R)) (m*(v+R)) := by
    constructor
    · simpa only [sum_const,nsmul_eq_mul,hm] using sum_le_sum (s:=A.val) (fun j _ => (hz j).1)
    · simpa only [sum_const,nsmul_eq_mul,hm] using sum_le_sum (s:=A.val) (fun j _ => (hz j).2)
  obtain ⟨A,B,hne,hh⟩ := interval_pair f hf (hcard ▸ hn) hb
  rw [hcard] at hh
  exact ⟨A.val,B.val,hm A,hm B,hf.ne hne,hh.trans_eq (by ring)⟩

#print axioms subset_spacing
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
