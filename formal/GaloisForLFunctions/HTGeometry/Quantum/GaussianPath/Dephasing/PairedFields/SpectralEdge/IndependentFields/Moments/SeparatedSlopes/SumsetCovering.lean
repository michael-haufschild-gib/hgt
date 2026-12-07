import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.SeparatedSlopes.ExcitationGas

/-! # A covering lower bound for the independent-field moment

Split the order-q multiset sums of the level vectors into classes of
squared diameter at most D. Pairs in one class are damped by at most
e^{-L²D/2}, and by Cauchy–Schwarz the moment is at least e^{-L²D/2} divided
by the number of classes. Level vectors in a box of dimension d therefore
have moment at least e^{-d/2}/(2⌈qXL⌉+1)^d: the moment cannot fall below
the reciprocal covering number of the q-fold sumset at scale 1/L. -/

open Finset Real
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The moment is at least e^{-L²D/2} over the number of classes, when
multisets of one class have sums at squared distance at most D. -/
theorem slopeMoment_ge_classes {C : Type*} [DecidableEq C] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i=1) (v : J → I → ℝ) (q : ℕ) (L D : ℝ) (cls : (I → ℕ) → C)
    (hcls : ∀ p ∈ (univ : Finset I).piAntidiag q, ∀ k ∈ (univ : Finset I).piAntidiag q,
      cls p=cls k → ∑ l, (slopeDifference v p k l)^2 ≤ D) :
    exp (-(L^2*D)/2)/(((univ : Finset I).piAntidiag q).image cls).card ≤ slopeMoment w v q L := by
  let a (p : I → ℕ) : ℝ := (Nat.multinomial univ p:ℝ)*∏ i, w i^p i
  have ha (p : I → ℕ) : 0 ≤ a p :=
    mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (hw i) _)
  have hW (p k : I → ℕ) : fidelityReplicaMultiplicityWeight w p k=a p*a k := by
    unfold fidelityReplicaMultiplicityWeight
    dsimp only [a]
    ring
  -- mass of one class
  let A (c : C) : ℝ := ∑ p ∈ (univ : Finset I).piAntidiag q, if cls p=c then a p else 0
  have hA : (∑ c ∈ ((univ : Finset I).piAntidiag q).image cls, A c)^2=1 := by
    have h1 : (∑ c ∈ ((univ : Finset I).piAntidiag q).image cls, A c)=
        ∑ p ∈ (univ : Finset I).piAntidiag q, a p := by
      dsimp only [A]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [sum_ite_eq _ (cls p) fun _ => a p,if_pos (mem_image_of_mem cls hp)]
    have h2 := sum_fidelityReplicaMultiplicityWeight_eq_one w q hsum
    simp only [hW] at h2
    rw [h1,sq,sum_mul_sum]
    exact h2
  have hcs : (1:ℝ) ≤ (((univ : Finset I).piAntidiag q).image cls).card*
      ∑ c ∈ ((univ : Finset I).piAntidiag q).image cls, (A c)^2 := by
    rw [←hA]
    exact sq_sum_le_card_mul_sum_sq
  -- the squared class masses are the mass of pairs in a common class
  have hpair : (∑ c ∈ ((univ : Finset I).piAntidiag q).image cls, (A c)^2)=
      ∑ p ∈ (univ : Finset I).piAntidiag q, ∑ k ∈ (univ : Finset I).piAntidiag q,
        if cls p=cls k then a p*a k else 0 := by
    have h1 (c : C) : (A c)^2=∑ p ∈ (univ : Finset I).piAntidiag q,
        ∑ k ∈ (univ : Finset I).piAntidiag q,
          (if cls p=c then a p else 0)*(if cls k=c then a k else 0) := by
      rw [sq]
      dsimp only [A]
      rw [sum_mul_sum]
    simp only [h1]
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single_of_mem (cls p) (mem_image_of_mem cls hp)]
    · by_cases h : cls p=cls k
      · rw [if_pos rfl,if_pos h.symm,if_pos h]
      · rw [if_pos rfl,if_neg fun h' => h h'.symm,if_neg h,mul_zero]
    · intro c _ hc
      rw [if_neg fun h' => hc h'.symm,zero_mul]
  have hE : 0 ≤ exp (-(L^2*D)/2) := (exp_pos _).le
  have hlow : exp (-(L^2*D)/2)*∑ c ∈ ((univ : Finset I).piAntidiag q).image cls, (A c)^2 ≤
      slopeMoment w v q L := by
    unfold slopeMoment
    rw [hpair,mul_sum]
    apply sum_le_sum
    intro p hp
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [hW]
    by_cases h : cls p=cls k
    · rw [if_pos h,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha p) (ha k))
      apply exp_le_exp.mpr
      have he : (∑ l, (L*slopeDifference v p k l)^2)=L^2*∑ l, (slopeDifference v p k l)^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (hcls p hp k hk h) (sq_nonneg L)]
    · rw [if_neg h,mul_zero]
      exact mul_nonneg (mul_nonneg (ha p) (ha k)) (exp_pos _).le
  have hsq : 0 ≤ ∑ c ∈ ((univ : Finset I).piAntidiag q).image cls, (A c)^2 :=
    sum_nonneg fun c _ => sq_nonneg _
  refine le_trans ?_ hlow
  rcases Nat.eq_zero_or_pos (((univ : Finset I).piAntidiag q).image cls).card with h0 | h0
  · rw [h0,Nat.cast_zero,div_zero]
    exact mul_nonneg hE hsq
  · rw [div_le_iff₀ (Nat.cast_pos.mpr h0)]
    have h3 := mul_le_mul_of_nonneg_left hcs hE
    rw [mul_one] at h3
    exact h3.trans_eq (by ring)

/-- No family of level vectors has moment below the reciprocal number of
order-q multisets of levels. -/
theorem slopeMoment_ge_count {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (v : J → I → ℝ) (q : ℕ) (L : ℝ) :
    1/(((univ : Finset I).piAntidiag q).card:ℝ) ≤ slopeMoment w v q L := by
  have h := slopeMoment_ge_classes hw hsum v q L 0 id (fun p _ k _ hpk => by
    have hpk' : p=k := hpk
    subst hpk'
    simp [slopeDifference])
  simpa using h

/-- Level vectors with entries bounded by X in card J coordinates. The
q-fold sums fall into at most (2⌈qXL⌉+1)^{card J} cells of side 1/L. -/
theorem slopeMoment_ge_box {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (v : J → I → ℝ) (q : ℕ) {L X : ℝ} (hL : 0<L) (hX : ∀ l i, |v l i| ≤ X) :
    exp (-(Fintype.card J:ℝ)/2)/((2*⌈q*X*L⌉₊+1:ℕ):ℝ)^Fintype.card J ≤ slopeMoment w v q L := by
  classical
  let cls (p : I → ℕ) : J → ℤ := fun l => ⌊L*replicaMultiplicityEnergy (v l) p⌋
  have hsame : ∀ p ∈ (univ : Finset I).piAntidiag q, ∀ k ∈ (univ : Finset I).piAntidiag q,
      cls p=cls k → ∑ l, (slopeDifference v p k l)^2 ≤ (Fintype.card J:ℝ)/L^2 := by
    intro p _ k _ h
    have hl (l : J) : (slopeDifference v p k l)^2 ≤ 1/L^2 := by
      have hfl : ⌊L*replicaMultiplicityEnergy (v l) p⌋=⌊L*replicaMultiplicityEnergy (v l) k⌋ :=
        congrFun h l
      have habs := Int.abs_sub_lt_one_of_floor_eq_floor hfl
      have hd : L*replicaMultiplicityEnergy (v l) p-L*replicaMultiplicityEnergy (v l) k=
          L*slopeDifference v p k l := by
        unfold slopeDifference
        ring
      rw [hd] at habs
      have hb := abs_le.mp habs.le
      have h2 : (L*slopeDifference v p k l)^2 ≤ 1 := by nlinarith only [hb.1,hb.2]
      rw [le_div_iff₀ (by positivity)]
      linarith only [h2,mul_pow L (slopeDifference v p k l) 2]
    calc
      (∑ l, (slopeDifference v p k l)^2) ≤ ∑ _l : J, 1/L^2 := sum_le_sum fun l _ => hl l
      _ = (Fintype.card J:ℝ)/L^2 := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        ring
  have hmain := slopeMoment_ge_classes hw hsum v q L ((Fintype.card J:ℝ)/L^2) cls hsame
  have hexp : exp (-(L^2*((Fintype.card J:ℝ)/L^2))/2)=exp (-(Fintype.card J:ℝ)/2) := by
    congr 1
    field_simp
  rw [hexp] at hmain
  refine le_trans ?_ hmain
  have himg : ((univ : Finset I).piAntidiag q).image cls ⊆
      Fintype.piFinset fun _ : J => Icc (-(⌈q*X*L⌉₊:ℤ)) ⌈q*X*L⌉₊ := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    rw [Fintype.mem_piFinset]
    intro l
    have hq : (∑ i, (p i:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hp).1
    have hP0 : |replicaMultiplicityEnergy (v l) p| ≤ q*X := by
      unfold replicaMultiplicityEnergy
      calc
        |∑ i, (p i:ℝ)*v l i| ≤ ∑ i, |(p i:ℝ)*v l i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (p i:ℝ)*X := sum_le_sum fun i _ => by
          rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hX l i) (Nat.cast_nonneg _)
        _ = q*X := by rw [←sum_mul,hq]
    have hP : |L*replicaMultiplicityEnergy (v l) p| ≤ (⌈q*X*L⌉₊:ℝ) := by
      rw [abs_mul,abs_of_pos hL]
      calc
        L*|replicaMultiplicityEnergy (v l) p| ≤ L*(q*X) := mul_le_mul_of_nonneg_left hP0 hL.le
        _ = q*X*L := by ring
        _ ≤ _ := Nat.le_ceil _
    have hb := abs_le.mp hP
    rw [mem_Icc]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      exact hb.1
    · have hfl : ((⌊L*replicaMultiplicityEnergy (v l) p⌋:ℤ):ℝ) ≤ ((⌈q*X*L⌉₊:ℤ):ℝ) := by
        push_cast
        exact (Int.floor_le _).trans hb.2
      exact_mod_cast hfl
  have hcard : ((((univ : Finset I).piAntidiag q).image cls).card:ℝ) ≤
      ((2*⌈q*X*L⌉₊+1:ℕ):ℝ)^Fintype.card J := by
    have h1 := card_le_card himg
    rw [Fintype.card_piFinset,prod_const,card_univ,Int.card_Icc] at h1
    have h2 : ((⌈q*X*L⌉₊:ℤ)+1-(-(⌈q*X*L⌉₊:ℤ))).toNat=2*⌈q*X*L⌉₊+1 := by omega
    rw [h2] at h1
    exact_mod_cast h1
  have hne : 0<(((univ : Finset I).piAntidiag q).image cls).card := by
    rw [card_pos,image_nonempty]
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have h1 := sum_fidelityReplicaMultiplicityWeight_eq_one w q hsum
    simp only [hem,sum_empty] at h1
    exact zero_ne_one h1
  exact div_le_div_of_nonneg_left (exp_pos _).le (Nat.cast_pos.mpr hne) hcard

/-- Level vectors that are a C-Lipschitz image of a family in card J'
bounded coordinates: the covering number is that of the low-dimensional
family. -/
theorem slopeMoment_ge_of_image {J' : Type*} [Fintype J'] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i=1) (v : J → I → ℝ) (y : J' → I → ℝ) (q : ℕ) {L C X : ℝ} (hL : 0<L)
    (hC : 0 ≤ C) (hX : ∀ j i, |y j i| ≤ X)
    (hlip : ∀ p ∈ (univ : Finset I).piAntidiag q, ∀ k ∈ (univ : Finset I).piAntidiag q,
      ∑ l, (slopeDifference v p k l)^2 ≤ C^2*∑ j, (slopeDifference y p k j)^2) :
    exp (-(Fintype.card J':ℝ)/2)/((2*⌈q*(C*X)*L⌉₊+1:ℕ):ℝ)^Fintype.card J' ≤
      slopeMoment w v q L := by
  have hbox := slopeMoment_ge_box hw hsum (fun j i => C*y j i) q hL (X:=C*X)
    (fun j i => by rw [abs_mul,abs_of_nonneg hC]; exact mul_le_mul_of_nonneg_left (hX j i) hC)
  refine hbox.trans (slopeMoment_mono hw (fun j i => C*y j i) v q L ?_)
  intro p hp k hk
  have hsc (j : J') : slopeDifference (fun j i => C*y j i) p k j=C*slopeDifference y p k j := by
    unfold slopeDifference replicaMultiplicityEnergy
    rw [mul_sub,mul_sum,mul_sum]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  calc
    (∑ l, (slopeDifference v p k l)^2) ≤ C^2*∑ j, (slopeDifference y p k j)^2 := hlip p hp k hk
    _ = ∑ j, (slopeDifference (fun j i => C*y j i) p k j)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hsc]; ring

/-- Level vectors on one line, v_i = c + y_i u: the moment decays no
faster than 1/L. This is the single-dilation obstruction in moment form. -/
theorem slopeMoment_ge_line {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (v : J → I → ℝ) (u c : J → ℝ) (y : I → ℝ) (hv : ∀ l i, v l i=c l+u l*y i) (q : ℕ)
    {L X : ℝ} (hL : 0<L) (hX : ∀ i, |y i| ≤ X) :
    exp (-1/2)/((2*⌈q*(√(∑ l, (u l)^2)*X)*L⌉₊+1:ℕ):ℝ) ≤ slopeMoment w v q L := by
  have h := slopeMoment_ge_of_image (J':=Unit) hw hsum v (fun _ => y) q hL
    (Real.sqrt_nonneg (∑ l, (u l)^2)) (fun _ i => hX i) (by
      intro p hp k hk
      have hp' : (∑ i, (p i:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hp).1
      have hk' : (∑ i, (k i:ℝ))=q := by exact_mod_cast (mem_piAntidiag.mp hk).1
      have hd (l : J) : slopeDifference v p k l=u l*slopeDifference (fun _ : Unit => y) p k () := by
        unfold slopeDifference replicaMultiplicityEnergy
        simp only [hv,mul_add,sum_add_distrib,←sum_mul,hp',hk']
        rw [mul_sub,mul_sum,mul_sum]
        have e1 : (∑ i, (p i:ℝ)*(u l*y i))=∑ i, u l*((p i:ℝ)*y i) :=
          sum_congr rfl fun i _ => by ring
        have e2 : (∑ i, (k i:ℝ)*(u l*y i))=∑ i, u l*((k i:ℝ)*y i) :=
          sum_congr rfl fun i _ => by ring
        rw [e1,e2]
        ring
      have hU : (∑ j : Unit, (slopeDifference (fun _ : Unit => y) p k j)^2)=
          (slopeDifference (fun _ : Unit => y) p k ())^2 := Fintype.sum_unique _
      rw [Real.sq_sqrt (sum_nonneg fun l _ => sq_nonneg _),hU,sum_mul]
      exact (sum_congr rfl fun l _ => by rw [hd]; ring).le)
  simpa using h

#print axioms slopeMoment_ge_classes
#print axioms slopeMoment_ge_count
#print axioms slopeMoment_ge_box
#print axioms slopeMoment_ge_of_image
#print axioms slopeMoment_ge_line
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge