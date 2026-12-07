import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SignalSums

/-!
# Moves of reflections on disjoint windows add up

A reflection is a Hermitian unitary. If c and c' are reflections with
‖c' - c‖ ≤ 1 and d = c' - c, then c'² = 1 gives [c, d] = 2cd + d², so

  ‖c' - c‖ ≤ ‖[c, c' - c]‖.

For reflections c_j, c'_j on pairwise disjoint windows the commutators with
contractions add up to at most twice the norm of the sum, hence

  ∑_j ‖c'_j - c_j‖ ≤ 2 ‖∑_j (c'_j - c_j)‖:

the moves cannot cancel between windows. (For general Hermitian operators
they can: scalars of opposite signs.)

Let X be self-adjoint within e of ∑ c_j and let a unitary P carry X to an
operator within e of ∑ c'_j. If ‖1 - P‖² ≤ 2(1-δ), the rotation law near the
symmetry 1 bounds ‖X - P X P*‖² by the commutator of X with its image, which
is a sum over windows of size at most 2 ∑ ‖c'_j - c_j‖. With
8e + 2e(2m+e) ≤ 1 for m windows,

  δ ∑_j ‖c'_j - c_j‖ ≤ 3π²,

independently of the number of windows.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
variable {K : ℕ}

/-- A Hermitian matrix with square one is unitary. -/
theorem reflection_mem_unitary {c : Reg K} (hc : c.IsHermitian) (hc2 : c*c=1) :
    c ∈ unitary (Reg K) := by
  have hs : star c=c := hc.isSelfAdjoint.star_eq
  exact Unitary.mem_iff.mpr ⟨by rw [hs,hc2],by rw [hs,hc2]⟩

/-- Two reflections at distance at most one: the commutator of one with
their difference is at least their distance. -/
theorem reflection_move_le_commutator {c c' : Reg K} (hc : c.IsHermitian) (hc2 : c*c=1)
    (hc2' : c'*c'=1) (hd : ‖c'-c‖ ≤ 1) : ‖c'-c‖ ≤ ‖c*(c'-c)-(c'-c)*c‖ := by
  obtain ⟨d,hdd⟩ : ∃ d : Reg K, d=c'-c := ⟨_,rfl⟩
  rw [←hdd] at hd ⊢
  have hcu := reflection_mem_unitary hc hc2
  have hc' : c'=c+d := by
    rw [hdd]
    abel
  -- c² = c'² = 1 gives dc = -cd - d²
  have hsq : 1+c*d+(d*c+d*d)=1 := by
    have h : (c+d)*(c+d)=1 := by
      rw [←hc']
      exact hc2'
    rwa [add_mul,mul_add,mul_add,hc2] at h
  have hrel : d*c= -(c*d)-d*d := calc
    d*c=(1+c*d+(d*c+d*d))-1-c*d-d*d := by abel
    _ = -(c*d)-d*d := by
      rw [hsq]
      abel
  have he : c*d-d*c=(2:ℂ) • (c*d)+d*d := by
    rw [hrel,two_smul]
    abel
  have hn : ‖(2:ℂ) • (c*d)‖=2*‖d‖ := by
    rw [norm_smul,CStarRing.norm_mem_unitary_mul _ hcu]
    norm_num
  have h1 := norm_sub_norm_le ((2:ℂ) • (c*d)) (-(d*d))
  rw [sub_neg_eq_add,norm_neg,←he,hn] at h1
  have h2 := norm_mul_le d d
  have h3 := mul_le_mul_of_nonneg_left hd (norm_nonneg d)
  linarith only [h1,h2,h3]

section Windows
variable {C : Type*} [DecidableEq C] (S : C → Finset (Fin K))
  (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (c c' : C → Reg K)
  (hc : ∀ j, (c j).IsHermitian) (hc2 : ∀ j, c j*c j=1)
  (hc' : ∀ j, (c' j).IsHermitian) (hc2' : ∀ j, c' j*c' j=1)
  (hcS : ∀ j, IsSiteSupported (S j) (c j)) (hcS' : ∀ j, IsSiteSupported (S j) (c' j))
  (hd : ∀ j, ‖c' j-c j‖ ≤ 1)
include hdisj hc hc2 hc' hc2' hcS hcS' hd

/-- **Moves of reflections add up.** For reflections on pairwise disjoint
windows, the sum of the distances ‖c'_j - c_j‖ is at most twice the norm of
the sum of the differences. -/
theorem sum_reflection_moves_le (t : Finset C) :
    ∑ j ∈ t, ‖c' j-c j‖ ≤ 2*‖∑ j ∈ t, (c' j-c j)‖ := by
  have hdS (j : C) : IsSiteSupported (S j) (c' j-c j) := by
    rw [sub_eq_add_neg]
    exact (hcS' j).add (hcS j).neg
  have h : ∑ j ∈ t, ‖c j*(c' j-c j)-(c' j-c j)*c j‖ ≤ 2*1*‖∑ j ∈ t, (c' j-c j)‖ :=
    sum_norm_commutator_le S hdisj (fun j => c' j-c j) (fun j => (hc' j).sub (hc j)) hdS c
      (fun j => (CStarRing.norm_of_mem_unitary (reflection_mem_unitary (hc j) (hc2 j))).le) t
  have h0 : ∑ j ∈ t, ‖c' j-c j‖ ≤ ∑ j ∈ t, ‖c j*(c' j-c j)-(c' j-c j)*c j‖ :=
    sum_le_sum fun j _ => reflection_move_le_commutator (hc j) (hc2 j) (hc2' j) (hd j)
  linarith only [h,h0]

/-- **Reflections cannot be folded.** Let X be self-adjoint within e of the
sum of the reflections c_j, and let the unitary P carry X to an operator
within e of the sum of the reflections c'_j of the same windows. If
‖1 - P‖² ≤ 2(1-δ) and 8e + 2e(2m+e) ≤ 1 for m windows, the total move of the
reflections is at most 3π²/δ. -/
theorem reflection_fold_bound (t : Finset C) (X : selfAdjoint (Reg K)) {P : Reg K}
    (hP : P ∈ unitary (Reg K)) {e δ : ℝ} (hX : ‖X.val-∑ j ∈ t, c j‖ ≤ e)
    (hX' : ‖P*X.val*star P-∑ j ∈ t, c' j‖ ≤ e) (hδ : 0 ≤ δ)
    (hfit : ‖1-P‖^2 ≤ 2*(1-δ)) (he : 8*e+2*e*(2*(t.card:ℝ)+e) ≤ 1) :
    δ*∑ j ∈ t, ‖c' j-c j‖ ≤ 3*π^2 := by
  classical
  have hadd0 := sum_reflection_moves_le S hdisj c c' hc hc2 hc' hc2' hcS hcS' hd t
  obtain ⟨Y,hY⟩ : ∃ Y : Reg K, Y=∑ j ∈ t, c j := ⟨_,rfl⟩
  obtain ⟨Y',hY'⟩ : ∃ Y' : Reg K, Y'=∑ j ∈ t, c' j := ⟨_,rfl⟩
  obtain ⟨X',hXd⟩ : ∃ X' : Reg K, X'=P*X.val*star P := ⟨_,rfl⟩
  obtain ⟨N,hN⟩ : ∃ N : ℝ, N=∑ j ∈ t, ‖c' j-c j‖ := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D : ℝ, D=‖X.val-X'‖ := ⟨_,rfl⟩
  rw [←hY] at hX
  rw [←hXd,←hY'] at hX'
  rw [←hN] at hadd0 ⊢
  have he0 : 0 ≤ e := (norm_nonneg _).trans hX
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact sum_nonneg fun j _ => norm_nonneg _
  have hm : (0:ℝ) ≤ t.card := Nat.cast_nonneg _
  have hdS (j : C) : IsSiteSupported (S j) (c' j-c j) := by
    rw [sub_eq_add_neg]
    exact (hcS' j).add (hcS j).neg
  have hcn (j : C) : ‖c j‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary (reflection_mem_unitary (hc j) (hc2 j))).le
  have hcn' (j : C) : ‖c' j‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary (reflection_mem_unitary (hc' j) (hc2' j))).le
  have hYn : ‖Y‖ ≤ t.card := by
    rw [hY]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hcn j).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
  have hYn' : ‖Y'‖ ≤ t.card := by
    rw [hY']
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hcn' j).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
  have hXn' : ‖X'‖ ≤ t.card+e := by
    have h := norm_add_le (X'-Y') Y'
    rw [sub_add_cancel] at h
    linarith only [h,hX',hYn']
  have hsum : Y'-Y=∑ j ∈ t, (c' j-c j) := by
    rw [hY,hY',sum_sub_distrib]
  -- the total move is controlled by the distance of X from its image
  have hYD : ‖Y'-Y‖ ≤ D+2*e := by
    have e1 : Y'-Y=(Y'-X')+(X'-X.val)+(X.val-Y) := by abel
    have h := norm_add₃_le (a := Y'-X') (b := X'-X.val) (c := X.val-Y)
    rw [←e1,norm_sub_rev Y' X',norm_sub_rev X' X.val,←hD] at h
    linarith only [h,hX,hX']
  have hN2 : N ≤ 2*D+4*e := by
    rw [←hsum] at hadd0
    linarith only [hadd0,hYD]
  -- the commutator of the two sums is a sum over windows
  have hcross (j : C) (hj : j ∈ t) :
      Y*(c' j-c j)-(c' j-c j)*Y=c j*(c' j-c j)-(c' j-c j)*c j := by
    have hrest : Commute (∑ i ∈ t.erase j, c i) (c' j-c j) :=
      Commute.sum_left _ _ _ fun i hi =>
        commute_of_isSiteSupported_disjoint (hdisj i j (ne_of_mem_erase hi)) (hcS i) (hdS j)
    have hsplit : Y=c j+∑ i ∈ t.erase j, c i := by
      rw [hY]
      exact (Finset.add_sum_erase t c hj).symm
    rw [hsplit,add_mul,mul_add,hrest.eq]
    abel
  have hcomm : Y*Y'-Y'*Y=∑ j ∈ t, (c j*(c' j-c j)-(c' j-c j)*c j) := by
    have e1 : Y*Y'-Y'*Y=Y*(Y'-Y)-(Y'-Y)*Y := by
      rw [mul_sub,sub_mul]
      abel
    rw [e1,hsum,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun j hj => hcross j hj
  have hcn2 : ‖Y*Y'-Y'*Y‖ ≤ 2*N := by
    rw [hcomm,hN,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have h := (norm_sub_le (c j*(c' j-c j)) ((c' j-c j)*c j)).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h' := mul_le_mul_of_nonneg_right (hcn j) (norm_nonneg (c' j-c j))
    linarith only [h,h']
  -- replacing the sums by X and its image costs 2e(2m+e)
  have hXX : ‖X.val*X'-X'*X.val‖ ≤ 2*N+2*e*(2*(t.card:ℝ)+e) := by
    have e1 : X.val*X'-X'*X.val=
        (Y*Y'-Y'*Y)+((X.val-Y)*X'-X'*(X.val-Y))+(Y*(X'-Y')-(X'-Y')*Y) := by noncomm_ring
    have h1 := norm_add₃_le (a := Y*Y'-Y'*Y) (b := (X.val-Y)*X'-X'*(X.val-Y))
      (c := Y*(X'-Y')-(X'-Y')*Y)
    rw [←e1] at h1
    have h2 := (norm_sub_le ((X.val-Y)*X') (X'*(X.val-Y))).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h3 := (norm_sub_le (Y*(X'-Y')) ((X'-Y')*Y)).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have h4 := mul_le_mul hX hXn' (norm_nonneg _) he0
    have h5 := mul_le_mul hYn hX' (norm_nonneg _) hm
    linarith only [h1,h2,h3,h4,h5,hcn2]
  -- rotation near the identity
  have hrot : 4*(1-‖1-P‖^2/2)*‖X.val-P*X.val*star P‖^2 ≤
      π^2*‖X.val*(P*X.val*star P)-P*X.val*star P*X.val‖ :=
    symmetry_rotation X (one_mem _) hP (by rw [one_mul,mul_one])
  rw [←hXd,←hD] at hrot
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact norm_nonneg _
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith only [hfit] : 4*δ ≤ 4*(1-‖1-P‖^2/2)) (sq_nonneg D)
  have h2 := mul_le_mul_of_nonneg_left hXX (sq_nonneg π)
  have hkey : 4*δ*D^2 ≤ π^2*(2*N+2*e*(2*(t.card:ℝ)+e)) := by linarith only [h1,hrot,h2]
  have hδ1 : δ ≤ 1 := by linarith only [hfit,sq_nonneg ‖1-P‖]
  have he8 : e ≤ 1/8 := by nlinarith only [he,mul_nonneg he0 hm,sq_nonneg e]
  have hπ : 1 ≤ π^2 := by nlinarith only [pi_gt_three]
  rcases le_or_gt D 1 with hD1 | hD1
  · have h3 := mul_le_mul_of_nonneg_right hδ1 hN0
    linarith only [h3,hN2,hD1,he8,hπ]
  · have h3 : 4*δ*D^2 ≤ π^2*(4*D+1) := by
      have h4 := mul_le_mul_of_nonneg_left
        (by linarith only [hN2,he] : 2*N+2*e*(2*(t.card:ℝ)+e) ≤ 4*D+1) (sq_nonneg π)
      linarith only [hkey,h4]
    have h5 : δ*D ≤ 5*π^2/4 := by
      by_contra hlt
      push Not at hlt
      have h6 := mul_lt_mul_of_pos_right hlt (by linarith only [hD1] : 0 < D)
      have h7 : 0 < π^2*(D-1) := mul_pos (by positivity) (by linarith only [hD1])
      nlinarith only [h6,h3,h7]
    have h8 := mul_le_mul_of_nonneg_right hδ1 he0
    have h9 := mul_le_mul_of_nonneg_left hN2 hδ
    linarith only [h5,h8,h9,he8,hπ]

end Windows

#print axioms sum_reflection_moves_le
#print axioms reflection_fold_bound
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
