import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.PhysicalRank

/-! # Distinct values in a selected part of the relative circuit spectrum -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
open SpectralJets.SelectedDates.RelativeMultiplicity
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

/-- On every nonzero-date relative spectrum, each collection of levels
requires at least its cardinality divided by 16g+3 distinct eigenvalues.
The set of levels, the date and the g-gate circuit may all be selected together. -/
theorem gaussian_distinct_relative_phases :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      ∀ v : ℝ, v≠0 → let U := unitaryEvolution H v
        ∀ (C : TwoQubitCircuit K) (z : ℂ), ‖z‖=1 →
          ∀ (V : unitary (Reg K)) (u : Bits K → ℂ),
            star V.val*(U*star (z • C.eval.val))*V.val=diagonal u →
            ∀ S : Finset (Bits K), S.card ≤ (C.gateCount*16+3)*(S.image u).card := by
  classical
  filter_upwards [gaussian_all_date_circuit_multiplicity] with ω hw k
  intro K H v hv U C z hz V u hd S
  have hzu : z∈unitary ℂ := by
    have he : star z*z=1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
    exact Unitary.mem_iff.mpr ⟨he,(mul_comm ..).trans he⟩
  let Q : unitary (Reg K) := ⟨z • C.eval.val,Unitary.smul_mem_of_mem hzu C.eval.2⟩
  let φ := Unitary.conjStarAlgAut ℂ (Reg K) V
  have hd' : φ.symm (U*star Q.val)=diagonal u := hd
  have hR : φ (diagonal u)=U*star Q.val := by rw [←hd',StarAlgEquiv.apply_symm_apply]
  apply card_le_mul_card_image
  intro a _
  let d (i : Bits K) := u i-a
  have hdiag : diagonal d=diagonal u-a • (1 : Reg K) := by
    calc diagonal d = diagonal u-diagonal (fun _ => a) := (diagonal_sub u _).symm
         _ = _ := by
           rw [←diagonal_one',←diagonal_smul]
           congr 2
           funext i
           simp
  have hprod : φ (diagonal d)*Q.val=U-(a*z) • C.eval.val := by
    rw [hdiag,map_sub,map_smul,map_one,hR,Matrix.sub_mul,Matrix.mul_assoc,
      (Unitary.mem_iff.mp Q.2).1,mul_one,Matrix.smul_mul,one_mul]
    exact congrArg (U-·) (smul_smul a z C.eval.val)
  have hr : (U-(a*z) • C.eval.val).rank ≤ (diagonal d).rank := by
    rw [←hprod]
    change (V.val*diagonal d*star V.val*Q.val).rank ≤ _
    exact (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans (rank_mul_le_right ..))
  have hfull := (hw k v hv C).1 (a*z)
  change 2^K-2 ≤ C.gateCount*16+1+(U-(a*z) • C.eval.val).rank at hfull
  rw [rank_diagonal,Fintype.card_subtype] at hr
  simp only [d,sub_ne_zero] at hr
  have hsum := card_filter_add_card_filter_not (s:=univ) (fun i : Bits K => u i=a)
  simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hsum
  have hsub : (S.filter (fun i => u i=a)).card ≤ (univ.filter (fun i => u i=a)).card :=
    card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have htotal : (univ.filter (fun i => u i=a)).card+(U-(a*z) • C.eval.val).rank ≤ 2^K := by
    apply (Nat.add_le_add_left hr _).trans
    convert hsum.le using 1
  omega

#print axioms gaussian_distinct_relative_phases
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
