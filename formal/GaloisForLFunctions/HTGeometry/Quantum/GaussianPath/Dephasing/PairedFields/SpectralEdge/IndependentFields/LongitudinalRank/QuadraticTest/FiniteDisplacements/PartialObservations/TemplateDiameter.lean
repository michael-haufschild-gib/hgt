import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.GapMotion

/-! # Resolution of one missing field from a trimmed observation of the energies -/

open Finset Filter MeasureTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

/-- The same real template may be translated by a different phase and
may lose different levels at the two observations. Agreement still bounds
the original time times the change in the unobserved longitudinal field. -/
theorem gaussian_template_diameter :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let h := (pathPauliDisorderShell ω n).ofLp
      ∀ (v : Fin (n+2)) (d : ℝ), |d|≤1/K^16 →
        let E := energy h
        let F := energy (shift h (.inl (v,2)) d)
        ∀ (m : (Fin (n+2)→Bool)→ℝ) (t t' p p' A : ℝ) (T S : Finset (Fin (n+2)→Bool)),
          (T.card:ℝ)≤D/(2*K^17) → (S.card:ℝ)≤D/(2*K^17) → 0≤A →
          (∀ i∉T, |t*E i-m i-p|≤A) → (∀ i∉S, |t'*F i-m i-p'|≤A) →
          |d*t|≤8*(4*A+1)*K^17 := by
  classical
  filter_upwards [gaussian_unwrapped_gap_motion] with ω hω
  filter_upwards [hω] with n hn
  intro K D h v d hd E F m t t' p p' A T S hT hS hA ht hu
  by_contra! hbig
  have hd₀ : d≠0 := by
    intro he
    rw [he,zero_mul,abs_zero] at hbig
    exact (show 0≤8*(4*A+1)*K^17 by dsimp only [K]; positivity).not_gt hbig
  have hcount : ((T∪S).card:ℝ)≤D/K^17 := by
    have hc : ((T∪S).card:ℝ)≤(T.card:ℝ)+(S.card:ℝ) := by exact_mod_cast card_union_le T S
    exact hc.trans ((add_le_add hT hS).trans_eq (by ring))
  obtain ⟨i,hi,j,hj,hm⟩ := hn v d hd₀ hd t t' (4*A) (by positivity) hbig (T∪S) hcount
  have hh (l) (hl : l∈(T∪S)ᶜ) : |(t'*F l-m l-p')-(t*E l-m l-p)|≤A+A := by
    have hab := not_or.mp (fun hh => mem_compl.mp hl (mem_union.mpr hh))
    exact (abs_sub ..).trans (add_le_add (hu l hab.2) (ht l hab.1))
  have he : t'*(F i-F j)-t*(E i-E j)=((t'*F i-m i-p')-(t*E i-m i-p))-
      ((t'*F j-m j-p')-(t*E j-m j-p)) := by ring
  apply hm.not_ge
  rw [he]
  exact (abs_sub ..).trans ((add_le_add (hh i hi) (hh j hj)).trans_eq (by ring))

#print axioms gaussian_template_diameter
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
