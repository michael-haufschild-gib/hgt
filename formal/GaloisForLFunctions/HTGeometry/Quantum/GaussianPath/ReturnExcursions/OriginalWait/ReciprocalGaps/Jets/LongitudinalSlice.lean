import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SpinExtension.DirectedBond.Gaussian.AmbientPacket
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.OnsiteJacobian

/-! # Lifting the longitudinal onsite pencil to physical Pauli coordinates -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets SpectralJets.SpinExtension.DirectedBond Filter Topology Matrix
open scoped Matrix.Norms.Elementwise
variable {D n m : ℕ}
local notation "M" => Matrix (Fin D) (Fin D) ℂ

/-- One ambient simple-spectrum chart agrees with the entire sparse chart as germs.
Every mixed reciprocal difference therefore survives passage to physical coordinates. -/
theorem lift_reciprocals (P : Fin m→M) (x : Controls m) (ι : Fin n→Fin m)
    (f : Fin D → Controls n→ℂ) (hi : Function.Injective (fun l => f l 0))
    (hf : ∀ l, AnalyticAt ℂ (f l) 0 ∧ ∀ᶠ y in 𝓝 0,
      matrixCharpolyRelation (synthesis P (embed x ι y),f l y)=0) :
    ∃ F : Fin D → Controls m→ℂ, Function.Injective (fun l => F l x) ∧
      (∀ l, AnalyticAt ℂ (F l) x ∧ ∀ᶠ z in 𝓝 x, matrixCharpolyRelation (synthesis P z,F l z)=0) ∧
      ∀ a b w, mixed (w.map ι) (fun z => (F a z-F b z)⁻¹) x =
        mixed w (fun z => (f a z-f b z)⁻¹) 0 := by
  let H := (synthesis P) ∘ embed x ι
  have h₀ : H 0=synthesis P x := by simp [H]
  have hH : ContinuousAt H 0 :=
    (synthesis P).continuous.continuousAt.comp (embed_analytic x ι).continuousAt
  have hr (l) : (H 0).charpoly.eval (f l 0)=0 := by
    simpa only [H,Function.comp_apply,matrixCharpolyRelation,←Matrix.eval_charpoly] using (hf l).2.self_of_nhds
  have hg (l) := ambient_branch H (f l) 0 hH (hf l).1.continuousAt (hf l).2
    (simple_packet (H 0) (fun i => f i 0) hi hr l)
  choose G ha hv hz he using hg
  let F (l : Fin D) := G l ∘ synthesis P
  have hvalue (l) : F l x=f l 0 := by
    change G l (synthesis P x)=f l 0
    rw [←h₀]; exact hv l
  refine ⟨F,fun i j hij => hi ((hvalue i).symm.trans (hij.trans (hvalue j))),?_,?_⟩
  · intro l
    have h := ha l
    have h' := hz l
    rw [h₀] at h h'
    exact ⟨h.comp (f:=synthesis P) ((synthesis P).analyticAt x),
      (synthesis P).continuous.continuousAt.tendsto.eventually h'⟩
  · intro a b w
    rw [←mixed_embed]
    have hA : F a ∘ embed x ι =ᶠ[𝓝 0] f a := he a
    have hB : F b ∘ embed x ι =ᶠ[𝓝 0] f b := he b
    have hh : ((fun z => (F a z-F b z)⁻¹) ∘ embed x ι) =ᶠ[𝓝 0] fun z => (f a z-f b z)⁻¹ :=
      (hA.sub hB).inv
    exact (response_coordinate w _ _).symm.trans
      ((response_germ (w.map axis) hh).self_of_nhds.trans (response_coordinate w _ _))

#print axioms lift_reciprocals
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Matrix Finset SpectralJets SpectralJets.SpinExtension.DirectedBond PrescribedTimes Filter Topology
open private longitudinal from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Gaussian
open scoped Classical Matrix.Norms.Elementwise

def siteIndex (n : ℕ) (i : Fin (n+2)) : PrefixIndex n :=
  (pathCoeffEquiv n).symm (.inl (i,2))

private theorem site_matrix (n : ℕ) (i : Fin (n+2)) :
    let e := qubitConfigFin (n+2)
    chainPauliFin (n+2) (siteIndex n i)=diagonal (fun j => (spin (e.symm j i):ℂ)) := by
  intro e
  have hlabel : ((Fintype.equivFin (ChainLabel (n+2))).symm (siteIndex n i)).1=onsiteWord i 2 := by
    change ((Fintype.equivFin (ChainLabel (n+2))).symm
      ((Fintype.equivFin _ ) ((pathLabelEquiv n) (.inl (i,2))))).1=_
    rw [Equiv.symm_apply_apply,pathLabelEquiv_val]
    rfl
  ext j l
  rw [chainPauliFin,hlabel,onsiteWord_two]
  change finitePauliMatrix (pauliZSetLabel {i}) (e.symm j) (e.symm l)=_
  rw [finitePauliMatrix_pauliZSetLabel]
  by_cases he : j=l
  · subst l
    simp only [if_pos rfl,diagonal_apply_eq,zSetSign,prod_singleton,spin]
  · simp only [if_neg (e.symm.injective.ne he),diagonal_apply_ne _ he]

/-- Complex longitudinal motions vary only the K physical onsite Z coordinates.
The root functions in the computational basis are affine throughout this slice. -/
theorem slice_matrix (n : ℕ) (h : Fin (n+2)→ℝ) (y : Controls (n+2)) :
    let u := Doublets.longitudinalShell h
    let x := fun i => (u (pathCoeffEquiv n i):ℂ)
    let e := qubitConfigFin (n+2)
    synthesis (chainPauliFin (n+2)) (embed x (siteIndex n) y) =
      diagonal (fun j => affine (fun i => (spin (e.symm j i):ℂ)) (onsite h (e.symm j):ℂ) y) := by
  intro u x e
  rw [synthesis_embed]
  have h₀ : synthesis (chainPauliFin (n+2)) x =
      reindex e e (diagonal (fun j => (onsite h j:ℂ))) := by
    rw [←longitudinal h,reindex_pathHamiltonian]
    exact synthesis_apply _ _
  rw [h₀,synthesis_apply]
  ext j l
  by_cases he : j=l
  · subst l
    simp only [reindex_apply,submatrix_apply,diagonal_apply_eq,Matrix.add_apply,Matrix.sum_apply,
      Function.comp_apply,site_matrix,Matrix.smul_apply,smul_eq_mul,affine,mul_comm]
  · simp only [reindex_apply,submatrix_apply,diagonal_apply_ne _ (e.symm.injective.ne he),Matrix.add_apply,
      Matrix.sum_apply,Function.comp_apply,site_matrix,Matrix.smul_apply,diagonal_apply_ne _ he,smul_zero,sum_const_zero,add_zero]

#print axioms slice_matrix
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
