import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.MaskedGenerator
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Phases

/-! # Phase interpolation from the central spins of a frozen packet -/

open Finset Matrix Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
open Dephasing.GappedSpin.CentralCut
open private restricted_supported from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
open private enlarged_eq exterior_scalar from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Compressions
open private target_angle shifted_evolution from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Phases
noncomputable section
variable {n : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

/-- If every term meeting a movable spin lies within the frozen sites,
changing those spins changes the compressed generator by a scalar. Its
mesh is priced only by coefficients incident to the frozen sites. -/
theorem central_energies (u : PathShell n) (T F : Finset (Fin (n+2))) (hTF : T⊆F)
    (hpacket : ∀ l∈T.biUnion pathIncidentLabels, PathWordSupportedIn F l) :
    let S := Fᶜ
    let v := incidentShell u F
    ∃ x : Bits (n+2), ∀ r∈Set.Icc 0 (2*∑ i∈T, |u (.inl (i,2))|),
      ∃ (b : Bits (n+2)) (d : ℝ), |d-r|≤42*‖v‖ ∧
        compressed S b (pathHamiltonian u)=compressed S x (pathHamiltonian u)+(d:ℂ) • 1 := by
  classical
  intro S v
  obtain ⟨W,hW,hH⟩ := split_frozen u F
  let J := pathHamiltonian (incidentShell v T)
  have hJ : IsSiteSupported F J := restricted_supported _ _ _ hpacket
  obtain ⟨U,hU,hv⟩ := split_frozen v T
  have hST : S⊆Tᶜ := compl_subset_compl.mpr hTF
  have hvfield (i) (hi : i∈T) : v (.inl (i,2))=u (.inl (i,2)) :=
    restricted_eq u (mem_biUnion.mpr ⟨i,hTF hi,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  obtain ⟨x,hx⟩ := fibre_energy_mesh v Tᶜ
  rw [compl_compl,show (∑ i∈T, |v (.inl (i,2))|)=∑ i∈T, |u (.inl (i,2))| from
    sum_congr rfl fun i hi => congrArg abs (hvfield i hi)] at hx
  refine ⟨x,fun r hr => ?_⟩
  obtain ⟨b,hbx,hprec⟩ := hx r hr
  let d := pathDiagEnergy v b-pathDiagEnergy v x
  have he : (d:ℂ)=J b b-J x x := by
    rw [show (d:ℂ)=(pathDiagEnergy v b:ℂ)-(pathDiagEnergy v x:ℂ) from Complex.ofReal_sub ..,
      ←pathHamiltonian_diagonal_entry,←pathHamiltonian_diagonal_entry,hv,Matrix.add_apply,Matrix.add_apply,
      hU.2 b b x x hbx hbx (fun _ _ => rfl) (fun _ _ => rfl),add_sub_add_right_eq_sub]
  have hJF : IsSiteSupported Sᶜ J := by simpa only [S,compl_compl] using hJ
  refine ⟨b,d,by simpa only [d,sub_sub] using hprec,?_⟩
  rw [hH,hv]
  change compressed S b J+compressed S b U+compressed S b W=
    compressed S x J+compressed S x U+compressed S x W+(d:ℂ) • 1
  rw [enlarged_eq hST hU hbx,enlarged_eq (Subset.rfl : S⊆S) hW (fun i hi => hbx i (hST hi)),
    exterior_scalar S b hJF,exterior_scalar S x hJF,he,sub_smul]
  abel

theorem central_phases (u : PathShell n) (T F : Finset (Fin (n+2))) (hTF : T⊆F)
    (hpacket : ∀ l∈T.biUnion pathIncidentLabels, PathWordSupportedIn F l)
    {t : ℝ} (ht : 0<t) (hturn : 2*π≤t*(2*∑ i∈T, |u (.inl (i,2))|)) :
    let S := Fᶜ
    ∃ V : unitary (Matrix (S→Bool) (S→Bool) ℂ), ∀ z : ℂ, ‖z‖=1 →
      ∃ (b : Bits (n+2)) (c : ℂ), ‖c-z‖ ≤ 42*t*‖incidentShell u F‖ ∧
        unitaryEvolution (compressed S b (pathHamiltonian u)) t=c • V.val := by
  intro S
  obtain ⟨x,hx⟩ := central_energies u T F hTF hpacket
  let M := compressed S x (pathHamiltonian u)
  have hM := ((isSelfAdjoint_pathHamiltonian u).isHermitian.submatrix (fill S x)).isSelfAdjoint
  refine ⟨⟨_,unitaryEvolution_mem_unitary hM t⟩,fun z hz => ?_⟩
  obtain ⟨a,ha,he⟩ := target_angle z hz
  have hr : a/t∈Set.Icc 0 (2*∑ i∈T, |u (.inl (i,2))|) :=
    ⟨div_nonneg ha.1 ht.le,(div_le_iff₀ ht).mpr ((ha.2.trans hturn).trans_eq (mul_comm ..))⟩
  obtain ⟨b,d,hd,hm⟩ := hx (a/t) hr
  refine ⟨b,phase t d,?_,?_⟩
  swap
  · change unitaryEvolution (compressed Fᶜ b (pathHamiltonian u)) t=phase t d • unitaryEvolution M t
    rw [hm,shifted_evolution]
  rw [←he,←show t*(a/t)=a by field_simp]
  apply (norm_exp_ofReal_mul_I_sub_le (-(t*d)) (-(t*(a/t)))).trans
  rw [neg_sub_neg,←mul_sub,abs_mul,abs_of_pos ht,abs_sub_comm (a/t) d]
  exact (mul_le_mul_of_nonneg_left hd ht.le).trans_eq (by ring)

#print axioms central_phases
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
