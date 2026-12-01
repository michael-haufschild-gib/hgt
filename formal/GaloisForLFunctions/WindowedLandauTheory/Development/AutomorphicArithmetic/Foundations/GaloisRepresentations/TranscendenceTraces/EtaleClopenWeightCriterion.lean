import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightedSections

/-! Testing clopen subsets of finite pullbacks suffices to verify
local constancy of weighted sums on all locally constant functions. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

theorem isWt_of_local_sums {Z S : Scheme.{0}} {p : Z ⟶ S} {w : Wt Z}
    (hlocal : ∀ (A : Sq p) (φ : A.V → ℤ), IsLocallyConstant φ → ∀ u : A.U,
      ∃ (N : Set A.U) (d : ℤ), IsOpen N ∧ u ∈ N ∧
        ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ A.U), pt x ∈ N →
          ∑ᶠ z ∈ fib A.r x, w Ω (z ≫ A.v) * φ (pt z) = d) : IsWt p w := by
  classical
  intro A φ hφ
  have local_sum := hlocal A φ hφ
  choose N d hN hu hd using local_sum
  refine ⟨d, ?_, fun Ω _ _ x => (hd (pt x) Ω x (hu (pt x))).symm⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro u
  refine ⟨N u, hN u, hu u, fun u' hu' => ?_⟩
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_geometricPoint A.U u'
  rw [← hd (pt x) Ω x (hu (pt x)), hd u Ω x hu']

theorem isWt_of_clopen_sums {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
    (hcl : ∀ (A : Sq p) (D : Set A.V), IsClopen D →
      ∃ ψ : A.U → ℤ, IsLocallyConstant ψ ∧
        ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ A.U),
          ψ (pt x) = ∑ᶠ z ∈ fib A.r x ∩ {z | pt z ∈ D}, w Ω (z ≫ A.v)) :
    IsWt p w := by
  classical
  apply isWt_of_local_sums
  intro A φ hφ u
  letI := A.finite
  have hφc : Continuous φ := (IsLocallyConstant.iff_continuous φ).mp hφ
  choose ψ hψ hsum using fun c : ℤ => hcl A (φ ⁻¹' {c}) (hφ.isClopen_fiber c)
  obtain ⟨U, hUa, hu, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 A.U.isBasis_affineOpens)
    (show u ∈ (⊤ : A.U.Opens) from trivial)
  have hK : IsCompact (A.r ⁻¹' (U : Set A.U)) :=
    QuasiCompact.isCompact_preimage _ U.isOpen (IsAffineOpen.isCompact hUa)
  let T := ((hK.image hφc).finite_of_discrete).toFinset
  let f : A.U → ℤ := fun y => ∑ c ∈ T, c * ψ c y
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_continuous _).mpr
    (continuous_finset_sum _ fun c _ => continuous_const.mul ((IsLocallyConstant.iff_continuous _).mp (hψ c)))
  refine ⟨(U : Set A.U) ∩ {y | f y = f u}, f u, U.isOpen.inter (hf.isOpen_fiber _), ⟨hu, rfl⟩, ?_⟩
  rintro Ω _ _ x ⟨hx, hfx⟩
  change f (pt x) = f u at hfx
  rw [← hfx]
  let D : (fib A.r x).Finite := GlobalTheory.FinEt.finite_geometric_fibre A.r x
  have hs (c : ℤ) : ψ c (pt x) =
      ∑ z ∈ D.toFinset, if φ (pt z) = c then w Ω (z ≫ A.v) else 0 := by
    rw [hsum c Ω x, finsum_mem_eq_finite_toFinset_sum _ (D.inter_of_left _), ← Finset.sum_filter]
    congr 1
    ext z
    simp [D]
  symm
  simp only [f, hs, Finset.mul_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ D, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have he : z ≫ A.r = x := D.mem_toFinset.mp hz
  have hmem : φ (pt z) ∈ T := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨pt z, ?_, rfl⟩
    change A.r (pt z) ∈ (U : Set A.U)
    rw [← pt_comp, he]
    exact hx
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hmem, mul_comm]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.isWt_of_clopen_sums
