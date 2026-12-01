import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleFibrePointIsolation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightPointInvariance

/-! Admissible weights on a finite map are determined over a dense
subset of the base. A clopen component tests one fibre point, and
its locally constant weighted sum agrees on the dense subset. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.FinEt

namespace UpperTheory.Gal.TranscendenceTraces

theorem IsWt.eq_of_agree_dense {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p]
    {w w' : Wt Z} (hw : IsWt p w) (hw' : IsWt p w') {D : Set S} (hD : Dense D)
    (hagree : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (z : gp Ω ⟶ Z),
      pt (z ≫ p) ∈ D → w Ω z = w' Ω z) : w = w' := by
  classical
  funext Ω _ _ z
  obtain ⟨A, W, v, hEt, hW, hv, hvz, hunique⟩ := isolate_finite_fibre_point p (pt z)
  letI := hEt
  letI : IsFinite A.r := A.finite
  let φ := (LocallyConstant.const A.V (1 : ℤ)).indicator hW
  have hφ (a : A.V) : φ a = if a ∈ W then 1 else 0 :=
    LocallyConstant.indicator_apply_eq_if _ _ _
  obtain ⟨ψ, hψ, hψv⟩ := hw A φ φ.isLocallyConstant
  obtain ⟨ψ', hψ', hψ'v⟩ := hw' A φ φ.isLocallyConstant
  let v₀ := A.r v
  let O := ψ ⁻¹' {ψ v₀} ∩ ψ' ⁻¹' {ψ' v₀}
  have hO : IsOpen O := (hψ.isOpen_fiber _).inter (hψ'.isOpen_fiber _)
  have hv₀ : v₀ ∈ O := ⟨rfl, rfl⟩
  obtain ⟨_, ⟨u, ⟨hu, hu'⟩, rfl⟩, huD⟩ :=
    hD.inter_open_nonempty _ (A.u.isOpenMap _ hO) ⟨A.u v₀, v₀, hv₀, rfl⟩
  obtain ⟨L, _, _, y, hy⟩ := exists_geometricPoint A.U u
  have he : ψ v₀ = ψ' v₀ := by
    change ψ u = ψ v₀ at hu
    change ψ' u = ψ' v₀ at hu'
    rw [← hu, ← hu', ← hy, hψv L y, hψ'v L y]
    refine finsum_mem_congr rfl fun a ha => ?_
    have ha' : a ≫ A.r = y := ha
    have he : (a ≫ A.v) ≫ p = y ≫ A.u := by
      rw [Category.assoc, A.pb.w, ← Category.assoc, ha']
    have hpt : pt ((a ≫ A.v) ≫ p) ∈ D := by
      rw [he, pt_comp, hy]
      exact huD
    rw [hagree L _ hpt]
  obtain ⟨L₀, _, _, x, hx⟩ := exists_geometricPoint A.U v₀
  let I : ℤ := ∑ᶠ a ∈ fib A.r x, φ (pt a)
  have hfactor (b : Wt Z) (hb : IsWt p b) :
      ∑ᶠ a ∈ fib A.r x, b L₀ (a ≫ A.v) * φ (pt a) = b Ω z * I := by
    dsimp only [I]
    rw [mul_finsum_mem]
    refine finsum_mem_congr rfl fun a ha => ?_
    have ha' : a ≫ A.r = x := ha
    by_cases h : pt a ∈ W
    · have hr : A.r (pt a) = A.r v := by rw [← pt_comp, ha', hx]
      have hz : pt (a ≫ A.v) = pt z := by rw [pt_comp, hunique _ h hr, hvz]
      rw [hb.pointInvariant hz]
    · rw [hφ, if_neg h, mul_zero, mul_zero]
  have hI : 0 < I := by
    obtain ⟨a, ha, hp⟩ := exists_geometric_fibre_lift A.r x v hx.symm
    let hfin : (fib A.r x).Finite := finite_geometric_fibre A.r x
    change 0 < ∑ᶠ b ∈ fib A.r x, φ (pt b)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun b => φ (pt b)) ?_
      (hfin.mem_toFinset.mpr ha))
    · rw [hφ, hp, if_pos hv]
      exact zero_lt_one
    · intro b _
      rw [hφ]
      split_ifs <;> positivity
  rw [← hx, hψv L₀ x, hψ'v L₀ x, hfactor w hw, hfactor w' hw'] at he
  exact mul_right_cancel₀ hI.ne' he

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.IsWt.eq_of_agree_dense
