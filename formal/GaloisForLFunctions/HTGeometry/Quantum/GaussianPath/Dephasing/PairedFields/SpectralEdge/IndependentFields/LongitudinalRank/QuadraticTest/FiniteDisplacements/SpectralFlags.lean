import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! # Intersection of opposite flags for two orthonormal bases -/

open Finset Module Submodule
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {N : ℕ}

private def sectionSpan (b : OrthonormalBasis (Fin N) ℂ F) (S : Finset (Fin N)) : Submodule ℂ F :=
  span ℂ (b.toBasis '' (S : Set (Fin N)))

omit [FiniteDimensional ℂ F] in
private theorem section_rank (b : OrthonormalBasis (Fin N) ℂ F) (S : Finset (Fin N)) :
    finrank ℂ (sectionSpan b S)=S.card := by
  rw [sectionSpan,Set.image_eq_range]
  exact (finrank_span_eq_card (b.toBasis.linearIndependent.comp (fun i : S => i.val)
    Subtype.val_injective)).trans (Fintype.card_coe S)

omit [FiniteDimensional ℂ F] in
private theorem off_section (b : OrthonormalBasis (Fin N) ℂ F) (S : Finset (Fin N))
    {x : F} (hx : x∈sectionSpan b S) {i : Fin N} (hi : i∉S) : b.repr x i=0 := by
  have hs := b.toBasis.mem_span_image.mp hx
  rw [←b.coe_toBasis_repr_apply]
  exact not_ne_iff.mp (fun hn => hi (hs (Finsupp.mem_support_iff.mpr hn)))

/-- Initial eigenvectors in one basis and final eigenvectors in another
have a common nonzero vector at every shared rank, including repeated levels. -/
theorem crossing_flags (b c : OrthonormalBasis (Fin N) ℂ F) (j : Fin N) :
    ∃ x : F, x ≠ 0 ∧ (∀ i : Fin N, j < i → b.repr x i = 0) ∧
      (∀ i : Fin N, i < j → c.repr x i = 0) := by
  let U := sectionSpan b (Iic j)
  let V := sectionSpan c (Ici j)
  have hU : finrank ℂ U=j.val+1 := (section_rank b _).trans (Fin.card_Iic j)
  have hV : finrank ℂ V=N-j.val := (section_rank c _).trans (Fin.card_Ici j)
  have hd : finrank ℂ F=N := (finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _)
  have hn : U⊓V≠⊥ := by
    intro hz
    have hh := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hz,finrank_bot,add_zero,hU,hV] at hh
    have hm := Submodule.finrank_le (U⊔V)
    rw [hd,hh] at hm
    omega
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨x,hne,fun i hi => off_section b _ hx.1 (fun h => hi.not_ge (mem_Iic.mp h)),
    fun i hi => off_section c _ hx.2 (fun h => hi.not_ge (mem_Ici.mp h))⟩

#print axioms crossing_flags
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
