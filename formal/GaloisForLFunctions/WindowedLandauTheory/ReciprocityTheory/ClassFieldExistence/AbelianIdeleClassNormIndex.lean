import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleClassNorm
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicArtinNormKernel
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.FiniteIdelicArtin

/-! Finite Artin reciprocity identifies the quotient of idele classes
by the norm image with the Galois group. -/

namespace GlobalTheory.Reciprocity

open NumberField IdeleGroup IdeleRay

noncomputable section

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

theorem nonempty_ideleClassNormQuotientEquiv :
    Nonempty ((IdeleClassGroup K ⧸ (ideleClassNorm K L).range) ≃ Gal(L/K)) := by
  classical
  letI : CommGroup Gal(L/K) :=
    { (inferInstance : Group Gal(L/K)) with mul_comm := IsMulCommutative.is_comm.comm }
  letI : Fintype Gal(L/K) := Fintype.ofFinite _
  letI : DiscreteTopology Gal(L/K) := krullTopology_discreteTopology_of_finiteDimensional K L
  obtain ⟨m, f, -, hf, hd, hm, hfRay⟩ := exists_finite_idelic_artin K L Gal(L/K)
  have hfn : f.ker = (diagonal K).range ⊔ (ideleNorm (K := K) (L := L)).range :=
    finiteIdelicArtin_ker_eq_diagonal_sup_ideleNorm f ⟨m, hm, hfRay⟩ hd
  let φ : IdeleClassGroup K →* Gal(L/K) :=
    QuotientGroup.lift (diagonal K).range f (by rintro _ ⟨a, rfl⟩; exact hd a)
  have hφ (x : IdeleGroup K) : φ (IdeleClassGroup.mk K x) = f x := rfl
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨x, hx⟩ := hf g
    exact ⟨IdeleClassGroup.mk K x, (hφ x).trans hx⟩
  have hker : φ.ker = (ideleClassNorm K L).range := by
    ext c
    obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K c
    constructor
    · intro hx
      have hfker : x ∈ f.ker := (hφ x).symm.trans hx
      rw [hfn] at hfker
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Subgroup.mem_sup.mp hfker
      refine ⟨IdeleClassGroup.mk L y, ?_⟩
      rw [ideleClassNorm_mk, ← hxy, map_mul, IdeleClassGroup.mk_diagonal]
      exact (one_mul (IdeleClassGroup.mk K (ideleNorm (K := K) y))).symm
    · rintro ⟨c, hc⟩
      obtain ⟨y, rfl⟩ := IdeleClassGroup.mk_surjective L c
      rw [ideleClassNorm_mk] at hc
      have hy : ideleNorm (K := K) y ∈ f.ker := by
        rw [hfn]
        have hle : (ideleNorm (K := K) (L := L)).range ≤
            (diagonal K).range ⊔ (ideleNorm (K := K) (L := L)).range := le_sup_right
        exact hle ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, ← hc, hφ]
      exact hy
  haveI : (ideleClassNorm K L).range.Normal := hker ▸ inferInstanceAs φ.ker.Normal
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).toEquiv⟩

theorem index_range_ideleClassNorm_eq_degree :
    (ideleClassNorm K L).range.index = Module.finrank K L := by
  obtain ⟨e⟩ := nonempty_ideleClassNormQuotientEquiv K L
  exact (Nat.card_congr e).trans (IsGalois.card_aut_eq_finrank K L)

end

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.index_range_ideleClassNorm_eq_degree
