import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedH1Inflation

/-! The Selmer group on the quotient unramified outside a set of
places equals the Selmer group on the absolute Galois group with
decomposition conditions inside the set and inertia conditions outside. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology
open scoped Pointwise Classical

namespace UpperTheory.V.LDataCardLeFinrank

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

variable (F Ω) in
abbrev PlacesOver := Σ v : HeightOneSpectrum (𝓞 F), {A : ValuationSubring Ω // IsPlaceOver A v}

def absoluteSelmerSubgroup (S : Set (HeightOneSpectrum (𝓞 F))) (A : PlacesOver F Ω) :
    Subgroup (G F Ω) :=
  if A.1 ∈ S then Dec (F := F) A.2.val else Ine (F := F) A.2.val

def absoluteSelmer (ρ : Representation R (G F Ω) M) (S : Set (HeightOneSpectrum (𝓞 F))) :
    Submodule R (H1 ρ) :=
  Sha1 ρ (fun A => (absoluteSelmerSubgroup S A).subtype) (fun _ => continuous_subtype_val)

theorem mem_absoluteSelmer (ρ : Representation R (G F Ω) M)
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : H1 ρ) :
    x ∈ absoluteSelmer ρ S ↔
      (∀ v ∈ S, ∀ A : ValuationSubring Ω, IsPlaceOver A v →
        resH1 ρ (Dec (F := F) A).subtype continuous_subtype_val x = 0) ∧
      (∀ v ∉ S, ∀ A : ValuationSubring Ω, IsPlaceOver A v →
        resH1 ρ (Ine (F := F) A).subtype continuous_subtype_val x = 0) := by
  let trivialOn (K : Subgroup (G F Ω)) : Prop :=
    resH1 ρ K.subtype continuous_subtype_val x = 0
  change (x ∈ (⨅ A : PlacesOver F Ω,
    LinearMap.ker (resH1 ρ (absoluteSelmerSubgroup S A).subtype continuous_subtype_val))) ↔ _
  rw [Submodule.mem_iInf]
  change (∀ A : PlacesOver F Ω, trivialOn (absoluteSelmerSubgroup S A)) ↔ _
  constructor
  · intro h
    constructor
    · intro v hv A hA
      have hEq : absoluteSelmerSubgroup S ⟨v, A, hA⟩ = Dec (F := F) A := if_pos hv
      exact (congrArg trivialOn hEq).mp (h ⟨v, A, hA⟩)
    · intro v hv A hA
      have hEq : absoluteSelmerSubgroup S ⟨v, A, hA⟩ = Ine (F := F) A := if_neg hv
      exact (congrArg trivialOn hEq).mp (h ⟨v, A, hA⟩)
  · rintro ⟨hD, hI⟩ ⟨v, A, hA⟩
    by_cases hv : v ∈ S
    · have hEq : absoluteSelmerSubgroup S ⟨v, A, hA⟩ = Dec (F := F) A := if_pos hv
      exact (congrArg trivialOn hEq).mpr (hD v hv A hA)
    · have hEq : absoluteSelmerSubgroup S ⟨v, A, hA⟩ = Ine (F := F) A := if_neg hv
      exact (congrArg trivialOn hEq).mpr (hI v hv A hA)

theorem map_sha1_inflation [IsAlgClosure F Ω] [T2Space M]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (A : S → ValuationSubring Ω)
    (hA : ∀ v, IsPlaceOver (A v) v.val)
    (ρ : Representation R (GS Ω (S : Set (HeightOneSpectrum (𝓞 F)))) M) (hρ : ContAction ρ) :
    (Sha1 ρ (locFam S A) (continuous_locFam S A)).map
      (resH1 ρ (toGS Ω _) (continuous_toGS Ω _)) =
      absoluteSelmer (ρ.comp (toGS Ω _)) S := by
  let S' : Set (HeightOneSpectrum (𝓞 F)) := S
  let i := toGS Ω S'
  let q := ρ.comp i
  have hInf := (infUnram F Ω S' R M ρ hρ).2
  have hlocal (z : Z1 ρ) (v : S) :
      resH1 ρ (locFam S A v) (continuous_locFam S A v) (Submodule.Quotient.mk z) = 0 ↔
        ∃ m, ∀ g : Dec (F := F) (A v), z.val (i g.val) = q g.val m - m := by
    simp only [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_coboundaries1 _ _
  have hzero (x : H1 ρ) :
      x ∈ Sha1 ρ (locFam S A) (continuous_locFam S A) ↔
        ∀ v : S, resH1 ρ (locFam S A v) (continuous_locFam S A v) x = 0 := by
    change (x ∈ (⨅ v : S, LinearMap.ker (resH1 ρ (locFam S A v) (continuous_locFam S A v)))) ↔ _
    rw [Submodule.mem_iInf]
    simp only [LinearMap.mem_ker]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine (mem_absoluteSelmer q S' _).2 ⟨?_, (hInf _).1 ⟨y, rfl⟩⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    intro v hv B hB
    obtain ⟨m, hm⟩ := (hlocal z ⟨v, hv⟩).1 ((hzero _).1 hy ⟨v, hv⟩)
    obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (hA ⟨v, hv⟩) hB
    let w := restrictCocycles1 ρ i (continuous_toGS Ω S') z
    simp only [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    refine (mem_coboundaries1 _ _).2 ⟨q g m - w.val g, fun σ => ?_⟩
    have hσ : g⁻¹ * σ.val * g ∈ Dec (F := F) (A ⟨v, hv⟩) := by
      apply mem_Dec.mpr
      rw [mul_smul, mul_smul, hg, mem_Dec.mp σ.property, ← hg, inv_smul_smul]
    have hc := cocycle_conj_eq_coboundary q w.val w.property.2 g _ m
      (hm ⟨_, hσ⟩)
    have he : g * (g⁻¹ * σ.val * g) * g⁻¹ = σ.val := by group
    rw [he] at hc
    exact hc
  · intro hx
    obtain ⟨hD, hI⟩ := (mem_absoluteSelmer q S' _).1 hx
    obtain ⟨y, rfl⟩ := (hInf x).2 hI
    refine ⟨y, (hzero y).2 ?_, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    intro v
    apply (hlocal z v).2
    have h := hD v.val v.property (A v) (hA v)
    simp only [resH1, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact (mem_coboundaries1 _ _).1 h

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.map_sha1_inflation
