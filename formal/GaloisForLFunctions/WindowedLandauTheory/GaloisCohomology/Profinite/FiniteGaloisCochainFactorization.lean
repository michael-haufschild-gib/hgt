import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CofinalCochainFactorization
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteNormalIdeleLevels

/-! A locally constant function on a power of an absolute Galois group
has a finite-level representative in any directed union of coefficients. -/

namespace GroundTheory.ProfCoh

open IntermediateField GroundTheory.Global FiniteSubfield
open scoped Topology

local notation "ℚ̄" => AlgebraicClosure ℚ

variable {K : FiniteSubfield}

theorem exists_finiteLevel_of_isLocallyConstant {B : Type} {m : ℕ}
    (A : GLevel K → Type) (of : ∀ p, A p → B)
    (hex : ∀ a : B, ∃ p z, of p z = a)
    (hmono : ∀ {p q : GLevel K}, p ≤ q → ∀ z : A p, ∃ w : A q, of q w = of p z)
    (f : (Fin m → K.1.fixingSubgroup) → B) (hf : IsLocallyConstant f) :
    ∃ (p : GLevel K) (g : (Fin m → Gal(p.1.1/K.1)) → A p),
      ∀ σ, of p (g fun i => restrictHom (E := p.1) (σ i)) = f σ := by
  letI : CompactSpace K.1.fixingSubgroup :=
    isCompact_iff_compactSpace.1 K.1.fixingSubgroup_isClosed.isCompact
  let r (p : GLevel K) := restrictHom (F := K) (E := p.1)
  have hker {p q : GLevel K} (h : p ≤ q) : (r q).ker ≤ (r p).ker := by
    change (restrictHom (F := K) (E := q.1)).ker ≤ (restrictHom (F := K) (E := p.1)).ker
    rw [ker_restrictHom, ker_restrictHom]
    intro g hg
    exact IntermediateField.fixingSubgroup_le (show p.1.1 ≤ q.1.1 from h) hg
  have hcofinal (U : OpenNormalSubgroup K.1.fixingSubgroup) :
      ∃ p : GLevel K, (r p).ker ≤ (U : Subgroup K.1.fixingSubgroup) := by
    obtain ⟨t, ht, htU⟩ := isOpen_induced_iff.1 U.toOpenSubgroup.isOpen
    have ht₁ : (1 : Gal(ℚ̄/ℚ)) ∈ t := by
      have : (1 : K.1.fixingSubgroup) ∈ Subtype.val ⁻¹' t := by
        rw [htU]
        exact U.toOpenSubgroup.one_mem
      exact this
    obtain ⟨E, hEfin, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ ℚ̄ t).1 (ht.mem_nhds ht₁)
    obtain ⟨p, hp⟩ := GLevel.exists_le (K := K) ⟨E, hEfin⟩
    refine ⟨p, fun g hg => ?_⟩
    change g ∈ (restrictHom (F := K) (E := p.1)).ker at hg
    rw [ker_restrictHom, Subgroup.mem_subgroupOf] at hg
    have : g ∈ Subtype.val ⁻¹' t := hE (IntermediateField.fixingSubgroup_le hp hg)
    rwa [htU] at this
  exact exists_level_factor_of_isLocallyConstant r (fun _ => restrictHom_surjective)
    hker hcofinal A of hex hmono f hf

end GroundTheory.ProfCoh
