import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.AbsoluteGaloisFieldTransport
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ValuationSubringGaloisTransport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup

/-! Selmer length is invariant under number-field isomorphisms and
does not depend on the choice of absolute algebraic closure. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.GaloisCohomology WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.LDataCardLeFinrank

variable {F F' Ω Ω' : Type} [Field F] [NumberField F] [Field F'] [NumberField F']
    [Field Ω] [Field Ω'] [Algebra F Ω] [Algebra F' Ω'] [IsAlgClosure F Ω] [IsAlgClosure F' Ω']
    {l : ℕ} [Fact l.Prime]

abbrev valuationSelmer (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (l : ℕ) [Fact l.Prime] (e : ℤ) :=
  Sha1 (absoluteQzTwist F Ω l e) (fun A : ValuationSubring Ω => (valuationSelmerSubgroup F l A).subtype)
    (fun _ => continuous_subtype_val)

theorem length_valuationSelmer_eq (f : F ≃+* F') (e : ℤ) :
    Module.length ℤ_[l] (valuationSelmer F Ω l e) =
      Module.length ℤ_[l] (valuationSelmer F' Ω' l e) := by
  let σ := IsAlgClosure.equivOfEquiv Ω Ω' f
  obtain ⟨φ, hφc, hφ, hcyc, hinj, hsurj⟩ := galTransport F Ω F' Ω' f.toRingHom σ
    (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω' f)
  let E := MulEquiv.ofBijective φ ⟨hinj, hsurj f.surjective⟩
  letI : IsGalois F Ω := inferInstance
  letI : IsGalois F' Ω' := inferInstance
  let CE : G F' Ω' ≃ₜ* G F Ω :=
    { E with
      continuous_toFun := hφc
      continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := E.toEquiv) hφc).symm.continuous }
  have he : (absoluteQzTwist F Ω l e).comp CE.toMonoidHom = absoluteQzTwist F' Ω' l e := by
    refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
    change ((cycZ F Ω l (φ g) ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x =
      ((cycZ F' Ω' l g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • x
    rw [hcyc]
  have hlocal (A' : ValuationSubring Ω') :
      (valuationSelmerSubgroup F l (A'.comap σ.toRingHom)).comap CE.toMonoidHom =
        valuationSelmerSubgroup F' l A' := by
    have hA (x : Ω) : x ∈ A'.comap σ.toRingHom ↔ σ x ∈ A' := Iff.rfl
    have hval := valuation_comap_lt_one hA (l : Ω)
    rw [map_natCast σ] at hval
    obtain ⟨hD, hI⟩ := valuationSubring_galois_transport σ φ hφ _ _ hA
    ext g
    change φ g ∈ valuationSelmerSubgroup F l (A'.comap σ.toRingHom) ↔
      g ∈ valuationSelmerSubgroup F' l A'
    by_cases h : A'.valuation (l : Ω') < 1
    · simpa only [valuationSelmerSubgroup, if_pos h, if_pos (hval.mpr h)] using hD g
    · have h' := mt hval.mp h
      simpa only [valuationSelmerSubgroup, if_neg h, if_neg h'] using hI g
  have hsurA : Function.Surjective (fun A' : ValuationSubring Ω' => A'.comap σ.toRingHom) := by
    intro A
    refine ⟨A.comap σ.symm.toRingHom, ?_⟩
    ext x
    change σ.symm (σ x) ∈ A ↔ x ∈ A
    rw [σ.symm_apply_apply]
  have reindex : valuationSelmer F Ω l e = Sha1 (absoluteQzTwist F Ω l e)
      (fun A' : ValuationSubring Ω' => (valuationSelmerSubgroup F l (A'.comap σ.toRingHom)).subtype)
      (fun _ => continuous_subtype_val) := by
    ext x
    simp only [valuationSelmer, Sha1, Submodule.mem_iInf]
    constructor
    · intro h A'
      exact h (A'.comap σ.toRingHom)
    · intro h A
      obtain ⟨A', rfl⟩ := hsurA A
      exact h A'
  rw [reindex]
  have h := length_sha1_eq_of_continuousMulEquiv (absoluteQzTwist F Ω l e) CE
    (fun A' : ValuationSubring Ω' => valuationSelmerSubgroup F l (A'.comap σ.toRingHom))
  rw [he] at h
  let len (K : ValuationSubring Ω' → Subgroup (G F' Ω')) :=
    Module.length ℤ_[l] (Sha1 (absoluteQzTwist F' Ω' l e) (fun i => (K i).subtype)
      (fun _ => continuous_subtype_val))
  exact h.trans (congrArg len (funext hlocal))

theorem shaLen_congr (f : F ≃+* F') (D : LData F Ω l) (D' : LData F' Ω' l) (e : ℤ) :
    shaLen D e = shaLen D' e := by
  rw [shaLen_eq_absoluteSelmer, shaLen_eq_absoluteSelmer, absoluteSelmer_eq_valuationSelmer,
    absoluteSelmer_eq_valuationSelmer]
  exact length_valuationSelmer_eq f e

def shaInv (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] (e : ℤ) : ℕ∞ :=
  Module.length ℤ_[l] (valuationSelmer F (AlgebraicClosure F) l e)

theorem shaLen_eq_shaInv (D : LData F Ω l) (e : ℤ) : shaLen D e = shaInv F l e := by
  rw [shaLen_eq_absoluteSelmer, absoluteSelmer_eq_valuationSelmer, shaInv]
  exact length_valuationSelmer_eq (RingEquiv.refl F) e

theorem shaInv_congr (f : F ≃+* F') (e : ℤ) : shaInv F l e = shaInv F' l e :=
  length_valuationSelmer_eq (Ω := AlgebraicClosure F) (Ω' := AlgebraicClosure F') f e

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.shaLen_congr
#print axioms UpperTheory.V.LDataCardLeFinrank.shaLen_eq_shaInv
