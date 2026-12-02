import GaloisForLFunctions.RHTower.Artin.InvariantDivisorsDescendOutsideALargeSetOfPrimes
import GaloisForLFunctions.RHTower.Artin.NormsArePositiveAtTheRamifiedRealPlaces
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionDecompositionGroup

/-! The product of stabilizer orders on the infinite places and
selected finite places equals the product of their local degrees. -/

noncomputable section

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GaloisForLFunctions
open scoped Pointwise Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

local notation "Γ" => Gal(L/K)
local instance : CommGroup Γ := IsCyclic.commGroup
attribute [local instance] primeMulAction infinitePlaceMulAction

variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "T" => primesAbove K L Γ S

def finitePrimeOrbitEquiv : MulAction.orbitRel.Quotient Γ T ≃ S :=
  Equiv.ofBijective (fun ω => ⟨ω.out.val.under (𝓞 K), ω.out.2⟩) ⟨by
    intro ω ω' h
    have hu : ω.out.val.under (𝓞 K) = ω'.out.val.under (𝓞 K) := congrArg Subtype.val h
    obtain ⟨g, hg⟩ := exists_smul_eq_of_under_eq (G := Gal(L/K)) hu
    have hgg : g • ω.out = ω'.out := Subtype.ext hg
    have he : (Quotient.mk'' ω.out : MulAction.orbitRel.Quotient Γ T) = Quotient.mk'' ω'.out :=
      Quotient.sound' (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g⁻¹, by rw [← hgg, inv_smul_smul]⟩))
    simpa only [Quotient.out_eq'] using he, by
    intro v
    let w := primeAboveSpec (L := L) v.val
    have he : w.under (𝓞 K) = v.val := under_primeAboveSpec (L := L) v.val
    let z : T := ⟨w, by change w.under (𝓞 K) ∈ S; rw [he]; exact v.2⟩
    refine ⟨Quotient.mk'' z, ?_⟩
    apply Subtype.ext
    change (Quotient.mk'' z : MulAction.orbitRel.Quotient Γ T).out.val.under (𝓞 K) = v.val
    have hq : (Quotient.mk'' (Quotient.mk'' z : MulAction.orbitRel.Quotient Γ T).out :
        MulAction.orbitRel.Quotient Γ T) = Quotient.mk'' z := Quotient.out_eq' _
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact' hq))
    rw [← hg]
    exact (under_smul K L Γ g z.val).trans he⟩

theorem stabilizer_primeAboveSet_eq (w : T) :
    MulAction.stabilizer Γ w = MulAction.stabilizer Γ w.val.asIdeal := by
  ext g
  change g • w = w ↔ g • w.val.asIdeal = w.val.asIdeal
  have he : (g • w).val.asIdeal = g • w.val.asIdeal := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  exact ⟨fun h => he.symm.trans (congrArg (fun p : T => p.val.asIdeal) h),
    fun h => Subtype.ext (HeightOneSpectrum.ext (he.trans h))⟩

def localDegreesProduct : ℕ :=
  (∏ v : InfinitePlace K, if v.IsUnramifiedIn L then 1 else 2) *
    ∏ v : S, v.val.asIdeal.ramificationIdxIn (𝓞 L) * v.val.asIdeal.inertiaDegIn (𝓞 L)

theorem product_stabilizers_eq_localDegreesProduct :
    letI : Fintype T := Fintype.ofFinite _
    (∏ ω : MulAction.orbitRel.Quotient Γ (InfinitePlace L),
      Nat.card (MulAction.stabilizer Γ ω.out)) *
      (∏ ω : MulAction.orbitRel.Quotient Γ T, Nat.card (MulAction.stabilizer Γ ω.out)) =
        localDegreesProduct (L := L) S := by
  classical
  letI : Fintype T := Fintype.ofFinite _
  unfold localDegreesProduct
  congr 1
  · have h (ω : MulAction.orbitRel.Quotient Γ (InfinitePlace L)) :
        Nat.card (MulAction.stabilizer Γ ω.out) =
          if (infinitePlaceOrbitEquiv K Γ ω).IsUnramifiedIn L then 1 else 2 :=
      (card_stabilizer_infinitePlace K Γ ω.out).trans
        (if_congr InfinitePlace.isUnramifiedIn_comap.symm rfl rfl)
    exact Fintype.prod_equiv (infinitePlaceOrbitEquiv K Γ) _ _ h
  · have h (ω : MulAction.orbitRel.Quotient Γ T) :
        Nat.card (MulAction.stabilizer Γ ω.out) =
          (finitePrimeOrbitEquiv (L := L) S ω).val.asIdeal.ramificationIdxIn (𝓞 L) *
          (finitePrimeOrbitEquiv (L := L) S ω).val.asIdeal.inertiaDegIn (𝓞 L) := by
      let w : HeightOneSpectrum (𝓞 L) := ω.out.val
      let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
      letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      have hdegree : Nat.card (MulAction.stabilizer Γ ω.out) =
          v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
        rw [stabilizer_primeAboveSet_eq S ω.out, card_decompositionGroup v w,
          Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Γ,
          Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Γ]
      have he : (finitePrimeOrbitEquiv (L := L) S ω).val = v := by
        unfold finitePrimeOrbitEquiv
        rfl
      rw [he]
      exact hdegree
    exact Fintype.prod_equiv (finitePrimeOrbitEquiv (L := L) S) _ _ h

theorem localDegreesProduct_ne_zero : localDegreesProduct (L := L) S ≠ 0 := by
  letI : Fintype T := Fintype.ofFinite _
  rw [← product_stabilizers_eq_localDegreesProduct S]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.card_pos.ne')
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.card_pos.ne')

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.product_stabilizers_eq_localDegreesProduct
