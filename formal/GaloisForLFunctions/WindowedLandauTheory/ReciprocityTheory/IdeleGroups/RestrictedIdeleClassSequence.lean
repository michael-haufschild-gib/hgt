import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleDivisor
import GaloisForLFunctions.RHTower.Artin.InvariantDivisorsDescendOutsideALargeSetOfPrimes

/-! When primes outside a set are principal up to that set, every idele
class has a representative integral outside it. The kernel consists of
diagonal units with the same valuation restrictions. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain GaloisForLFunctions

noncomputable section

variable {K : Type} [Field K] [NumberField K]

namespace IdeleGroup

def sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {x | ∀ v ∉ S, ord v x = 0}
  one_mem' v _ := ord_one v
  mul_mem' hx hy v hv := by rw [ord_mul, hx v hv, hy v hv, add_zero]
  inv_mem' hx v hv := by rw [ord_inv, hx v hv, neg_zero]

theorem ord_diagonal_eq_ordAt (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ord v (diagonal K a) = ordAt K v (Additive.ofMul a) := by
  rw [ord_diagonal, valuation_eq_exp_neg_ordAt, WithZero.log_exp, neg_neg]

theorem exists_diagonal_mul_mem_sIdeles {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : PrincipalOutside K S) (x : IdeleGroup K) :
    ∃ a : Kˣ, diagonal K a⁻¹ * x ∈ sIdeles S := by
  classical
  let T : Set (HeightOneSpectrum (𝓞 K)) := {v | v ∉ S ∧ ord v x ≠ 0}
  have hT : T.Finite := (Filter.eventually_cofinite.1 (eventually_ord_eq_zero x)).subset
    (fun _ hv => hv.2)
  letI : Fintype T := hT.fintype
  choose c hc hcz using fun v : T => hS v.val v.2.1
  let a : Additive Kˣ := ∑ v : T, ord v.val x • c v
  refine ⟨a.toMul, fun v hv => ?_⟩
  have ha : ordAt K v a = ord v x := by
    rw [show a = ∑ w : T, ord w.val x • c w from rfl, map_sum]
    simp only [map_zsmul, zsmul_eq_mul]
    by_cases h : ord v x = 0
    · rw [h]
      apply Finset.sum_eq_zero
      intro w _
      have hvw : v ≠ w.val := fun e => w.2.2 (e ▸ h)
      rw [hcz w v hv hvw, mul_zero]
    · let w : T := ⟨v, hv, h⟩
      rw [Finset.sum_eq_single w]
      · change ord v x * ordAt K v (c w) = ord v x
        rw [show ordAt K v (c w) = 1 from hc w, mul_one]
      · intro z _ hz
        have hvz : v ≠ z.val := fun e => hz (Subtype.ext e.symm)
        rw [hcz z v hv hvz, mul_zero]
      · exact fun hz => (hz (Finset.mem_univ w)).elim
  change ord v (diagonal K a.toMul⁻¹ * x) = 0
  rw [map_inv, ord_mul, ord_inv, ord_diagonal_eq_ordAt]
  change -(ordAt K v) a + ord v x = 0
  rw [ha, neg_add_cancel]

end IdeleGroup

open IdeleGroup

variable (S : Set (HeightOneSpectrum (𝓞 K)))

def sIdelesToClasses : sIdeles S →* IdeleClassGroup K :=
  (IdeleClassGroup.mk K).comp (sIdeles S).subtype

def sUnitsToSIdeles : (sIdeles S).comap (diagonal K) →* sIdeles S :=
  ((diagonal K).comp ((sIdeles S).comap (diagonal K)).subtype).codRestrict (sIdeles S) fun a => a.2

theorem sUnitsToSIdeles_injective : Function.Injective (sUnitsToSIdeles S) := fun _ _ e =>
  Subtype.ext (diagonal_injective K (congrArg Subtype.val e))

theorem range_sUnitsToSIdeles : (sUnitsToSIdeles S).range = (sIdelesToClasses S).ker := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact IdeleClassGroup.mk_diagonal K a
  · intro hy
    change IdeleClassGroup.mk K y.val = 1 at hy
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp hy
    have hm : diagonal K a ∈ sIdeles S := ha.symm ▸ y.2
    exact ⟨⟨a, hm⟩, Subtype.ext ha⟩

theorem sIdelesToClasses_surjective (hS : PrincipalOutside K S) :
    Function.Surjective (sIdelesToClasses S) := by
  intro c
  obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K c
  obtain ⟨a, ha⟩ := exists_diagonal_mul_mem_sIdeles hS x
  refine ⟨⟨diagonal K a⁻¹ * x, ha⟩, ?_⟩
  change IdeleClassGroup.mk K (diagonal K a⁻¹ * x) = IdeleClassGroup.mk K x
  rw [map_mul, IdeleClassGroup.mk_diagonal]
  exact one_mul (IdeleClassGroup.mk K x)

end

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.sIdelesToClasses_surjective
