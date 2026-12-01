import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.IdelicArtinNormKernel
import GaloisForLFunctions.RHTower.Artin.IdealsArePrincipalUpToADescentSetOfPrimes
import GaloisForLFunctions.RHTower.Artin.InvariantDivisorsDescendOutsideALargeSetOfPrimes

/-! On ideles integral away from a finite set of primes, the Artin
kernel is the product of principal ideles and norms integral away
from that set, provided every ideal upstairs is principal off it. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal GaloisForLFunctions
open GaloisForLFunctions.HeckeLFunctions
open scoped IsMulCommutative NumberField.LiesOver

namespace GlobalTheory.Reciprocity

open IdeleGroup

variable {K : Type} [Field K] [NumberField K]

def idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {x | ∀ v ∉ S, ord v x = 0}
  one_mem' v _ := ord_one v
  mul_mem' {x y} hx hy v hv := by rw [ord_mul, hx v hv, hy v hv, add_zero]
  inv_mem' {x} hx v hv := by rw [ord_inv, hx v hv, neg_zero]

theorem exists_diagonal_mul_idelesIntegralOutside
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : PrincipalOutside K S) (x : IdeleGroup K) :
    ∃ (a : Kˣ) (y : idelesIntegralOutside S), diagonal K a * y.val = x := by
  obtain ⟨I, ⟨a, rfl⟩, J, hJ, he⟩ :=
    Subgroup.mem_sup.mp (mem_range_toPrincipalIdeal_sup_idealsSupportedOn hS (toFractionalIdeal x))
  let y := (diagonal K a)⁻¹ * x
  have hD : toFractionalIdeal y = J := by
    change toFractionalIdeal ((diagonal K a)⁻¹ * x) = J
    rw [map_mul, map_inv, toFractionalIdeal_diagonal, ← he, inv_mul_cancel_left]
  have hy : y ∈ idelesIntegralOutside S := fun v hv =>
    (count_toFractionalIdeal v y).symm.trans (hD.symm ▸ hJ v hv)
  exact ⟨a, ⟨y, hy⟩, mul_inv_cancel_left _ _⟩

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

local notation "G" => Gal(L/K)

local instance : CommGroup G :=
  { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }

local instance : Fintype G := Fintype.ofFinite _

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

local notation "SL" => (GaloisForLFunctions.primesAbove K L G S : Set (HeightOneSpectrum (𝓞 L)))

def restrictedIdeleNorm : idelesIntegralOutside SL →* idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K))) :=
  ((ideleNorm (K := K) (L := L)).comp (idelesIntegralOutside SL).subtype).codRestrict _
    (fun y v hv => by
      change ord v (ideleNorm y.val) = 0
      rw [ord_ideleNorm]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hw : w.val ∉ SL := by
        have hu := (finitePlace_under_eq_iff w.val v).mpr ((mem_finitePlacesAbove L v w.val).mp w.2)
        change w.val.under (𝓞 K) ∉ S
        rw [hu]
        exact hv
      rw [y.2 w.val hw, mul_zero])

theorem restrictedIdelicArtin_ker (hS : PrincipalOutside L SL)
    (f : IdeleGroup K →* G) (hf : IsFiniteIdelicArtin f)
    (hd : ∀ a : Kˣ, f (diagonal K a) = 1) :
    (f.comp (idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))).subtype).ker =
      (diagonal K).range.subgroupOf (idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))) ⊔
        (restrictedIdeleNorm (L := L) S).range := by
  have hker := finiteIdelicArtin_ker_eq_diagonal_sup_ideleNorm f hf hd
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    have hx' : x.val ∈ (diagonal K).range ⊔ (ideleNorm (K := K) (L := L)).range :=
      hker ▸ (show x.val ∈ f.ker from hx)
    obtain ⟨I, ⟨a, rfl⟩, J, ⟨j, rfl⟩, he⟩ := Subgroup.mem_sup.mp hx'
    obtain ⟨b, y, hy⟩ := exists_diagonal_mul_idelesIntegralOutside hS j
    have hxy : diagonal K (a * Units.map (Algebra.norm K : L →* K) b) * ideleNorm y.val =
        x.val := by
      rw [← hy, map_mul, ideleNorm_diagonal, ← mul_assoc, ← map_mul] at he
      exact he
    let T := idelesIntegralOutside (S : Set (HeightOneSpectrum (𝓞 K)))
    let z := restrictedIdeleNorm (L := L) S y
    have ha : diagonal K (a * Units.map (Algebra.norm K : L →* K) b) ∈ T := by
      have h := T.mul_mem x.2 (T.inv_mem z.2)
      change x.val * (ideleNorm y.val)⁻¹ ∈ T at h
      rwa [← hxy, mul_inv_cancel_right] at h
    refine Subgroup.mem_sup.mpr ⟨⟨_, ha⟩, ⟨_, rfl⟩, z, ⟨y, rfl⟩, Subtype.ext hxy⟩
  · rintro x ⟨a, ha⟩
    change diagonal K a = x.val at ha
    show f x.val = 1
    rw [← ha, hd]
  · rintro x ⟨y, rfl⟩
    have h : ideleNorm (K := K) (L := L) y.val ∈
        (diagonal K).range ⊔ (ideleNorm (K := K) (L := L)).range := Subgroup.mem_sup_right ⟨y.val, rfl⟩
    change f (ideleNorm y.val) = 1
    exact MonoidHom.mem_ker.mp (hker.symm ▸ h)

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.restrictedIdelicArtin_ker
