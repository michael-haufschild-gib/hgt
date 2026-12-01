import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Ring

/-! Relations between integral group algebra elements over a
field of characteristic p descend to relations modulo p.
An additive retraction to the prime field preserves multiplication
by integral group algebra elements. -/

noncomputable section

namespace UpperTheory.V.FW

def toK (k G : Type) [CommRing k] [Monoid G] : MonoidAlgebra ℤ G →+* MonoidAlgebra k G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom k)

private theorem exists_primeField_retraction (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] :
    ∃ r : k →+ ZMod l, r 1 = 1 := by
  letI := ZMod.algebra k l
  let f : ZMod l →ₗ[ZMod l] k := LinearMap.toSpanSingleton (ZMod l) k 1
  have hinj : f.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    simp only [f, LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_one] at hab
    exact (algebraMap (ZMod l) k).injective hab
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (K := ZMod l) f hinj
  refine ⟨r.toAddMonoidHom, ?_⟩
  simpa [f] using LinearMap.congr_fun hr 1

private theorem map_mul_integralGroupAlgebra {k k' G : Type} [CommRing k] [CommRing k'] [CommGroup G]
    (r : k →+ k') (x : MonoidAlgebra k G) (a : MonoidAlgebra ℤ G) :
    MonoidAlgebra.map r (x * toK k G a) = MonoidAlgebra.map r x * toK k' G a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, mul_add, MonoidAlgebra.map_add, ha, hb, map_add, mul_add]
  | single g n =>
    ext h
    simp only [toK, MonoidAlgebra.mapRingHom_single, eq_intCast, MonoidAlgebra.coeff_map,
      Finsupp.mapRange_apply, MonoidAlgebra.coeff_mul_single_apply]
    simpa only [zsmul_eq_mul, mul_comm] using r.map_zsmul n (x.coeff (h * g⁻¹))

private theorem exists_mul_prime_of_toK_eq_zero (l : ℕ) {G : Type} [CommGroup G]
    (y : MonoidAlgebra ℤ G) (hy : toK (ZMod l) G y = 0) :
    ∃ z, y = z * (l : MonoidAlgebra ℤ G) := by
  classical
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.mapRange (fun n : ℤ => n / (l : ℤ)) (by simp) y.coeff), ?_⟩
  ext g
  have hg : (l : ℤ) ∣ y.coeff g := by
    have h := congrArg (fun w : MonoidAlgebra (ZMod l) G => w.coeff g) hy
    simp only [toK, MonoidAlgebra.coeff_mapRingHom, eq_intCast, MonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h
    exact (CharP.intCast_eq_zero_iff (ZMod l) l _).mp h
  rw [MonoidAlgebra.natCast_def, MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one,
    MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, Int.ediv_mul_cancel hg]

theorem descZ (l : ℕ) [Fact l.Prime] (k G : Type) [Field k] [CharP k l] [CommGroup G]
    (x a b : MonoidAlgebra ℤ G) (hx : toK k G x ∈ Ideal.span {toK k G a, toK k G b}) :
    x ∈ Ideal.span {a, b, (l : MonoidAlgebra ℤ G)} := by
  obtain ⟨r, hr⟩ := exists_primeField_retraction l k
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hx
  have h₁ : MonoidAlgebra.map r (1 : MonoidAlgebra k G) = 1 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.map_single, hr, MonoidAlgebra.one_def]
  have h₂ := map_mul_integralGroupAlgebra r 1 x
  rw [one_mul, h₁, one_mul, ← huv, MonoidAlgebra.map_add, map_mul_integralGroupAlgebra,
    map_mul_integralGroupAlgebra] at h₂
  have hs : Function.Surjective (toK (ZMod l) G) :=
    MonoidAlgebra.map_surjective (Int.castRingHom (ZMod l) : ℤ →+ ZMod l) ZMod.intCast_surjective
  obtain ⟨u', hu⟩ := hs (MonoidAlgebra.map r u)
  obtain ⟨v', hv⟩ := hs (MonoidAlgebra.map r v)
  obtain ⟨z, hz⟩ := exists_mul_prime_of_toK_eq_zero l (x - (u' * a + v' * b)) (by
    rw [map_sub, map_add, map_mul, map_mul, hu, hv, h₂, sub_self])
  have he : x = u' * a + v' * b + z * (l : MonoidAlgebra ℤ G) := by rw [← hz]; ring
  rw [he]
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

end UpperTheory.V.FW

#print axioms UpperTheory.V.FW.descZ
