import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteRationalTorsion
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The n-torsion in the rational circle has coordinates in `ZMod n`, with one mapping to one over n. -/

namespace QZ

def torsionAt (n : ℕ) : AddSubgroup QZ :=
  (nsmulAddMonoidHom (α := QZ) n).ker

theorem mem_torsionAt_iff (n : ℕ) (x : QZ) :
    x ∈ torsionAt n ↔ n • x = 0 := Iff.rfl

private theorem torsionAt_eq_zmultiples {n : ℕ} (hn : 0 < n) :
    torsionAt n = AddSubgroup.zmultiples (mk (1 / n)) := by
  ext x
  rw [mem_torsionAt_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ := exists_eq_nsmul_mk_one_div hn hx
    exact ⟨m, natCast_zsmul _ _⟩
  · rintro ⟨m, rfl⟩
    rw [smul_comm, nsmul_mk_one_div, smul_zero]

private def torsionGenerator (n : ℕ) : torsionAt n :=
  ⟨mk (1 / n), nsmul_mk_one_div n⟩

private theorem mem_zmultiples_torsionGenerator {n : ℕ} (hn : 0 < n) (x : torsionAt n) :
    x ∈ AddSubgroup.zmultiples (torsionGenerator n) := by
  obtain ⟨m, hm⟩ := exists_eq_nsmul_mk_one_div hn x.2
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, Subtype.ext ((natCast_zsmul _ _).trans hm.symm)⟩

noncomputable def zmodTorsionEquiv {n : ℕ} (hn : 0 < n) : ZMod n ≃+ torsionAt n :=
  zmodAddEquivOfGenerator (mem_zmultiples_torsionGenerator hn) (by
    rw [torsionAt_eq_zmultiples hn, Nat.card_zmultiples, addOrderOf_mk_one_div hn])

noncomputable def zmodToQZ (n : ℕ) [NeZero n] : ZMod n →+ QZ :=
  (torsionAt n).subtype.comp (zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).toAddMonoidHom

theorem zmodToQZ_one (n : ℕ) [NeZero n] : zmodToQZ n 1 = mk (1 / n) := by
  change ((zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n)) 1 : torsionAt n) : QZ) = _
  rw [zmodTorsionEquiv, zmodAddEquivOfGenerator_apply_one]
  rfl

theorem zmodToQZ_apply (n : ℕ) [NeZero n] (a : ZMod n) :
    zmodToQZ n a = mk ((a.val : ℚ) / n) := by
  have ha : a = a.val • (1 : ZMod n) := by
    simpa only [nsmul_eq_mul, mul_one] using (ZMod.natCast_zmod_val a).symm
  calc
    zmodToQZ n a = zmodToQZ n (a.val • (1 : ZMod n)) := congrArg (zmodToQZ n) ha
    _ = a.val • mk (1 / n) := by rw [map_nsmul, zmodToQZ_one]
    _ = mk ((a.val : ℚ) / n) := by rw [← mk_nsmul, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem zmodToQZ_injective (n : ℕ) [NeZero n] : Function.Injective (zmodToQZ n) :=
  Subtype.val_injective.comp (zmodTorsionEquiv _).injective

theorem mem_range_zmodToQZ_iff (n : ℕ) [NeZero n] {x : QZ} :
    x ∈ (zmodToQZ n).range ↔ n • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n)) y).2
  · intro hx
    obtain ⟨y, hy⟩ := (zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

end QZ

#print axioms QZ.zmodTorsionEquiv
