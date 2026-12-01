import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ShortArcHaar
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.ZMod.Units

/-! # A rational rotation sampled from the endpoint of an enclosing arc -/

open Set Finset
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
noncomputable section

private theorem numerator_unit (q : ℚ) : IsUnit (q.num : ZMod q.den) := by
  have h := (ZMod.isUnit_iff_coprime q.num.natAbs q.den).mpr q.reduced
  cases hn : q.num with
  | ofNat n =>
    rw [hn] at h
    change IsUnit (((n:ℕ):ℤ):ZMod q.den)
    rw [Int.cast_natCast]
    exact h
  | negSucc n => simpa [hn,Int.cast_negSucc] using h.neg

/-- In a period of a rational rotation based at the right endpoint,
at least floor(Lx)+1 of the L ticks stay in the closed arc of length x.
The endpoint tick is retained even when the denominator is one. -/
theorem closing_residue_count (q : ℚ) (r : ℝ) (hr : 0≤r) (hr' : r<1) :
    let A := univ.filter fun j : Fin q.den => ((r:UnitAddCircle)+j.val • ((q:ℝ):UnitAddCircle))∈forwardUnitArc r
    ⌊r*(q.den:ℝ)⌋₊+1≤A.card := by
  classical
  intro A
  let L := q.den
  letI : NeZero L := ⟨q.den_ne_zero⟩
  have hL : (0:ℝ)<L := Nat.cast_pos.mpr q.den_pos
  let k := ⌊r*(L:ℝ)⌋₊+1
  have hk : k≤L := Nat.succ_le_of_lt (Nat.floor_lt (mul_nonneg hr hL.le) |>.mpr
    (by simpa only [one_mul] using mul_lt_mul_of_pos_right hr' hL))
  let u := (numerator_unit q).unit
  have hn : (u:ZMod L)=(q.num:ZMod L) := (numerator_unit q).unit_spec
  have hturn : ZMod.toAddCircle (u:ZMod L)=((q:ℝ):UnitAddCircle) := by
    rw [hn,ZMod.toAddCircle_intCast,Rat.cast_def]
  let t (i : Fin k) : ZMod L := -(i.val:ZMod L)*(u⁻¹:Units (ZMod L))
  have hcancel (i : Fin k) : t i*(u:ZMod L)=-(i.val:ZMod L) := by
    simp only [t,mul_assoc,Units.inv_mul, mul_one]
  let idx (i : Fin k) : Fin L := ⟨(t i).val,ZMod.val_lt _⟩
  have hidx (i : Fin k) : idx i∈A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have he : (idx i).val • ((q:ℝ):UnitAddCircle)=-((i.val/(L:ℝ):ℝ):UnitAddCircle) := by
      rw [←hturn,←map_nsmul,nsmul_eq_mul,show ((idx i).val:ZMod L)=t i from ZMod.natCast_zmod_val _,
        hcancel,map_neg,ZMod.toAddCircle_natCast]
    refine ⟨r-i.val/(L:ℝ),⟨?_,sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hL.le)⟩,?_⟩
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hL).mpr
      exact (Nat.cast_le.mpr (show i.val≤⌊r*(L:ℝ)⌋₊ from Nat.le_of_lt_succ i.isLt)).trans
        (Nat.floor_le (mul_nonneg hr hL.le))
    · rw [AddCircle.coe_sub,he,sub_eq_add_neg]
  let f (i : Fin k) : A := ⟨idx i,hidx i⟩
  have hf : Function.Injective f := by
    intro i j h
    have hv : t i=t j := (ZMod.val_injective L) (congrArg (fun b : A => b.val.val) h)
    have hh := congrArg (·*(u:ZMod L)) hv
    rw [hcancel,hcancel,neg_inj] at hh
    have hval := congrArg ZMod.val hh
    exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hk),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hk)] using hval)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hf

#print axioms closing_residue_count
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
