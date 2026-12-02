import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Freedom
import Mathlib.Analysis.Real.Cardinality

/-! # What rational linearity permits inside a real energy window -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

/-- Rational translates along a nonzero energy step meet every open interval. -/
theorem rational_step (c : ℝ) {h a b : ℝ} (nonzero : h≠0) (lt : a<b) :
    ∃ q : ℚ, c+(q:ℝ)*h∈Set.Ioo a b := by
  have positive {d : ℝ} (hd : 0<d) : ∃ q : ℚ, c+(q:ℝ)*d∈Set.Ioo a b := by
    obtain ⟨q,lo,hi⟩ := exists_rat_btwn (div_lt_div_of_pos_right (sub_lt_sub_right lt c) hd)
    exact ⟨q,by linarith only [(div_lt_iff₀ hd).mp lo],by linarith only [(lt_div_iff₀ hd).mp hi]⟩
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · obtain ⟨q,hit⟩ := positive (neg_pos.mpr neg)
    exact ⟨-q,by simpa only [Rat.cast_neg,neg_mul,mul_neg] using hit⟩
  · exact positive pos

/-- A map fixing one nonzero energy either fixes every energy or has a point in
every open rectangle of input and output energies. -/
theorem graph_in_window (T : ℝ →ₗ[ℚ] ℝ) {E : ℝ} (nz : E≠0) (fixed : T E=E)
    {u : ℝ} (moves : T u≠u) {a b c d : ℝ} (ab : a<b) (cd : c<d) :
    ∃ z∈Set.Ioo a b, T z∈Set.Ioo c d := by
  let δ := T u-u
  have dn : δ≠0 := sub_ne_zero.mpr moves
  obtain ⟨q,diff⟩ := rational_step 0 dn (show c-b<d-a by linarith only [ab,cd])
  rw [zero_add] at diff
  let v := (q:ℝ)*δ
  have lo : c-b<v := diff.1
  have hi : v<d-a := diff.2
  have overlap : max a (c-v) < min b (d-v) := by
    apply lt_min
    · exact max_lt ab (by linarith only [lo])
    · exact max_lt (by linarith only [hi]) (sub_lt_sub_right cd v)
  obtain ⟨r,hit⟩ := rational_step ((q:ℝ)*u) nz overlap
  let z := (q:ℝ)*u+(r:ℝ)*E
  have inside : z∈Set.Ioo a b := ⟨(le_max_left _ _).trans_lt hit.1,hit.2.trans_le (min_le_left _ _)⟩
  have left : c-v<z := (le_max_right _ _).trans_lt hit.1
  have right : z<d-v := hit.2.trans_le (min_le_right _ _)
  have image : T z=z+v := by
    change T (q • u+r • E)=_
    rw [map_add,map_smul,map_smul,fixed]
    simp only [Rat.smul_def,z,v,δ]
    ring
  exact ⟨z,inside,image.symm ▸ ⟨by linarith only [left],by linarith only [right]⟩⟩

/-- Without any calibration, failure to be a real scalar makes the output energy
unbounded below on every open input interval. -/
theorem arbitrarily_low (T : ℝ →ₗ[ℚ] ℝ) (nonlinear : ¬∀ e, T e=T 1*e)
    {a b : ℝ} (ab : a<b) (L : ℝ) : ∃ z∈Set.Ioo a b, T z<L := by
  let c := T 1
  obtain ⟨u,moves⟩ := not_forall.mp nonlinear
  let δ := T u-c*u
  have nz : δ≠0 := sub_ne_zero.mpr moves
  let M := max (c*a) (c*b)
  obtain ⟨q,diff⟩ := rational_step 0 nz (show L-M-1<L-M from sub_lt_self _ zero_lt_one)
  rw [zero_add] at diff
  obtain ⟨r,hit⟩ := rational_step ((q:ℝ)*u) one_ne_zero ab
  let z := (q:ℝ)*u+(r:ℝ)*1
  have inside : z∈Set.Ioo a b := hit
  have bounded : c*z≤M := by
    rcases le_total 0 c with pos|neg
    · exact (mul_le_mul_of_nonneg_left inside.2.le pos).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left inside.1.le neg).trans (le_max_left _ _)
  have value : T z=c*z+(q:ℝ)*δ := by
    change T (q • u+r • (1:ℝ))=_
    rw [map_add,map_smul,map_smul]
    simp only [Rat.smul_def,z,δ,c]
    ring
  exact ⟨z,inside,by linarith only [value,bounded,diff.2]⟩

/-- A rational projection onto a countably generated energy space can agree with
every measured energy and take each of those values densely on the real line. -/
theorem dense_fibres {S : Set ℝ} (count : S.Countable) :
    ∃ T : ℝ →ₗ[ℚ] ℝ, (∀ x∈Submodule.span ℚ S, T x=x) ∧
      ∀ w∈Submodule.span ℚ S, ∀ a b : ℝ, a<b → ∃ z∈Set.Ioo a b, z≠w ∧ T z=w := by
  let V := Submodule.span ℚ S
  haveI : Countable S := count.to_subtype
  have small : (V : Set ℝ).Countable := by
    have eqn : V=LinearMap.range (Finsupp.linearCombination ℚ ((↑) : S → ℝ)) := by
      rw [Finsupp.range_linearCombination,Subtype.range_coe]
    rw [eqn]
    exact Set.countable_range _
  obtain ⟨x,outside⟩ := (small.dense_compl ℝ).nonempty
  obtain ⟨C,comp⟩ := V.exists_isCompl
  let T := V.projection C comp
  have fixes (u : ℝ) (hu : u∈V) : T u=u := Submodule.projection_apply_of_mem_left comp hu
  have mem : T x∈V := Submodule.projection_apply_mem comp x
  let h := x-T x
  have nonzero : h≠0 := sub_ne_zero.mpr fun eqn => outside (eqn.symm ▸ mem)
  have zero : T h=0 := by rw [show h=x-T x from rfl,map_sub,fixes _ mem,sub_self]
  refine ⟨T,fixes,?_⟩
  intro w hw a b ab
  have meet {l r : ℝ} (lr : l<r) : ∃ z∈Set.Ioo l r, T z=w := by
    obtain ⟨q,hit⟩ := rational_step w nonzero lr
    refine ⟨w+(q:ℝ)*h,hit,?_⟩
    change T (w+q • h)=_
    rw [map_add,map_smul,fixes _ hw,zero,smul_zero,add_zero]
  obtain ⟨m,am,mb⟩ := exists_between ab
  rcases le_total w m with low|high
  · obtain ⟨z,hz,read⟩ := meet mb
    exact ⟨z,⟨am.trans hz.1,hz.2⟩,(low.trans_lt hz.1).ne',read⟩
  · obtain ⟨z,hz,read⟩ := meet am
    exact ⟨z,⟨hz.1,hz.2.trans mb⟩,(hz.2.trans_le high).ne,read⟩

#print axioms graph_in_window
#print axioms arbitrarily_low
#print axioms dense_fibres

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
