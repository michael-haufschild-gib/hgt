import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Product
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.Sharpness

/-! # A dimension-free comparison of two phase populations

Cover the circle by consecutive closed arcs. The occupied product
cells overestimate the true mass, which is the required direction
even if the sets meet along grid faces. -/

open MeasureTheory Set Matrix Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩
variable {K q d : ℕ}
open private unitPhaseTurn unitPhaseTurn_mem coe_unitPhaseTurn from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.CircularArcRange
open private chord_upper from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.Sharpness

abbrev Phases (d : ℕ) := Fin d → UnitAddCircle

def arc (i : Fin q) :=
  (fun z : UnitAddCircle => z + -((i.val/(q:ℝ):ℝ):UnitAddCircle)) ⁻¹'
    forwardUnitArc (1/(q:ℝ))

def cell (x : Word q d) := Set.univ.pi fun k => arc (x k)

private theorem mass_arc [NeZero q] (i : Fin q) :
    volume (arc i)=ENNReal.ofReal (1/(q:ℝ)) := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hw : 1/(q:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr hq⟩
  unfold arc
  exact ((measurePreserving_add_right volume _).measure_preimage
    (isClosed_forwardUnitArc _).measurableSet.nullMeasurableSet).trans
      (volume_forwardUnitArc_full ⟨_,hw⟩)

private theorem mass_cell [NeZero q] (x : Word q d) :
    volume.real (cell x)=1/(q:ℝ)^d := by
  rw [measureReal_def,cell,volume_pi_pi]
  simp only [ENNReal.toReal_pow,mass_arc,ENNReal.toReal_ofReal (by positivity :
    0 ≤ 1/(q:ℝ)),Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow,one_pow]

private theorem cover [NeZero q] (z : UnitAddCircle) :
    ∃ i : Fin q, z ∈ arc i := by
  let t := unitPhaseTurn z
  have ht : t ∈ Ico (0:ℝ) 1 := unitPhaseTurn_mem z
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let a := ⌊t*(q:ℝ)⌋₊
  have ha : (a:ℝ) ≤ t*q := Nat.floor_le (mul_nonneg ht.1 hq.le)
  have hb : t*q < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : a < q := by
    have h : (a:ℝ) < q := ha.trans_lt (by simpa using mul_lt_mul_of_pos_right ht.2 hq)
    exact_mod_cast h
  refine ⟨⟨a,hl⟩,t-a/(q:ℝ),⟨sub_nonneg.mpr ((div_le_iff₀ hq).mpr ha),?_⟩,?_⟩
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hq]
    linarith only [hb]
  · change ((t-a/(q:ℝ):ℝ):UnitAddCircle)=z+ -((a/(q:ℝ):ℝ):UnitAddCircle)
    rw [AddCircle.coe_sub,show (t:UnitAddCircle)=z from coe_unitPhaseTurn z,sub_eq_add_neg]

def boxes (q : ℕ) (A : Set (Phases d)) : Finset (Word q d) := by
  classical
  exact Finset.univ.filter fun x => ∃ z ∈ A, z ∈ cell x

theorem boxes_spec {x : Word q d} {A : Set (Phases d)} :
    x ∈ boxes q A ↔ ∃ z ∈ A, z ∈ cell x := by
  classical
  simp only [boxes,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mass_boxes (q : ℕ) [NeZero q] (A : Set (Phases d)) :
    volume.real A ≤ fraction (boxes q A) := by
  have hs : A ⊆ ⋃ x ∈ boxes q A, cell x := by
    intro z hz
    choose x hx using fun i => cover (q:=q) (z i)
    have h : z ∈ cell x := fun i _ => hx i
    exact mem_iUnion₂.mpr ⟨x,boxes_spec.mpr ⟨z,hz,h⟩,h⟩
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le (boxes q A) cell).trans_eq
  simp only [mass_cell,Finset.sum_const,nsmul_eq_mul,mul_one_div,fraction]

private theorem lift {i : Fin q} {z : UnitAddCircle} (hz : z ∈ arc i) :
    ∃ t : ℝ, t ∈ Icc (0:ℝ) (1/(q:ℝ)) ∧ z = ((t+i.val/(q:ℝ):ℝ):UnitAddCircle) := by
  obtain ⟨t,ht,he⟩ := hz
  change (t:UnitAddCircle) = z+ -((i.val/(q:ℝ):ℝ):UnitAddCircle) at he
  refine ⟨t,ht,?_⟩
  rw [AddCircle.coe_add,he]
  abel

private theorem adjacent (hq : 4 ≤ q) {i j : Fin q} (hij : steps i j ≤ 1)
    {x y : UnitAddCircle} (hx : x ∈ arc i) (hy : y ∈ arc j) :
    ‖fourier 1 x-fourier 1 y‖ ≤ 16/(q:ℝ) := by
  obtain ⟨a,ha,he⟩ := lift hx
  obtain ⟨b,hb,hf⟩ := lift hy
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith only [hq']
  have hi : (i.val:ℝ) ≤ j.val+1 := by
    exact_mod_cast (show i.val ≤ j.val+1 by unfold steps at hij; omega)
  have hj : (j.val:ℝ) ≤ i.val+1 := by
    exact_mod_cast (show j.val ≤ i.val+1 by unfold steps at hij; omega)
  have hi' := div_le_div_of_nonneg_right hi hp.le
  have hj' := div_le_div_of_nonneg_right hj hp.le
  rw [add_div] at hi' hj'
  let t := (b+j.val/(q:ℝ))-(a+i.val/(q:ℝ))
  have ht : |t| ≤ 4/(q:ℝ)/2 := by
    have he' : 4/(q:ℝ)/2 = 2*(1/(q:ℝ)) := by ring
    rw [he']
    apply abs_le.mpr
    unfold t
    constructor <;> linarith only [hi',hj',ha.1,ha.2,hb.1,hb.2]
  have hyx : y=x+(t:UnitAddCircle) := by
    unfold t
    rw [AddCircle.coe_sub,←he,←hf]
    abel
  rw [hyx,fourier_one,fourier_one]
  apply (chord_upper x (x:=4/(q:ℝ)) ⟨by positivity,(div_le_one hp).mpr hq'⟩ ht).trans
  rw [zeroGateArcTolerance]
  have hs := Real.sin_le (by positivity : 0 ≤ Real.pi*(4/(q:ℝ))/2)
  apply (mul_le_mul_of_nonneg_left hs two_pos.le).trans
  have hh := div_le_div_of_nonneg_right Real.pi_lt_four.le hp.le
  rw [show 2*(Real.pi*(4/(q:ℝ))/2)=4*(Real.pi/(q:ℝ)) by ring,
    show 16/(q:ℝ)=4*(4/(q:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

/-- Two populations in any dimension contain a pair with at most
qr exceptional coordinates once their mass product exceeds 2⁻ʳ. -/
theorem populations (hq : 4 ≤ q) (r : ℕ) (A B : Set (Phases d))
    (h : 1 < (2:ℝ)^r*(volume.real A*volume.real B)) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ S : Finset (Fin d), S.card < q*r ∧
      ∀ k ∉ S, ‖fourier 1 (x k)-fourier 1 (y k)‖ ≤ 16/(q:ℝ) := by
  haveI : NeZero q := ⟨by omega⟩
  have ha := mass_boxes q A
  have hb := mass_boxes q B
  have hc := mul_le_mul ha hb measureReal_nonneg (measureReal_nonneg.trans ha)
  have hd := mul_le_mul (block_gain (q:=q) r) hc
    (mul_nonneg measureReal_nonneg measureReal_nonneg)
    (pow_nonneg (zero_le_one.trans (gain_one q)) _)
  obtain ⟨u,hu,v,hv,hS⟩ := select_cells _ _ (h.trans_le hd)
  obtain ⟨x,hx,hux⟩ := boxes_spec.mp hu
  obtain ⟨y,hy,hvy⟩ := boxes_spec.mp hv
  refine ⟨x,hx,y,hy,distant u v,hS,?_⟩
  intro i hi
  have hnear : steps (u i) (v i) ≤ 1 := le_of_not_gt fun he =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩)
  exact adjacent hq hnear (hux i (mem_univ _)) (hvy i (mem_univ _))

#print axioms populations

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
