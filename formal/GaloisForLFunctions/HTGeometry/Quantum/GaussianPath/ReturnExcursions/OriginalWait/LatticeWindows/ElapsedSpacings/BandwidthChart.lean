import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PathBasis
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Capacity
import Mathlib.Data.Fin.Tuple.Sort

/-! # Affine winding constraints measured from a specified origin -/

open Set Finset
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
open CollisionSpacings
noncomputable section

/-- The pivot uses the full velocity bandwidth. The bounded integer l selects
one of the possible residual shifts. All m transverse errors are tested. -/
def WindingChart {I : Type*} {m : ℕ} (w c : I→ℝ) (a b : I) (t r : ℝ)
    (e : Fin (m+1) ≃ {i : I // i≠a}) (n l : ℤ) (rho : Fin m→ℝ) : Prop :=
  |t*(w a-w b)-n|≤1+r ∧ -(2*(m:ℤ))≤l ∧ l≤2*(m:ℤ) ∧ (∑ j, rho j≤3*r/2) ∧
    AdmissibleBoxScales m ((4:ℝ)^m) rho ∧ ∃ q : Fin m→ℤ, ∀ j,
      |((n:ℝ)+(c a-c b)+(l:ℝ)*(r/(2*m)))*direction w b e j-edgeGap c e j-q j| < rho j

/-- Sorting the lifted residuals controls their total variation. The diameter
pair bounds every normalized edge by one, so rounding its residual costs only
half an additional arc width across the entire path. -/
theorem chart_of_lift {I : Type*} {m : ℕ} (w c : I→ℝ) {a b : I} (hg : w b<w a)
    (hband : ∀ i j, |w i-w j|≤w a-w b) (hc : ∀ i, c i∈Ico (0:ℝ) 1)
    (e₀ : Fin (m+1) ≃ {i : I // i≠a}) (hm : 0 < m) {t p r : ℝ} (hr : 0<r) (hsmall : 12*r≤1)
    (k : I→ℤ) (hk : ∀ i, |t*w i-(c i+k i)-p|≤r/2) :
    ∃ e : Fin (m+1) ≃ {i : I // i≠a}, ∃ n l rho, WindingChart w c a b t r e n l rho := by
  let f i := t*w i-(c i+k i)-p
  let e := (Tuple.sort (fun j => f (e₀ j).val)).trans e₀
  let v (j : Fin (m+1)) := f (e j).val
  have hmono : Monotone v := Tuple.monotone_sort (fun j => f (e₀ j).val)
  let d (j : Fin m) := v j.succ-v j.castSucc
  have hd (j) : 0≤d j := sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))
  have hbounds (i) : -(r/2)≤f i ∧ f i≤r/2 := abs_le.mp (hk i)
  have hsum : ∑ j,d j ≤ r := by
    simp only [d,Finset.sum_sub_distrib]
    have hlast : v (Fin.last m) ≤ r/2 := (hbounds _).2
    have hfirst : -(r/2) ≤ v 0 := (hbounds _).1
    linarith only [Fin.sum_univ_succ v,Fin.sum_univ_castSucc v,hlast,hfirst]
  let n := k a-k b
  let x := f a-f b
  have hx : |x|≤r := abs_le.mpr ⟨by dsimp only [x]; linarith only [(hbounds a).1,(hbounds b).2],
    by dsimp only [x]; linarith only [(hbounds a).2,(hbounds b).1]⟩
  have hw : (n:ℝ)+(c a-c b)+x=t*(w a-w b) := by dsimp only [n,x,f]; push_cast; ring
  let h := r/(2*m)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh : 0<h := div_pos hr (by positivity)
  have hrh : (2*(m:ℝ))*h=r := by dsimp only [h]; field_simp
  let l := ⌊x/h⌋
  have hl₀ : (l:ℝ)*h≤x := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hl₁ : x<((l:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  have hgrid : |(l:ℝ)*h-x|<h := abs_lt.mpr ⟨by linarith only [hl₁],by linarith only [hl₀,hh]⟩
  have hlLow : -(2*(m:ℤ)) ≤ l := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀ hh]
    push_cast
    linarith only [hrh,(abs_le.mp hx).1]
  have hlHi : l ≤ 2*(m:ℤ) := by
    have hmul : (l:ℝ)*h≤(2*(m:ℝ))*h := hl₀.trans ((abs_le.mp hx).2.trans_eq hrh.symm)
    exact_mod_cast (le_of_mul_le_mul_right hmul hh)
  let rho j := d j+h
  have htotal : ∑ j,rho j ≤ 3*r/2 := by
    simp only [rho,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hsum,hrh]
  have hcap := sum_radius_capacity (r:=3*r/4) hm rho (fun j => add_pos_of_nonneg_of_pos (hd j) hh)
    (by linarith only [htotal]) (by linarith only [hsmall])
  refine ⟨e,n,l,rho,?_,hlLow,hlHi,htotal,hcap,fun j => k (e j.succ).val-k (e j.castSucc).val,fun j => ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [hw,(abs_le.mp hx).1,(abs_le.mp hx).2,(hc a).1,(hc a).2,(hc b).1,(hc b).2]
  · let y := direction w b e j
    have hy : |y|≤1 := by
      change |edgeGap w e j/(w a-w b)|≤1
      rw [abs_div,abs_of_pos (sub_pos.mpr hg)]
      exact (div_le_one (sub_pos.mpr hg)).mpr (hband _ _)
    have hy' : (w a-w b)*y=edgeGap w e j := by dsimp only [y,direction]; field_simp [(sub_pos.mpr hg).ne']
    have hold : ((n:ℝ)+(c a-c b)+x)*y-edgeGap c e j-((k (e j.succ).val:ℝ)-k (e j.castSucc).val)=d j := by
      rw [hw,mul_assoc,hy']; dsimp only [d,v,f,edgeGap]; ring
    have hpert : |((l:ℝ)*h-x)*y|<h := by
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_eq (mul_one _)).trans_lt hgrid
    change |((n:ℝ)+(c a-c b)+(l:ℝ)*h)*y-edgeGap c e j-↑(k (e j.succ).val-k (e j.castSucc).val)|<d j+h
    rw [Int.cast_sub (R:=ℝ) (k (e j.succ).val) (k (e j.castSucc).val),show ((n:ℝ)+(c a-c b)+(l:ℝ)*h)*y-edgeGap c e j-((k (e j.succ).val:ℝ)-k (e j.castSucc).val)=
      d j+((l:ℝ)*h-x)*y by rw [←hold]; ring]
    exact (abs_add_le ..).trans_lt (add_lt_add_of_le_of_lt (abs_of_nonneg (hd j)).le hpert)

#print axioms chart_of_lift
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
