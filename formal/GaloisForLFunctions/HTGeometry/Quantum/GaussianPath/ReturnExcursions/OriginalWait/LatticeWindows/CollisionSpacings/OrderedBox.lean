import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PathBasis
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Capacity
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.FaceGeometry
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorted phase spacings at an affordable collision -/

open Set Finset
open scoped BigOperators
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
open EmptyVisitFlux
open private lifts_at_visit from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.FaceGeometry
noncomputable section

private theorem phase_gap {I : Type*} (w : I → ℝ) (t : ℝ) (i j : I) :
    ((t*(w i-w j):ℝ):UnitAddCircle)=flow w t i-flow w t j := by
  rw [mul_sub,AddCircle.coe_sub]; rfl

/-- Sorting the phases after removing one colliding level represents a scalar
fit by nonnegative transverse winding errors with total at most one arc width. -/
theorem sorted_winding {I : Type*} [Fintype I] {m : ℕ} {a b : I} (w : I → ℝ)
    (e₀ : Fin (m+1) ≃ {i : I // i≠a}) {z r : ℝ} (hz : 0<z) (hr : 0≤r)
    (hgap : w b<w a) (hc : flow w z a=flow w z b) (hf : flow w z∈enclosingUnitArc r) :
    ∃ n : ℤ, 0<n ∧ (n:ℝ)=z*(w a-w b) ∧ ∃ e : Fin (m+1) ≃ {i : I // i≠a},
      ∃ q : Fin m → ℤ, let d := fun j => (n:ℝ)*direction w b e j-q j
        (∀ j, 0≤d j) ∧ ∑ j, d j ≤ r := by
  have hn₀ : ((z*(w a-w b):ℝ):UnitAddCircle)=0 := by rw [phase_gap,hc,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hn₀
  rw [zsmul_eq_mul,mul_one] at hn
  have hnpos : (0:ℝ)<n := hn.symm ▸ mul_pos hz (sub_pos.mpr hgap)
  obtain ⟨s,hs⟩ := lifts_at_visit hr hf
  choose p hp hphase using hs
  let f (j : Fin (m+1)) := p (e₀ j).val
  let e := (Tuple.sort f).trans e₀
  let v (j : Fin (m+1)) := p (e j).val
  have hmono : Monotone v := Tuple.monotone_sort f
  have hq (j : Fin m) : ∃ q : ℤ, (n:ℝ)*direction w b e j-q=v j.succ-v j.castSucc := by
    have hh : ((z*edgeGap w e j-(v j.succ-v j.castSucc):ℝ):UnitAddCircle)=0 := by
      dsimp only [edgeGap,v]
      rw [AddCircle.coe_sub, phase_gap, AddCircle.coe_sub,hphase,hphase,sub_sub_sub_cancel_right,sub_self]
    obtain ⟨q,hq⟩ := (AddCircle.coe_eq_zero_iff 1).mp hh
    rw [zsmul_eq_mul,mul_one] at hq
    refine ⟨q,?_⟩
    have heq : (n:ℝ)*direction w b e j=z*edgeGap w e j := by
      rw [direction,hn]
      field_simp [(sub_pos.mpr hgap).ne']
    rw [heq]
    linarith only [hq]
  choose q hq using hq
  refine ⟨n,by exact_mod_cast hnpos,hn,e,q,?_⟩
  dsimp only
  simp_rw [hq]
  refine ⟨fun j => sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j)),?_⟩
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ v,Fin.sum_univ_castSucc v,(hp (e (Fin.last m)).val).2,(hp (e 0).val).1,
    show v (Fin.last m)=p (e (Fin.last m)).val from rfl,show v 0=p (e 0).val from rfl]

/-- Each error can be padded by a positive common allowance while retaining
all transverse directions and an exponential admissible winding horizon. -/
theorem padded_winding {m : ℕ} {r : ℝ} (hm : 0 < m) (hr : 0<r) (hsmall : 16*r≤1)
    (d : Fin m → ℝ) (hd : ∀ j, 0≤d j) (hs : ∑ j, d j ≤ r) :
    ∃ rho : Fin m → ℝ, (∀ i, |d i|<rho i) ∧ (∑ i, rho i ≤ 2*r) ∧
      AdmissibleBoxScales m ((4:ℝ)^m) rho := by
  let rho i := d i + r/(m:ℝ)
  have hm' : (0:ℝ)< m := Nat.cast_pos.mpr hm
  have hpad (i) : |d i|<rho i := by rw [abs_of_nonneg (hd i)]; exact lt_add_of_pos_right _ (div_pos hr hm')
  have hsum : ∑ i, rho i ≤ 2*r := by
    simp only [rho,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show (m:ℝ)*(r/(m:ℝ))=r by field_simp]
    linarith only [hs]
  exact ⟨rho,hpad,hsum,sum_radius_capacity hm rho (fun i => (abs_nonneg _).trans_lt (hpad i)) hsum hsmall⟩

#print axioms sorted_winding
#print axioms padded_winding
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
