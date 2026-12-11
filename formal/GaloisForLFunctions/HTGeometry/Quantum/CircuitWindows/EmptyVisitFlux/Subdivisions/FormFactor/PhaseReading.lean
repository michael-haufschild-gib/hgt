import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FormFactor.SignVariance
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindingClasses

/-! # Odd trace intensity on a single contact-index progression -/
open Filter MeasureTheory Set Topology
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
open private nat_turn from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindingClasses

/-- Unnormalized spectral form factor at the (2m+1)-st midpoint harmonic. -/
def intensity (E : I→ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ‖∑ l, (AddCircle.toCircle (((t/2*E l/(2*Real.pi):ℝ):UnitAddCircle)):ℂ)^(2*m+1)‖^2

/-- The two endpoint phases are fixed on this contact-index parity. -/
def pinnedTerm (r : ℝ) (a : Fin 2) (m : ℕ) : ℂ :=
  (AddCircle.toCircle ((((r-(a:ℕ)-1)/2:ℝ):UnitAddCircle)):ℂ)^(2*m+1)

abbrev Level {i j : I} (h : j≠i) := {l : {l : I // l≠i} // l≠⟨j,h⟩}

/-- Free midpoint phases measured relative to the faster endpoint. -/
def midPhases (E : I→ℝ) (i j : I) (h : j≠i) (t : ℝ) : UnitAddTorus (Level h) :=
  fun l => ((t/2*(E l.val.val-E i)/(2*Real.pi):ℝ):UnitAddCircle)

theorem pair_intensity (E : I→ℝ) (i j : I) (he : E j<E i) (r : ℝ) (a : Fin 2) (k m : ℕ) :
    let h : j≠i := fun eq => he.ne (congrArg E eq)
    let t := pairDate E i j r (2*k+a)
    intensity E m t = ‖(1+pinnedTerm r a m)+∑ l, oddPhase m l (midPhases E i j h t)‖^2 := by
  intro h t
  let n := 2*m+1
  let ξ (l : I) : UnitAddCircle := ((t/2*E l/(2*Real.pi):ℝ):UnitAddCircle)
  let v (l : I) : UnitAddCircle := ((t/2*(E l-E i)/(2*Real.pi):ℝ):UnitAddCircle)
  have hv (l : I) : ξ l=ξ i+v l := by dsimp only [ξ,v]; rw [←AddCircle.coe_add]; congr 1; ring
  have hsum : (∑ l, ((ξ l).toCircle:ℂ)^n)=((ξ i).toCircle:ℂ)^n * (∑ l, ((v l).toCircle:ℂ)^n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by conv_lhs => rw [hv l,AddCircle.toCircle_add,Circle.coe_mul,mul_pow]
  let b : {l : I // l≠i} := ⟨j,h⟩
  have hj : v j=((((r-(a:ℕ)-1)/2:ℝ)):UnitAddCircle) := by
    have hreal : t/2*(E j-E i)/(2*Real.pi)=(r-(a:ℕ)-1)/2-(k:ℝ) := by
      dsimp only [t,pairDate]; push_cast; field_simp [(sub_pos.mpr he).ne']; ring
    simp only [v,hreal,AddCircle.coe_sub,nat_turn,sub_zero]
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun l : I => ((v l).toCircle:ℂ)^n) i
  rw [Fintype.sum_eq_add_sum_subtype_ne _ b] at hsplit
  have h₀ : v i=0 := by simp [v]
  change ‖∑ l, ((ξ l).toCircle:ℂ)^n‖^2=_
  rw [hsum,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul,hsplit,h₀]
  change ‖(((0:UnitAddCircle).toCircle:ℂ)^n)+(((v j).toCircle:ℂ)^n+_)‖^2=_
  rw [hj]
  simp only [AddCircle.toCircle_zero,Circle.coe_one,one_pow,←add_assoc]
  rfl

/-- Averaging the pinned pair over its two clock parities gives the
incoherent contribution of two unit phases. -/
theorem pinned_variance (r : ℝ) (m : ℕ) :
    (∑ a : Fin 2, ‖1+pinnedTerm r a m‖^2)=4 := by
  let u := pinnedTerm r 0 m
  have hu : ‖u‖=1 := by simp [u,pinnedTerm,norm_pow]
  have hh := coe_toCircle_half
  have he : pinnedTerm r 1 m= -u := by
    have h : ((((r-(1:Fin 2).val-1)/2:ℝ)):UnitAddCircle)=
        ((((r-(0:Fin 2).val-1)/2:ℝ)):UnitAddCircle)-((1/2:ℝ):UnitAddCircle) := by
      rw [←AddCircle.coe_sub]; congr 1; norm_num; ring
    have hn : Odd (2*m+1) := ⟨m,rfl⟩
    change (AddCircle.toCircle (((((r-(1:Fin 2).val-1)/2:ℝ)):UnitAddCircle)):ℂ)^(2*m+1)=_
    rw [h,sub_eq_add_neg,AddCircle.toCircle_add,AddCircle.toCircle_neg,Circle.coe_mul,
      Circle.coe_inv,hh,inv_neg,inv_one,mul_neg_one,hn.neg_pow]
    rfl
  have h := parallelogram_law_with_norm ℂ (1:ℂ) u
  rw [Fin.sum_univ_two,he,←sub_eq_add_neg]
  change ‖1+u‖^2+‖1-u‖^2=4
  norm_num [hu] at h ⊢
  linarith only [h]

#print axioms pair_intensity
#print axioms pinned_variance
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
