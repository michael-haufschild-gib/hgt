import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.EntryCount

/-! # Uniqueness of the colliding pair on a full-rank spectral clock -/
open Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A positive multiple of a nontrivial gap can equal a natural multiple
of another gap only when the two ordered pairs coincide. -/
theorem equal_pair_of_commensurate (E : I→ℝ) (hi : MaximallyProjectiveEnergy E)
    (i j k l : I) (hij : j≠i) (a b : ℕ) (ha : 0<a)
    (h : (a:ℝ)*(E i-E j)=(b:ℝ)*(E k-E l)) : (i,j)=(k,l) := by
  classical
  let C (u : I) : ℤ := ((if i=u then (a:ℤ) else 0)-(if j=u then (a:ℤ) else 0))-
    ((if k=u then (b:ℤ) else 0)-(if l=u then (b:ℤ) else 0))
  have hbal : SpectralCharacterBalanced C := by simp [SpectralCharacterBalanced,C,Finset.sum_sub_distrib]
  have hsum : (∑ u, (C u:ℝ)*E u)=0 := by
    simp only [C,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,sub_mul,ite_mul,zero_mul,
      Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    linarith only [h]
  have hz := hi C hbal hsum
  have hik : i=k := by
    by_contra hn
    have hh := congrFun hz i
    by_cases hli : l=i <;> simp [C,hij,Ne.symm hn,hli] at hh <;> omega
  subst k
  have hjl : j=l := by
    by_contra hn
    have hh := congrFun hz j
    simp [C,Ne.symm hij,Ne.symm hn] at hh
    omega
  rw [hjl]

/-- At most one descending ordered pair has coinciding phases at any
positive physical time on a maximally projective spectrum. -/
theorem unique_positive_collision (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) (t : ℝ) (ht : 0<t)
    (i j k l : I) (hij : E j<E i) (hkl : E l<E k)
    (hp : flow (fun u => E u/(2*Real.pi)) t i=flow (fun u => E u/(2*Real.pi)) t j)
    (hq : flow (fun u => E u/(2*Real.pi)) t k=flow (fun u => E u/(2*Real.pi)) t l) : (i,j)=(k,l) := by
  have haux (x y : I) (he : E y<E x)
      (hxy : flow (fun u => E u/(2*Real.pi)) t x=flow (fun u => E u/(2*Real.pi)) t y) :
      ∃ a : ℕ, 0<a ∧ t*(E x-E y)/(2*Real.pi)=(a:ℝ) := by
    have hz : ((t*(E x-E y)/(2*Real.pi):ℝ):UnitAddCircle)=0 := by
      have hr := sub_eq_zero.mpr hxy
      change (((t*(E x/(2*Real.pi)):ℝ):UnitAddCircle))-((t*(E y/(2*Real.pi)):ℝ):UnitAddCircle)=0 at hr
      rw [←AddCircle.coe_sub] at hr
      convert hr using 2
      ring
    obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
    rw [zsmul_eq_mul,mul_one] at ha
    have ha' : 0<(a:ℝ) := ha ▸ div_pos (mul_pos ht (sub_pos.mpr he)) (by positivity)
    have hpos : 0<a := by exact_mod_cast ha'
    lift a to ℕ using hpos.le
    exact ⟨a,by exact_mod_cast hpos,by exact_mod_cast ha.symm⟩
  obtain ⟨a,ha,h₁⟩ := haux i j hij hp
  obtain ⟨b,hb,h₂⟩ := haux k l hkl hq
  apply equal_pair_of_commensurate E hi i j k l (fun e => hij.ne (congrArg E e)) b a hb
  rw [←h₁,←h₂]
  ring

#print axioms unique_positive_collision
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Collisions
