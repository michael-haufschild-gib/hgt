import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc

/-! # Sharp third-turn threshold for the pair-clock test -/
open Set
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
open private lifts_at_visit from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.FaceGeometry
noncomputable section

/-- At a third turn all pair tests can pass although the true enclosing
width is two thirds. The three phases are exactly equally spaced. -/
theorem third_turn_boundary :
    ∃ p : Fin 3→UnitAddCircle,
      (∀ i j, ∃ d∈Icc (-(1/3):ℝ) (1/3), (d:UnitAddCircle)=p i-p j) ∧
      ∀ r≥(0:ℝ), p∈enclosingUnitArc r ↔ 2/3≤r := by
  let p (i : Fin 3) : UnitAddCircle := (((i.val:ℝ)/3:ℝ):UnitAddCircle)
  have phaseEq (i j : Fin 3) (d n : ℤ) (h : (i.val:ℤ)-j.val=d+3*n) :
      (((d:ℝ)/3:ℝ):UnitAddCircle)=p i-p j := by
    have he : (i.val:ℝ)-(j.val:ℝ)=(d:ℝ)+3*(n:ℝ) := by exact_mod_cast h
    have hd : (i.val:ℝ)/3-(j.val:ℝ)/3=(d:ℝ)/3+(n:ℝ) := by linarith only [he]
    have hn : ((n:ℝ):UnitAddCircle)=0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by simp [zsmul_eq_mul]⟩
    dsimp only [p]
    rw [←AddCircle.coe_sub,hd,AddCircle.coe_add,hn,add_zero]
  refine ⟨p,?_,?_⟩
  · intro i j
    let s := (i.val:ℤ)-j.val
    let d := (s+1)%3-1
    let n := (s+1)/3
    have hrem : s=d+3*n := by dsimp only [d,n]; omega
    have hlo : -1≤d := by dsimp only [d]; omega
    have hhi : d≤1 := by dsimp only [d]; omega
    have hl : (-1:ℝ)≤d := by exact_mod_cast hlo
    have hu : (d:ℝ)≤1 := by exact_mod_cast hhi
    exact ⟨(d:ℝ)/3,⟨by linarith only [hl],by linarith only [hu]⟩,phaseEq i j d n hrem⟩
  · intro r hr
    constructor
    · intro hfit
      by_contra! hs
      obtain ⟨j,hj⟩ := lifts_at_visit hr hfit
      let i : Fin 3 := ⟨(j.val+2)%3,Nat.mod_lt _ (by norm_num)⟩
      let n : ℤ := -(((j.val+2)/3:ℕ):ℤ)
      have hturn : (i.val:ℤ)-j.val=2+3*n := by dsimp only [i,n]; omega
      obtain ⟨x,hx,hp⟩ := hj i
      have hc : (x:UnitAddCircle)=((2/3:ℝ):UnitAddCircle) := hp.trans (phaseEq i j 2 n hturn).symm
      have hx' : x∈Ico (0:ℝ) (0+1) := ⟨hx.1,by linarith only [hx.2,hs]⟩
      have htwo : (2/3:ℝ)∈Ico 0 (0+1) := by constructor <;> norm_num
      have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' htwo).mp hc
      linarith only [he,hx.2,hs]
    · intro h
      refine mem_iUnion.mpr ⟨0,fun i _ => ⟨(i.val:ℝ)/3,⟨by positivity,?_⟩,?_⟩⟩
      · have hi : (i.val:ℝ)≤2 := by exact_mod_cast (show i.val≤2 by omega)
        linarith only [hi,h]
      · simp [p]

#print axioms third_turn_boundary
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
