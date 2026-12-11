import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.ElapsedSpacings.FirstVisits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.ElapsedSpacings.AffineCapacity

/-! # Every early first visit supplies a short vector in the elapsed affine slice -/

open Set Filter MeasureTheory Real Matrix
open GaloisForLFunctions.HTGeometry.KleinbockMargulis
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
open SharpOccupation IncrementClocks CollisionSpacings ReturnExcursions.AngularWindings.PhysicalTubes
noncomputable section

/-- The shift is chosen from the circuit-net representative at the original
crossing, the order of phase residuals and the finite pivot grid. -/
def elapsedMatrix {I : Type*} {m : ℕ} (w c : I→ℝ) (a b : I) (r : ℝ)
    (e : Fin (m+1) ≃ {i : I // i≠a}) (l : ℤ) (h : Fin m→ℝ) :=
  let R := 1/((m:ℝ)+2)
  let y := direction w b e
  let γ i := ((c a-c b)+(l:ℝ)*(r/(2*m)))*y i-edgeGap c e i
  affineLattice (R/2) (R/(2*2^m)) (fun i => R/h i) γ y

private theorem chart_short {I : Type*} {m : ℕ} {w c : I→ℝ} {a b : I} {t r : ℝ}
    {e : Fin (m+1) ≃ {i : I // i≠a}} {l n : ℤ} {h : Fin m→ℝ}
    (hm : 5 ≤ m) (hr : 12*r ≤ 1) (hc : WindingChart w c a b t r e n l h) :
    let A := elapsedMatrix w c a b r e l h
    let R := 1/((m:ℝ)+2)
    R ≤ latticeWedgeNorm A ⊤ ∧ (|t*(w a-w b)|+2 ≤ 2^m →
      ∃ z : Fin (m+2)→ℤ, z 0=1 ∧ z (Fin.succ 0)=n ∧ ‖A.mulVec (intToReal z)‖<R ∧ latticeDelta A<R) := by
  intro A R
  obtain ⟨hwin,_,_,hs,_,q,hq⟩ := hc
  let y := direction w b e
  let γ i := ((c a-c b)+(l:ℝ)*(r/(2*m)))*y i-edgeGap c e i
  have hp (i) := (abs_nonneg _).trans_lt (hq i)
  obtain ⟨hd,hshort⟩ := affine_capacity hm h hp (by linarith only [hs,hr]) γ y
  refine ⟨hd,fun ht => hshort n ?_ q (fun i => ?_)⟩
  · have hh := abs_add_le (t*(w a-w b)) (-(t*(w a-w b)-n))
    rw [abs_neg,show t*(w a-w b)+ -(t*(w a-w b)-n)=(n:ℝ) by ring] at hh
    linarith only [hh,hwin,ht,hr]
  · change |(n:ℝ)*y i+(((c a-c b)+(l:ℝ)*(r/(2*m)))*y i-edgeGap c e i)-q i|<h i
    convert hq i using 2 <;> dsimp only [y] <;> ring

/-- At each actual gate budget, an elapsed return within 2^(D−2)−2
bandwidth turns forces an integer short vector with homogeneous coordinate
one. The full-rank lattice wedge is simultaneously at least the marking radius. -/
theorem gaussian_short_elapsed_visits :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      let V := H.2.isHermitian.eigenvectorUnitary
      let P := nearHilbertContinuousCircuitBudget K
      let m := 2^K-2
      let r := physicalArc (3/20)
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∃ a b, w b<w a ∧ w a-w b=circuitHamiltonianSpectralWidth H/(2*π) ∧ ∀ s : ℕ,
          let Δ := firstVisit H σ s (1/10)-σ
          ∃ W∈atMostTwentiethCircuitNet K s, let c := originTurns w (circuitTurns (V⁻¹*W*V)) σ
            ∃ e : Fin (m+1) ≃ {i : Fin K→Bool // i≠a}, LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b e)) ∧
              ∃ n l h, WindingChart w c a b Δ r e n l h ∧
                let A := elapsedMatrix w c a b r e l h
                let R := 1/((m:ℝ)+2)
                R ≤ latticeWedgeNorm A ⊤ ∧ (|Δ*(circuitHamiltonianSpectralWidth H/(2*π))|+2 ≤ 2^m →
                  ∃ z : Fin (m+2)→ℤ, z 0=1 ∧ z (Fin.succ 0)=n ∧ ‖A.mulVec (intToReal z)‖<R ∧ latticeDelta A<R) := by
  filter_upwards [gaussian_elapsed_winding_charts] with ω ho
  filter_upwards [ho] with k hk
  intro K H w V P m r
  obtain ⟨σ,hpos,hlevel,hpre,a,b,hg,hband,hvis⟩ := hk
  refine ⟨σ,hpos,hlevel,hpre,a,b,hg,hband,fun s => ?_⟩
  obtain ⟨W,hW,e,he,n,l,h,hc⟩ := hvis s
  have hm : 5 ≤ m := by dsimp only [m,K]; rw [pow_add]; have := Nat.two_pow_pos k; omega
  have heps : (3/20:ℝ)<sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr := (ShortTimeProducts.physical_arc_bounds (by norm_num : (0:ℝ)<3/20) heps).2
  obtain ⟨hd,hz⟩ := chart_short hm (by linarith only [hr]) hc
  exact ⟨W,hW,e,he,n,l,h,hc,hd,fun ht => hz (hband ▸ ht)⟩

#print axioms gaussian_short_elapsed_visits
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.ElapsedSpacings
