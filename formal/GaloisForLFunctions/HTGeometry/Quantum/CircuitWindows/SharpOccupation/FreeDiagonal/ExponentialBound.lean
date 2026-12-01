import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.PhysicalCover
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.Scales
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.EntropyScale

/-! # Exponential spectral-volume bound with freely programmable diagonal phases -/

open Matrix Set Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- A delocalized output frame and subcritical physical nets suffice
for any strictly enlarged scalar base. All constants precede the
qubit count and the choice of energy frame. -/
theorem spectral_exponential {ε b : ℝ} (hε : ε∈Ioo (0:ℝ) (Real.sqrt 2)) (hb : physicalArc ε<b)
    (s : ℕ → ℕ) (hs : subcriticalBudget s) :
    ∃ a > (0:ℝ), ∀ᶠ K : ℕ in atTop, ∀ (d) (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
      (r : ℕ), r≤K → (∀ C : TwoQubitCircuit K, C.gateCount≤r → ∀ B i k,
        ‖((V⁻¹*(C.eval*basisUnitary B)).val) i k‖≤a) →
        volume.real (phaseTube e V r (s K) ε)<b^(2^K:ℕ) := by
  let j (K : ℕ) := s K+K^4
  have hj : subcriticalBudget j := subcritical_add_pow_four hs
  obtain ⟨hx,_⟩ := physicalArc_spec hε.1 hε.2
  obtain ⟨y,hy,x,hx',τ,hτ,m,hm,l,δ,hδ,a,ha,η,hη,E,hE,htol,hr,harc,hκ,hentropy⟩ :=
    compression_scales hε (b:=min b 1) (lt_min hb (by linarith only [hx.2]))
  let q : ℕ := 2^l
  let C₀ := 36+128/η
  have hyb := hy.2.trans_le (min_le_left ..)
  have hy₁ := hy.2.le.trans (min_le_right ..)
  refine ⟨a,ha,?_⟩
  filter_upwards [budget_le_dimension_eventually hj,enlarged_arc_eventually_lt hj (2*C₀) y b hy.1 hyb,
    eventually_ge_atTop l,eventually_ge_atTop 2] with K hjD hlimit hKl hK d e V r hrK hleft
  have hpow : K+K≤K^4 := by
    have hh := Nat.pow_le_pow_right (by omega : 0<K) (by decide : 2≤4)
    calc
      K+K = 2*K := (two_mul K).symm
      _ ≤ K*K := Nat.mul_le_mul_right K hK
      _ = K^2 := (sq K).symm
      _ ≤ K^4 := hh
  have hrj : r+K≤j K := (Nat.add_le_add_right hrK _).trans (hpow.trans (Nat.le_add_left _ _))
  have hsj : s K+K≤j K := Nat.add_le_add_left ((Nat.le_add_left _ _).trans hpow) _
  obtain ⟨F,hF,hvol⟩ := physical_cover hK e V hrj hsj (ε:=E) hη hleft
  let J := 2^(K-l)
  let D : ℕ := 2^K
  have heq : J*q=D := by dsimp only [J,q,D]; rw [←pow_add,Nat.sub_add_cancel hKl]
  have hdim : Fintype.card (Bits K)=D := by simp [D,Bits]
  let f : Fin J × Fin q ≃ Bits K := Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin,hdim,heq])
  haveI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (pow_pos (by decide : 0<(2:ℕ)) _)
  have hqpos : 0<(q:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : 0<(2:ℕ)) _)
  have hJ : 0≤(J:ℝ) := Nat.cast_nonneg _
  have hk : (q:ℝ)*((a+η)^2*(D:ℝ))≤(J:ℝ)*δ^2 := by
    change ((q:ℝ)*(a+η))^2≤δ^2 at hκ
    rw [mul_pow] at hκ
    rw [←heq,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hκ hJ]
  have h := mesh_mass f F F m hm hδ hx' htol hτ.1 hτ.2 (ε:=E) (η:=η) (a:=a) hr harc
  simp only [Fintype.card_fin,hdim] at h
  have hmF := hvol.trans (h hk)
  have hsub : phaseTube e V r (s K) ε ⊆ phaseTube e V r (s K) E := fun _ hz => le_trans hz hE.le
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
  apply lt_of_le_of_lt hmF
  have hxτ : 0≤x+τ := add_nonneg hx'.1 hτ.1.le
  have hτpos := hτ.1
  have heprice : ((((q:ℝ)*m)/τ)^J*(x+τ)^D)≤y^D := by
    rw [←heq,mul_comm J q,pow_mul,pow_mul]
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hentropy J
  have hn := hF.trans (net_envelope_le_exp K (j K) η hη hjD)
  let z := C₀*((K:ℝ)+1)*((j K:ℝ)+1)
  change (F.card:ℝ)≤Real.exp z at hn
  have hFF : (F.card:ℝ)*F.card≤Real.exp (2*C₀*((K:ℝ)+1)*((j K:ℝ)+1)) := by
    rw [show 2*C₀*((K:ℝ)+1)*((j K:ℝ)+1)=z+z by dsimp only [z]; ring,Real.exp_add]
    exact mul_le_mul hn hn (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hD : 1≤D := one_le_pow₀ (by decide)
  have hpad : y^D≤(2:ℝ)^K*y^(D-1) := by
    rw [show D=D-1+1 by omega,pow_succ,Nat.add_sub_cancel]
    rw [mul_comm (y^(D-1))]
    exact mul_le_mul_of_nonneg_right (hy₁.trans (one_le_pow₀ (by norm_num))) (pow_nonneg hy.1.le _)
  rw [mul_assoc ((F.card:ℝ)*F.card)]
  exact (mul_le_mul hFF (heprice.trans hpad) (by positivity) (Real.exp_pos _).le).trans_lt hlimit

#print axioms spectral_exponential
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal
