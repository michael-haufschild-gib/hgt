import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.PhysicalMesh
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.FreeDiagonal.RankCorrections.GateEntropy

/-! # Sharp spectral volume with a positive fraction of arbitrary rank corrections -/

open Matrix Set Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
open SpanningDensity.ProductInputs (basisUnitary)
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Every strictly enlarged exponential base allows a fixed positive
fraction of singular directions to be replaced at no circuit cost. -/
theorem spectral_rank_bound {ε b : ℝ} (hε : ε∈Ioo (0:ℝ) (Real.sqrt 2)) (hb : physicalArc ε<b) :
    ∃ a > (0:ℝ), ∃ c > (0:ℝ), ∃ g > (0:ℝ), ∀ᶠ K : ℕ in atTop,
      ∀ d (e : Bits K≃Fin (d+1)) (V : unitary (Reg K)) (r s l : ℕ),
      r≤K → ((K:ℝ)+1)*s ≤ g*(2:ℝ)^K → (l:ℝ)≤c*(2:ℝ)^K →
      (∀ C : TwoQubitCircuit K, C.gateCount≤r → ∀ B i j,
        ‖((V⁻¹*(C.eval*basisUnitary B)).val) i j‖≤a) → volume.real (tube e V r s l ε)<b^(2^K:ℕ) := by
  obtain ⟨hx,_⟩ := physicalArc_spec hε.1 hε.2
  obtain ⟨y,hy,x,hx',τ,hτ,m,hm,n,δ,hδ,a,ha,η,hη,E,hE,htol,hr,harc,hκ,hentropy⟩ :=
    compression_scales hε (b:=min b 1) (lt_min hb (by linarith only [hx.2]))
  let q : ℕ := 2^n
  let γ := (E-ε)/3
  let η' := η/2
  let c := γ^2/(32*(q:ℝ))
  have hγ : 0<γ := div_pos (sub_pos.mpr hE) (by norm_num)
  have hq₀ : 0<(q:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
  have hη' : 0<η' := half_pos hη
  let C₀ := 36+128/η'
  have hyb := hy.2.trans_le (min_le_left ..)
  have hy₁ := hy.2.le.trans (min_le_right ..)
  have hC : 0 < 2*C₀ := by dsimp only [C₀]; positivity
  obtain ⟨g,hg,hgate⟩ := gate_entropy hC hy.1 hyb
  refine ⟨a/2,half_pos ha,c,div_pos (sq_pos_of_pos hγ) (mul_pos (by norm_num) hq₀),g,hg,?_⟩
  filter_upwards [hgate,eventually_ge_atTop n,eventually_ge_atTop 2] with K hnet hKn hK d e V r s l hrK hs hl hleft
  let j := s+K^4
  obtain ⟨hjD,hlimit⟩ := hnet s hs
  have hpow : K+K≤K^4 := by
    have hh := Nat.pow_le_pow_right (by omega : 0<K) (by decide : 2≤4)
    calc K+K = 2*K := (two_mul K).symm
         _ ≤ K*K := Nat.mul_le_mul_right K hK
         _ = K^2 := (sq K).symm
         _ ≤ _ := hh
  have hrj : r+K≤j := (Nat.add_le_add_right hrK _).trans (hpow.trans (Nat.le_add_left _ _))
  have hsj : s+K≤j := Nat.add_le_add_left ((Nat.le_add_left _ _).trans hpow) _
  obtain ⟨F,hF,hvol⟩ := circuit_mesh hK e V hrj hsj (l:=l) hη' (lt_add_of_pos_right ε hγ) hleft
  let J := 2^(K-n)
  let D : ℕ := 2^K
  have heq : J*q=D := by dsimp only [J,q,D]; rw [←pow_add,Nat.sub_add_cancel hKn]
  have hdim : Fintype.card (Bits K)=D := by simp [D,Bits]
  let f : Fin J×Fin q≃Bits K := Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin,hdim,heq])
  haveI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (pow_pos (by decide : 0<(2:ℕ)) _)
  have hJ : 0≤(J:ℝ) := Nat.cast_nonneg _
  have hsize : (D:ℝ)=(J:ℝ)*q := by exact_mod_cast heq.symm
  have hk : 2*((q:ℝ)*((a/2+η')^2*(D:ℝ)))≤(J:ℝ)*δ^2 := by
    change ((q:ℝ)*(a+η))^2≤δ^2 at hκ
    rw [hsize]
    dsimp only [η']
    calc 2*((q:ℝ)*((a/2+η/2)^2*((J:ℝ)*q))) = (J:ℝ)*(((q:ℝ)*(a+η))^2/2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hκ,sq_nonneg δ]) hJ
  have hprice : 32*(l:ℝ)≤(J:ℝ)*γ^2 := by
    have h := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤32)
    have hD : (2:ℝ)^K=(D:ℝ) := by dsimp only [D]; norm_cast
    rw [hD,hsize] at h
    calc 32*(l:ℝ) ≤ _ := h
         _ = _ := by dsimp only [c]; field_simp [hq₀.ne']
  have hmesh : (ε+γ+η'+2*Real.pi/m+η'+γ)^2≤(E+η+2*Real.pi/m+η)^2 := by
    have hε₀ := hε.1
    have hn : 0≤ε+γ+η'+2*Real.pi/m+η'+γ := by positivity
    apply pow_le_pow_left₀ hn
    dsimp only [γ,η']
    linarith only [hη,hE]
  have hpay := add_le_add hmesh (le_refl (4*δ))
  have h := mesh_bound f F F l m hm (ε:=ε+γ) (η:=η') (a:=a/2) hγ hδ hx' htol hτ.1 hτ.2
    (hpay.trans_lt hr) (hpay.trans harc)
    (by simpa only [Fintype.card_fin,hdim] using hk) (by simpa only [Fintype.card_fin] using hprice)
  simp only [Fintype.card_fin,hdim] at h
  have hmF := hvol.trans h
  have hxτ : 0≤x+τ := add_nonneg hx'.1 hτ.1.le
  have hτpos := hτ.1
  have heprice : ((((q:ℝ)*m)/τ)^J*(x+τ)^D)≤y^D := by
    rw [←heq,mul_comm J q,pow_mul,pow_mul,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hentropy J
  have hF' := hF.trans (net_envelope_le_exp K j η' hη' hjD)
  let z := C₀*((K:ℝ)+1)*((j:ℝ)+1)
  change (F.card:ℝ)≤Real.exp z at hF'
  have hFF : (F.card:ℝ)*F.card≤Real.exp (2*C₀*((K:ℝ)+1)*((j:ℝ)+1)) := by
    rw [show 2*C₀*((K:ℝ)+1)*((j:ℝ)+1)=z+z by dsimp only [z]; ring,Real.exp_add]
    exact mul_le_mul hF' hF' (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hpad : y^D≤(2:ℝ)^K*y^(D-1) := by
    have hD : 1≤D := one_le_pow₀ (by decide)
    rw [show D=D-1+1 by omega,pow_succ,Nat.add_sub_cancel,mul_comm (y^(D-1))]
    exact mul_le_mul_of_nonneg_right (hy₁.trans (one_le_pow₀ (by norm_num))) (pow_nonneg hy.1.le _)
  rw [mul_assoc ((F.card:ℝ)*F.card)] at hmF
  exact (hmF.trans (mul_le_mul hFF (heprice.trans hpad) (by positivity) (Real.exp_pos _).le)).trans_lt hlimit

#print axioms spectral_rank_bound
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.FreeDiagonal.RankCorrections
