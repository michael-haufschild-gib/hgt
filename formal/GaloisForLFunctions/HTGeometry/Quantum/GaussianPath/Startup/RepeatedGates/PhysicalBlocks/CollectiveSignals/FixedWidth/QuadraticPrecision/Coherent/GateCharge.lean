import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.MissingLink
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.Telescope
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.PhysicalReading
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.Packets.Unmarked

/-! # Linear error charge for the missing guarded triples -/

open Matrix Set Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open Temporal Feedback SpanningDensity
open private probe_supported from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.RequiredPairs
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- At errors below one hundredth of elapsed time, the number of
unpaid causal links multiplies squared time in operator error. -/
theorem coherent_error_charge {n : ℕ} {J : Type*} [Fintype J] (e f : J → Fin (n+1))
    (ha : ∀ i, (e i).succ=(f i).castSucc) (u : PathShell n) (t : ℝ) (ht : t∈Ioc (0:ℝ) 1)
    (C : TwoQubitCircuit (n+2)) (z : ℂ) (hz : ‖z‖=1) {ε : ℝ} (hε : ε≤t/100)
    (hf : ‖unitaryEvolution (pathHamiltonian u) t-z • C.eval.val‖≤ε) :
    let S i := tripleSites (e i) (f i)
    let N i := incidentSites (S i)
    (∀ i j, i≠j → Disjoint (N i) (N j)) →
    (∀ i, let d := ‖pathHamiltonian (packetPerturbation (e i) (f i) u)‖
          let E := ∑ l∈(N i).biUnion pathIncidentLabels, |u l|
          4*d*(2*E+d)≤1/256) →
      (Fintype.card J:ℝ)*t^2≤2*(redundant (circuitWord C):ℝ)*t^2+32*ε := by
  classical
  intro S N hd hcal
  let U : unitary (Reg (n+2)) := ⟨_,unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t⟩
  have hz₁ : z*star z=1 := by rw [Complex.star_def,Complex.mul_conj',hz]; norm_num
  have hz₂ : star z*z=1 := (mul_comm ..).trans hz₁
  let V : unitary (Reg (n+2)) := ⟨z • C.eval.val,by
    apply Unitary.mem_iff.mpr
    simp only [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hz₁,hz₂,one_smul]
    exact Unitary.mem_iff.mp C.eval.2⟩
  have hVU : ‖V.val-U.val‖≤t/100 := (norm_sub_rev ..).le.trans (hf.trans hε)
  have hnorm : ‖star U.val*V.val-1‖≤ε := by
    rw [←(Unitary.mem_iff.mp U.2).1,←mul_sub,CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem U.2),norm_sub_rev]
    exact hf
  have hs (i : J) : S i⊆N i := subset_union_left
  obtain ⟨T,_,x,y,hmiss,hnum⟩ := unmarked_missing_pairs (circuitWord C) univ S
    (fun i _ => by rw [show (S i).card=3 from tripleSites_card (ha i)]; decide)
    (fun i _ j _ hij => (hd i j hij).mono (hs i) (hs j))
  have hsum := sum_state_increments (star U.val*V.val-1) (fun i : T => N i)
    (fun i j hij => hd i j (fun h => hij (Subtype.ext h))) (t^2/16) (by
      intro i s hdis ρ hρS hρ htr
      let P := packetProbe (e i) (x i)
      let B := packetImage (e i) (f i) (x i)
      let Q := packetProbe (e i) (y i)
      have hx := (hmiss i i.2).1
      have hy := (hmiss i i.2).2.1
      have hxy := (hmiss i i.2).2.2
      have hne : x i≠y i := fun h => hxy (h ▸ knows_self _ _)
      obtain ⟨K,hK,hmean,hnear,hmotion⟩ := guarded_real_reading (ha i) hx hy hne u ht (hcal i)
      have hP₀ := probe_supported (x i) (tripleAxis (e i) (x i))
      have hQ₀ := probe_supported (y i) (tripleAxis (e i) (y i))
      have hphi : star V.val*P*V.val=star C.eval.val*P*C.eval.val := by
        simp only [V,star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hz₁,one_smul]
      have hca : Commute (star V.val*P*V.val) Q := by
        rw [hphi]
        exact commute_of_absent C _ _ hxy _ _ hP₀ hQ₀
      obtain ⟨R,hR,hr,hS,hinc⟩ := missing_link_density_step U V P B Q K (finitePauliMatrix_isHermitian _)
        (packetImage_hermitian ..) (finitePauliMatrix_mem_unitary _) (packetImage_unitary (ha i) _)
        (hP₀.mono ((Finset.singleton_subset_iff.mpr hx).trans (hs i))) ((packetImage_supported (ha i) hx).mono (hs i))
        (hQ₀.mono ((Finset.singleton_subset_iff.mpr hy).trans (hs i))) hK (finitePauliMatrix_mul_self _)
        (packetImage_flip (ha i) hx hy hne) hca ρ hdis hρS hρ htr
      refine ⟨R,hR,hr,hS,?_⟩
      have hsin := pow_le_pow_left₀ (half_pos ht.1).le (short_sine ht) 2
      have hprod := mul_le_mul hmotion hVU (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤3) ht.1.le)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hVU 2
      change ‖star U.val*P*U.val*B-K‖≤_ at hnear
      change ‖star U.val*P*U.val-P‖*‖V.val-U.val‖≤_ at hprod
      rw [hmean] at hinc
      linarith only [hinc,hsin,hprod,hsq,hnear,sq_nonneg t])
  have hh := hsum.trans (mul_le_mul_of_nonneg_left hnorm zero_le_two)
  rw [Fintype.card_coe] at hh
  have hn := (Nat.cast_le (α:=ℝ)).mpr hnum
  rw [Finset.card_univ] at hn
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hn
  linarith only [hh,mul_le_mul_of_nonneg_right hn (sq_nonneg t)]

#print axioms coherent_error_charge
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
