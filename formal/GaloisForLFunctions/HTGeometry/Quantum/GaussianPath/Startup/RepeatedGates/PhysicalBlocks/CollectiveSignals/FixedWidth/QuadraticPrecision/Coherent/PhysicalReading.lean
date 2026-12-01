import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.LocalContraction

/-! # Real quadratic signal and bounded local probe speed on a guarded triple -/

open Matrix Finset Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
open LocalPatches
open private probe_supported from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.RequiredPairs
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ
local instance probeMotionAlgebra (N : ℕ) : CStarAlgebra (Reg N) where
variable {n : ℕ}

/-- Excision down to the spectator Hamiltonian costs only the norm of
the two calibrated bonds and their local perturbation. -/
private theorem packet_motion {e f : Fin (n+1)} (hm : e.succ=f.castSucc) {i : Fin (n+2)}
    (hi : i∈tripleSites e f) (u : PathShell n) (t : ℝ) (ht : 0≤t) :
    let U := unitaryEvolution (pathHamiltonian u) t
    let P := packetProbe e i
    ‖star U*P*U-P‖≤2*(‖pathHamiltonian (packetPerturbation e f u)‖+1)*t := by
  intro U P
  let H₀ := pathHamiltonianOnSites (tripleSites e f)ᶜ u
  let Z := unitaryEvolution H₀ t
  let G := tripleGenerator e f
  have hG : G∈unitary _ := Unitary.mem_iff.mpr (by
    rw [(tripleGenerator_selfAdjoint e f).star_eq]
    exact ⟨generator_square hm,generator_square hm⟩)
  have hU := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  have hZ : Z∈unitary (Reg (n+2)) :=
    unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonianOnSites (tripleSites e f)ᶜ u) t
  have hdiff : pathHamiltonian u-H₀=pathHamiltonian (packetPerturbation e f u)+G := by
    rw [packetPerturbation_eq]
    dsimp only [H₀,G]
    abel
  have he := norm_unitaryEvolution_sub_le (pathHamiltonian u) H₀ (isSelfAdjoint_pathHamiltonian u)
    (isSelfAdjoint_pathHamiltonianOnSites _ u) t
  rw [abs_of_nonneg ht,hdiff] at he
  have hb := norm_add_le (pathHamiltonian (packetPerturbation e f u)) G
  rw [CStarRing.norm_of_mem_unitary hG] at hb
  have hc := unitary_conjugation_norm_sub_le (star U) (star Z) P (Unitary.star_mem hU) (Unitary.star_mem hZ)
  rw [star_star,star_star,←star_sub,norm_star,show ‖P‖=1 from norm_finitePauliMatrix _,mul_one] at hc
  have hcomm : Commute Z P := commute_of_isSiteSupported_disjoint
    (disjoint_singleton_right.mpr (fun h => mem_compl.mp h hi))
    (isSiteSupported_unitaryEvolution (pathHamiltonianOnSites_isSiteSupported (tripleSites e f)ᶜ u) t)
    (probe_supported i (tripleAxis e i))
  have hfix : star Z*P*Z=P := by rw [mul_assoc,←hcomm.eq,←mul_assoc,(Unitary.mem_iff.mp hZ).1,one_mul]
  rw [hfix] at hc
  change ‖U-Z‖≤_ at he
  exact (hc.trans (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hb ht)) zero_le_two)).trans_eq (by ring)

/-- The unscaled local reporter has exactly positive real normalized
trace. Its error is quadratic, and the underlying probe moves at
bounded speed independently of the other sites. -/
theorem guarded_real_reading {e f : Fin (n+1)} (hm : e.succ=f.castSucc) {i y : Fin (n+2)}
    (hi : i∈tripleSites e f) (hy : y∈tripleSites e f) (hiy : i≠y) (u : PathShell n)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) :
    let S := incidentSites (tripleSites e f)
    let d := ‖pathHamiltonian (packetPerturbation e f u)‖
    let E := ∑ l∈S.biUnion pathIncidentLabels, |u l|
    let U := unitaryEvolution (pathHamiltonian u) t
    let P := packetProbe e i
    let B := packetImage e f i
    4*d*(2*E+d)≤1/256 →
      ∃ K : Reg (n+2), IsSiteSupported S K ∧
        (K.trace/(Fintype.card (Fin (n+2)→Bool):ℂ)).re=(sin t)^2 ∧
        ‖star U*P*U*B-K‖≤t^2/256 ∧ ‖star U*P*U-P‖≤3*t := by
  intro S d E U P B hcal
  let K := correctedReporter e f i u t
  refine ⟨K,correctedReporter_supported hm hi u t,?_,?_,?_⟩
  · rw [show K.trace=(packetTest e f i t).trace from correctedReporter_trace hm hi u t]
    have htrace := packet_transfer hm hi hy hiy t
    change (packetTest e f i t).trace/_=_ at htrace
    rw [htrace,←Complex.ofReal_pow,Complex.ofReal_re]
  · have h := correctedReporter_error hm hi u t ht.1.le
    simp only [norm_smul,norm_neg,Complex.norm_I,one_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hcal (sq_nonneg t)).trans_eq (by ring))
  · have hd : 0≤d := norm_nonneg _
    have hE : 0≤E := sum_nonneg fun _ _ => abs_nonneg _
    have hhalf : d≤1/2 := by
      by_contra! hh
      have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hh.le 2
      nlinarith only [hcal,hq,mul_nonneg hd hE]
    have h := packet_motion hm hi u t ht.1.le
    change ‖star U*P*U-P‖≤2*(d+1)*t at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hhalf]) ht.1.le)

#print axioms guarded_real_reading
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.PhysicalBlocks.CollectiveSignals
