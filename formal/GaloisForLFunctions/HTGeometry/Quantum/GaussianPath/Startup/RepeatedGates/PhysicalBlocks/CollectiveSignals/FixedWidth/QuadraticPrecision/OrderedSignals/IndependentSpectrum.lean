import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.LocalSpectralWitness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.OrderedReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.QuarterPhases

/-! # Simultaneous readings on disjoint local spectral subspaces -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
open private ordered_product from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.OrderedReadings
noncomputable section
variable {N : ℕ}
private abbrev Mat (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- A local test together with a fourth root of a spectral value of its paired product. -/
structure LocalReading (N : ℕ) where
  sites : Finset (Fin N)
  outProbe : unitary (Mat N)
  inFlip : unitary (Mat N)
  out_supported : IsSiteSupported sites outProbe.val
  in_supported : IsSiteSupported sites inFlip.val
  root : ℂ
  spectral : root^4∈spectrum ℂ (outProbe.val*inFlip.val)

def LocalReading.pair (a : LocalReading N) := (a.outProbe,a.inFlip)

private theorem disjoint_sites (S : Finset (Fin N)) (L : List (LocalReading N))
    (h : ∀ a∈L, Disjoint S a.sites) : Disjoint S ((L.map LocalReading.sites).foldr (· ∪ ·) ∅) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    exact Finset.disjoint_union_right.mpr
      ⟨h a List.mem_cons_self,ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

private theorem joint_witness (L : List (LocalReading N)) (hd : L.Pairwise fun a b => Disjoint a.sites b.sites) :
    ∃ Y : Mat N, IsSiteSupported ((L.map LocalReading.sites).foldr (· ∪ ·) ∅) Y ∧
      Y.trace≠0 ∧ ∀ j∈L, (j.outProbe.val*j.inFlip.val)*Y=j.root^4 • Y := by
  induction L with
  | nil =>
    refine ⟨1,isSiteSupported_one,?_,by simp⟩
    simp
  | cons a L ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨Y,hY,htr,hy⟩ := ih ht
    obtain ⟨A,hA,ha,haw⟩ := local_spectral_witness (a.out_supported.matrix_mul a.in_supported) a.spectral
    let T := (L.map LocalReading.sites).foldr (· ∪ ·) ∅
    have hdis : Disjoint a.sites T := disjoint_sites _ L hh
    have hprod := SpanningDensity.FixedHorizon.disjoint_trace_product hdis hA hY
    refine ⟨A*Y,(hA.mono subset_union_left).matrix_mul (hY.mono subset_union_right),?_,?_⟩
    · intro hz
      rw [hz,mul_zero] at hprod
      exact (mul_ne_zero ha htr) hprod.symm
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [←mul_assoc,haw,Matrix.smul_mul]
      · have hc := commute_of_isSiteSupported_disjoint (hh j hj).symm
          (j.out_supported.matrix_mul j.in_supported) hA
        rw [←mul_assoc,hc.eq,mul_assoc,hy j hj,Matrix.mul_smul]

private theorem joint_product (p : ℝ) (L : List (LocalReading N)) (Y : Mat N)
    (hy : ∀ j∈L, (j.outProbe.val*j.inFlip.val)*Y=j.root^4 • Y) :
    ((L.map (fun a => singleReading p a.pair)).prod)*Y=
      ((L.map (fun a => phaseReading p a.root)).prod) • Y := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hs := ih (fun j hj => hy j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.prod_cons,mul_assoc,hs,Matrix.mul_smul]
    change _ • ((((1-p:ℝ):ℂ) • 1+(p:ℂ) • (a.outProbe.val*a.inFlip.val))*Y)=_
    rw [add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,hy a List.mem_cons_self,smul_smul,←add_smul,smul_smul]
    congr 1
    exact mul_comm ..

/-- Any choice of one spectral value per disjoint local test gives a
lower bound on the norm difference of the two physical readings. -/
theorem joint_phase_gap (L : List (LocalReading N)) (hd : L.Pairwise fun a b => Disjoint a.sites b.sites) :
    let T := L.map LocalReading.pair
    let Z := L.map LocalReading.root
    ‖(Z.map (phaseReading (1/2))).prod-(Z.map (phaseReading (1/4))).prod‖≤
      ‖sandwichMean (1/2) T 1-sandwichMean (1/4) T 1‖ := by
  intro T Z
  obtain ⟨Y,_,htr,hy⟩ := joint_witness L hd
  have hn : 0<‖Y‖ := norm_pos_iff.mpr (fun hz => htr (by rw [hz,Matrix.trace_zero]))
  have hpair : T.Pairwise fun a b => Commute a.2.val b.1.val ∧ Commute a.2.val b.2.val := by
    apply List.pairwise_map.mpr
    exact hd.imp (fun h => ⟨commute_of_isSiteSupported_disjoint h (LocalReading.in_supported _) (LocalReading.out_supported _),
      commute_of_isSiteSupported_disjoint h (LocalReading.in_supported _) (LocalReading.in_supported _)⟩)
  have eval (p : ℝ) : sandwichMean p T 1*Y=((Z.map (phaseReading p)).prod) • Y := by
    rw [ordered_product p T hpair]
    simpa only [T,Z,List.map_map,Function.comp_def] using joint_product p L Y hy
  have h := norm_mul_le (sandwichMean (1/2) T 1-sandwichMean (1/4) T 1) Y
  rw [sub_mul,eval,eval,←sub_smul,norm_smul] at h
  exact (mul_le_mul_iff_left₀ hn).mp h

#print axioms joint_phase_gap
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
