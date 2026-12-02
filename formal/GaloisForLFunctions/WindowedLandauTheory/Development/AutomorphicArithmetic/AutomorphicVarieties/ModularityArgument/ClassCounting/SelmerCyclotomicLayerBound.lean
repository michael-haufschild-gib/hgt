import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicPrimeDegree
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicRelativeDiscriminant
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicSelmerLayerMonotonicity
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.SelmerLengthBoundStatements
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.LayeredIsomorphisms.CyclotomicWindowDiscriminants

/-! A layer of degree at least four times the weight parameter gives the required number of complex places while controlling the discriminant and Selmer length. -/

noncomputable section

open NumberField NumberField.InfinitePlace UpperTheory.V UpperTheory.V.Kum
open UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Tower

namespace UpperTheory.V.ZK

theorem sLayer : SLayer := by
  intro L _ _ l E _ hμ hE
  have hl : l.Prime := Fact.out
  let Ω := AlgebraicClosure L
  let c := cZero l L
  let m := Nat.clog l (4 * E + 4)
  have hm : 0 < m := Nat.clog_pos hl.one_lt (by omega)
  have hx : 4 * E + 4 ≤ l ^ m := Nat.le_pow_clog hl.one_lt _
  have hxd : l ^ m ≤ l * (4 * E + 4) := by
    have h := Nat.pow_pred_clog_lt_self hl.one_lt (x := 4 * E + 4) (by omega)
    rw [show m = (m - 1) + 1 by omega, pow_succ']
    exact Nat.mul_le_mul_left l h.le
  obtain ⟨g, -, hg, hroot⟩ := exists_cycZ_generator L Ω l hμ
  let L' := Fn L Ω l (c + m)
  let c' := cZero l L'
  have hcyc : IsCyclotomicExtension {l ^ (c + m)} L L' := (fnCyc L Ω l (c + m)).1
  have htotal : IsTotallyComplex L' := (fnCyc L Ω l (c + m)).2.2 (by
    have hc : 1 ≤ c := hg.2.1
    omega)
  have hrel : Module.finrank L L' = l ^ m := (cyclotomicLayer_isLayer_at_depth hroot hg m).2
  have hn : Module.finrank ℚ L' = l ^ m * Module.finrank ℚ L := by
    rw [← Module.finrank_mul_finrank ℚ L L', hrel, mul_comm]
  have hprime := cyclotomicPrime_le_degree l L hμ
  have hroot' : ∃ ζ : L', IsPrimitiveRoot ζ (l ^ c') :=
    (exists_primitiveRoot_iff_le_cZero l L' c').mpr le_rfl
  have hcc : c + m ≤ c' := (exists_primitiveRoot_iff_le_cZero l L' (c + m)).mp
    (hcyc.exists_isPrimitiveRoot (Set.mem_singleton _) (pow_ne_zero _ hl.ne_zero))
  have hpc : l ^ (c + m) ≤ l ^ c' := Nat.pow_le_pow_right hl.pos hcc
  have hpm : l ^ m ≤ l ^ (c + m) := Nat.pow_le_pow_right hl.pos (Nat.le_add_left _ _)
  have hTop : TopRoot l c' L' := by
    refine ⟨?_, ?_, hroot', ?_⟩
    · have hc : 1 ≤ c := hg.2.1
      omega
    · intro h
      have hc : 2 ≤ c := hg.2.2 h
      omega
    · intro h
      have := (exists_primitiveRoot_iff_le_cZero l L' (c' + 1)).mp h
      omega
  have hcomplex : 2 * E + 1 < nrComplexPlaces L' := by
    letI := htotal
    have hdeg := IsTotallyComplex.finrank L'
    have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
    have hle : l ^ m ≤ Module.finrank ℚ L' := by
      rw [hn]
      exact Nat.le_mul_of_pos_right _ hpos
    omega
  refine ⟨L', inferInstance, inferInstance, c', l ^ m, htotal, hTop,
    (by omega), hcomplex, hn, hxd.trans (Nat.mul_le_mul_right _ hprime),
    Win.rootdeg L' l c' hl hroot', ?_, shaInv_le_cyclotomicLayer L l hμ (by exact_mod_cast (show E ≠ 0 by omega)) m⟩
  have hdisc := LateralTheory.Q.SLayerCut.disc_cyc L L' (l ^ (c + m))
    (pow_ne_zero _ hl.ne_zero) (hc := hcyc)
  rw [hrel] at hdisc
  exact hdisc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpc _))

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.sLayer
