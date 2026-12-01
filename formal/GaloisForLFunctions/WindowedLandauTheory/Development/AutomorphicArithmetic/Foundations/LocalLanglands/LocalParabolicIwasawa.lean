import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCoordinates
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalBorelIwasawa
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.OrderedBlockCoordinates

/-! Iwasawa decomposition for all block parabolics over a valued field. -/

noncomputable section

open Matrix ValuativeRel
open scoped Classical

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K]
  {n m : ℕ} {d : Fin m → ℕ}

private theorem finSigmaFinEquiv_lt_of_block_lt_local
    {a b : Σ j : Fin m, Fin (d j)} (h : a.1 < b.1) :
    finSigmaFinEquiv a < finSigmaFinEquiv b := by
  let D (i : ℕ) : ℕ := if hi : i < m then d ⟨i, hi⟩ else 0
  have hval (x : Σ j : Fin m, Fin (d j)) :
      (finSigmaFinEquiv x).val = (∑ j ∈ Finset.range x.1.val, D j) + x.2.val := by
    rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.val < m := j.isLt.trans x.1.isLt
    simp only [D, dif_pos hj]
    rfl
  have ha : D a.1.val = d a.1 := dif_pos a.1.isLt
  have hₐ : a.2.val < D a.1.val := ha.symm ▸ a.2.isLt
  rw [Fin.lt_def, hval a, hval b]
  calc
    _ < (∑ j ∈ Finset.range a.1.val, D j) + D a.1.val := Nat.add_lt_add_left hₐ _
    _ = ∑ j ∈ Finset.range (a.1.val + 1), D j := (Finset.sum_range_succ D a.1.val).symm
    _ ≤ ∑ j ∈ Finset.range b.1.val, D j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt h))
    _ ≤ _ := Nat.le_add_right _ _

theorem exists_localBlockParabolic_mul_integral
    (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n) (g : GL (Fin n) (K)) :
    ∃ b : blockParabolic (K) (parabolicLabel d e),
      ∃ k : localIntegralGL (n := Fin n) K, g = b.val * k.val := by
  have hn : (∑ j, d j) = n := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e
  let e₀ : (Σ j : Fin m, Fin (d j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hn)
  let q : Equiv.Perm (Fin n) := e₀.symm.trans e
  let r := Units.map (Matrix.reindexRingEquiv K q).toMonoidHom
  let r' := Units.map (Matrix.reindexRingEquiv K q.symm).toMonoidHom
  have hr : r (r' g) = g := Units.ext (Matrix.ext fun i j => by
    change g.val (q (q.symm i)) (q (q.symm j)) = g.val i j
    rw [q.apply_symm_apply, q.apply_symm_apply])
  obtain ⟨b, k, hb, hk, he⟩ := exists_localBorelIwasawa K (r' g)
  have hb₀ : (r b).val.BlockTriangular (parabolicLabel d e) := by
    apply (Matrix.blockTriangular_reindex_iff (e := q)).mpr
    intro i j hij
    have h : (e₀.symm j).1 < (e₀.symm i).1 := by
      simpa only [Function.comp_apply, q, Equiv.trans_apply, parabolicLabel,
        e.symm_apply_apply, Fin.lt_def] using hij
    have hij' : j < i := by
      have hh := finSigmaFinEquiv_lt_of_block_lt_local h
      change e₀ (e₀.symm j) < e₀ (e₀.symm i) at hh
      rwa [e₀.apply_symm_apply, e₀.apply_symm_apply] at hh
    exact hb hij'
  have hk₀ : r k ∈ localIntegralGL (n := Fin n) K := by
    show MatrixValBound K (r k).val 1 ∧ MatrixValBound K ((r k)⁻¹).val 1
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · exact hk.1 (q.symm i) (q.symm j)
    · rw [← map_inv]
      exact hk.2 (q.symm i) (q.symm j)
  exact ⟨⟨r b, hb₀⟩, ⟨r k, hk₀⟩, hr.symm.trans ((congrArg r he).trans (map_mul r b k))⟩

theorem exists_localParabolic_mul_integral (b : Fin n → ℕ) (g : GL (Fin n) K) :
    ∃ p : blockParabolic K b, ∃ k : localIntegralGL (n := Fin n) K, g = p.val * k.val := by
  obtain ⟨m, d, e, h⟩ := exists_orderedBlockCoordinates b
  obtain ⟨p, k, hg⟩ := exists_localBlockParabolic_mul_integral K e g
  have hp : p.val ∈ blockParabolic K b :=
    fun i j hij => p.2 (lt_of_not_ge fun hji => hij.not_ge ((h i j).mp hji))
  exact ⟨⟨p.val, hp⟩, k, hg⟩

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localParabolic_mul_integral
