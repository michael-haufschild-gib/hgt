import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Shapes

/-! # Simultaneous exclusion at every future resolution

Neither the index of a forecast nor its resolution is fixed in
advance. The determinant exception is charged once for all scales. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d n : ℕ}
variable {B : ℕ}

abbrev Plan (K d : ℕ) := (B : ℕ) → Fin (slots B d) → Data K → Inputs d

def Admissible (j : Fin d ↪ Fin (n+2)) (p : Plan (n+2) d) :=
  ∀ B i, Measurable (p B i) ∧ Blind j (p B i)

def attempts (j : Fin d ↪ Fin (n+2)) (p : Plan (n+2) d) (B : ℕ) :=
  ⋃ w : Fin (slots B d) × Fin (bins (n+2) B),
    prediction j (fun x => rescale (p B w.1 x) B w.2.val) (error (n+2) d B)

theorem attempts_bound (j : Fin d ↪ Fin (n+2)) {p : Plan (n+2) d}
    (hp : Admissible j p) (hk : 64 ≤ n+2) (hd : 16 ≤ d) (hb : (n+2)^(128*d) ≤ B) :
    law (Coordinates (n+2)) (attempts j p B) ≤
      ENNReal.ofReal (1/((n+2:ℕ):ℝ)^4) * ENNReal.ofReal (1/(B:ℝ)^2) := by
  let K := n+2
  let W := Fin (slots B d) × Fin (bins K B)
  let f (w : W) (x : Data K) := rescale (p B w.1 x) B w.2.val
  have h (w : W) :
      law (Coordinates K) (prediction j (f w) (error K d B)) ≤
        ENNReal.ofReal (charge K d (error K d B)) := by
    apply conditional j _ _ (by unfold error; positivity)
    · exact measurable_pi_lambda _ fun i =>
        measurable_const.mul ((measurable_pi_apply i).comp (hp B w.1).1)
    · intro x y he
      unfold f
      rw [(hp B w.1).2 x y he]
  have hdk : d ≤ K := by simpa [K] using Fintype.card_le_of_injective j j.injective
  apply (measure_iUnion_fintype_le _ _).trans
  apply (Finset.sum_le_sum fun w _ => h w).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card W=slots B d*bins K B by simp [W],←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (list_price hk hd hdk hb)

def rejected (j : Fin d ↪ Fin (n+2)) (p : Plan (n+2) d) :=
  {x | ¬ample j x} ∪ ⋃ B, if (n+2)^(128*d) ≤ B then attempts j p B else ∅

def sumCost := ∑' B : ℕ, ENNReal.ofReal (1/(B:ℝ)^2)

theorem sumCost_finite : sumCost ≠ ⊤ :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).tsum_ofReal_ne_top

theorem rejected_bound (j : Fin d ↪ Fin (n+2)) {p : Plan (n+2) d}
    (hp : Admissible j p) (hk : 64 ≤ n+2) (hd : 16 ≤ d) :
    law (Coordinates (n+2)) (rejected j p) ≤
      (2+sumCost)*ENNReal.ofReal (1/((n+2:ℕ):ℝ)^4) := by
  apply (measure_union_le ..).trans
  rw [add_mul,mul_comm sumCost,sumCost,←ENNReal.tsum_mul_left]
  refine add_le_add ((tail j).trans ?_) ((measure_iUnion_le ..).trans (ENNReal.tsum_le_tsum ?_))
  · rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  intro B
  split
  · exact attempts_bound j hp hk hd (by assumption)
  rw [measure_empty]
  exact bot_le

theorem excluded {j : Fin d ↪ Fin (n+2)} {p : Plan (n+2) d} {x : Data (n+2)}
    (h : x ∉ rejected j p) (hb : (n+2)^(128*d) ≤ B)
    (i : Fin (slots B d)) (l : Fin (bins (n+2) B)) :
    ¬close (error (n+2) d B) (observe d (n+2) x) (rescale (p B i x) B l.val) := by
  intro he
  have ha : ample j x := not_not.mp fun h' => h (Or.inl h')
  apply h
  right
  apply mem_iUnion.mpr
  refine ⟨B,?_⟩
  rw [if_pos hb]
  exact mem_iUnion.mpr ⟨(i,l),ha,he⟩

#print axioms rejected_bound
#print axioms excluded

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
