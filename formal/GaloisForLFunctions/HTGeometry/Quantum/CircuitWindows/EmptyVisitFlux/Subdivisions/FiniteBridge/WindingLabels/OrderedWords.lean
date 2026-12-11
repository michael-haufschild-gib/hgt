import GaloisForLFunctions.HTGeometry.FiniteSpectralHaarRecurrenceLaw

/-! # Ordering the nearest-integer vectors of an independent frequency packet

A line with positive, rationally independent speeds crosses at most one
coordinate half-integer at a time. Its closed nearest-integer cells form
a chain even when both choices at a boundary are retained.
-/

open Finset Set
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
noncomputable section

/-- Relative phase speeds in turns, oriented positively. -/
def turnSpeed {d : ℕ} (w : Fin d → ℝ) (j : Fin d) : ℝ := |w j|/(2*Real.pi)

theorem turnSpeed_independent {d : ℕ} {w : Fin d → ℝ} (hw : RationallyIndependentFrequency w) :
    RationallyIndependentFrequency (turnSpeed w) := by
  classical
  intro n h
  let k (j : Fin d) : ℤ := if 0≤w j then n j else -n j
  have hk : finiteTorusCharacterDetuning k w = 0 := by
    unfold finiteTorusCharacterDetuning
    have he (j) : (k j:ℝ)*w j=(n j:ℝ)*|w j| := by
      by_cases hs : 0≤w j
      · simp [k,hs,abs_of_nonneg hs]
      · simp [k,hs,abs_of_neg (lt_of_not_ge hs)]
    simp_rw [he]
    change (∑ j, (n j:ℝ)*(|w j|/(2*Real.pi)))=0 at h
    simp_rw [←mul_div_assoc] at h
    rw [←Finset.sum_div] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have hz := hw k hk
  funext j
  have hj := congrFun hz j
  by_cases hs : 0≤w j <;> simpa [k,hs] using hj

private theorem single_detuning {d : ℕ} (v : Fin d → ℝ) (i : Fin d) (a : ℤ) :
    finiteTorusCharacterDetuning (fun l => if l=i then a else 0) v=(a:ℝ)*v i := by
  classical
  unfold finiteTorusCharacterDetuning
  simp only [apply_ite (fun z : ℤ => (z:ℝ)),Int.cast_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem turnSpeed_pos {d : ℕ} {w : Fin d → ℝ} (hw : RationallyIndependentFrequency w)
    (i : Fin d) : 0<turnSpeed w i := by
  have hne : w i ≠ 0 := by
    intro h
    have e := hw _ ((single_detuning w i 1).trans (by simp [h]))
    simpa using congrFun e i
  exact div_pos (abs_pos.mpr hne) (by positivity)

private theorem no_cross_relation {d : ℕ} {v : Fin d → ℝ} (hv : RationallyIndependentFrequency v)
    {i j : Fin d} (hij : i≠j) {a b : ℤ} (ha : a≠0) (h : (a:ℝ)*v i=(b:ℝ)*v j) : False := by
  classical
  let m (l : Fin d) : ℤ := (if l=i then a else 0)-(if l=j then b else 0)
  have hm : finiteTorusCharacterDetuning m v = 0 := by
    have he : finiteTorusCharacterDetuning m v =
        finiteTorusCharacterDetuning (fun l => if l=i then a else 0) v -
        finiteTorusCharacterDetuning (fun l => if l=j then b else 0) v := by
      simp only [finiteTorusCharacterDetuning,m,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [he,single_detuning,single_detuning,h,sub_self]
  have hh := congrFun (hv m hm) i
  exact ha (by simpa [m,hij] using hh)

/-- Distinct nearest integers at one coordinate force an exact half-integer tie. -/
private theorem half_tie {y : ℝ} {a b : ℤ} (hab : a≠b)
    (ha : |y-(a:ℝ)|≤1/2) (hb : |y-(b:ℝ)|≤1/2) :
    ∃ j : ℤ, 2*y=(2*j+1:ℤ) := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have hab' : (a:ℝ)≤b+1 := by linarith only [ha₁,hb₂]
  have hba' : (b:ℝ)≤a+1 := by linarith only [hb₁,ha₂]
  have hab₁ : a≤b+1 := by exact_mod_cast hab'
  have hba₁ : b≤a+1 := by exact_mod_cast hba'
  rcases lt_or_gt_of_ne hab with h|h
  · have he : b=a+1 := by omega
    subst b
    refine ⟨a,?_⟩
    push_cast at hb₁ ⊢
    linarith only [hb₁,ha₂]
  · have he : a=b+1 := by omega
    subst a
    refine ⟨b,?_⟩
    push_cast at ha₁ ⊢
    linarith only [ha₁,hb₂]

/-- All closed nearest-integer choices at all dates are comparable. -/
theorem ordered_lifts {d : ℕ} {v : Fin d → ℝ} (hv : RationallyIndependentFrequency v)
    (hp : ∀ j, 0<v j) {t u : ℝ} {n m : Fin d → ℤ}
    (ht : ∀ j, |t*v j-(n j:ℝ)|≤1/2) (hu : ∀ j, |u*v j-(m j:ℝ)|≤1/2) :
    n ≤ m ∨ m ≤ n := by
  have ascend {s s' : ℝ} {a b : ℤ} (hs : s<s')
      (ha : |s-(a:ℝ)|≤1/2) (hb : |s'-(b:ℝ)|≤1/2) : a≤b := by
    have h : (a:ℝ)<b+1 := by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,hs]
    have hz : a<b+1 := by exact_mod_cast h
    omega
  rcases lt_trichotomy t u with h|h|h
  · exact Or.inl fun j => ascend (mul_lt_mul_of_pos_right h (hp j)) (ht j) (hu j)
  · subst u
    by_cases hn : n ≤ m
    · exact Or.inl hn
    obtain ⟨i,hi⟩ : ∃ i, m i<n i := by simpa only [Pi.le_def,not_forall,not_le] using hn
    right
    intro j
    by_contra! hj
    have hij : i≠j := fun he => (he ▸ hi).not_gt hj
    obtain ⟨a,ha⟩ := half_tie hi.ne' (ht i) (hu i)
    obtain ⟨b,hb⟩ := half_tie hj.ne (ht j) (hu j)
    apply no_cross_relation hv hij (a := 2*b+1) (b := 2*a+1) (by omega)
    rw [←hb,←ha]
    ring
  · exact Or.inr fun j => ascend (mul_lt_mul_of_pos_right h (hp j)) (hu j) (ht j)

#print axioms ordered_lifts
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
