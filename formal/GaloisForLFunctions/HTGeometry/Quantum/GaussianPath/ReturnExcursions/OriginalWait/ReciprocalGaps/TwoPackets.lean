import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Bounded integer combinations of two synchronized winding vectors -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section

/-- At two near contacts, Dirichlet approximation cancels their common drift.
If the resulting packet vanishes, the mismatch of the physical times is controlled
by the fastest measured gap. -/
theorem two_packets {I : Type*} (g : I→ℝ) (P Q : I→ℤ) {r d t u : ℝ}
    (ht : 0≤t) (hu : 0<u) (htu : t≤u) (hr : 0≤r) (_hd : 0≤d)
    (hg : ∀ j, |g j|≤d) (hP : ∀ j, |(P j:ℝ)-t*g j|≤r)
    (hQ : ∀ j, |(Q j:ℝ)-u*g j|≤r) {L : ℕ} (hL : 0<L) :
    ∃ m n : ℤ, 0<m ∧ m≤L ∧ 0≤n ∧ n≤L ∧
      let τ := (m:ℝ)*t-(n:ℝ)*u
      let Z := fun j => m*P j-n*Q j
      |τ|≤u/(L+1) ∧ (∀ j, |(Z j:ℝ)-τ*g j|≤(m+n:ℤ)*r) ∧
      (∀ j, |(Z j:ℝ)|≤u/(L+1)*d+2*L*r) ∧
      (Z=0 → ∀ j, |τ| * |g j|≤(m+n:ℤ)*r) := by
  obtain ⟨n,m,hm,hmL,h⟩ := Real.exists_int_int_abs_mul_sub_le (t/u) hL
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hmL' : (m:ℝ)≤L := by exact_mod_cast hmL
  have hrange : 0≤(m:ℝ)*(t/u) ∧ (m:ℝ)*(t/u)≤L :=
    ⟨mul_nonneg hm'.le (div_nonneg ht hu.le),(mul_le_of_le_one_right hm'.le ((div_le_one hu).mpr htu)).trans hmL'⟩
  have heps : (1:ℝ)/(L+1)<1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1<L+1))
  have hband := abs_le.mp h
  have hn : 0≤n := by
    by_contra! hh
    have hnm : (n:ℝ)≤ -1 := by exact_mod_cast (show n≤ -1 by omega)
    linarith only [hband.2,hrange.1,hnm,heps]
  have hnL : n≤L := by
    by_contra! hh
    have hnm : (L:ℝ)+1≤n := by exact_mod_cast (show (L:ℤ)+1≤n by omega)
    linarith only [hband.1,hrange.2,hnm,heps]
  let τ := (m:ℝ)*t-(n:ℝ)*u
  let Z (j) := m*P j-n*Q j
  have hτ : |τ|≤u/(L+1) := by
    have hid : ((m:ℝ)*(t/u)-n)*u=τ := by dsimp only [τ]; field_simp [hu.ne']
    calc |τ| = |((m:ℝ)*(t/u)-n)*u| := congrArg abs hid.symm
         _ = |(m:ℝ)*(t/u)-n| * u := by rw [abs_mul,abs_of_pos hu]
         _ ≤ 1/(L+1)*u := mul_le_mul_of_nonneg_right h hu.le
         _ = _ := by ring
  have hn' : (0:ℝ)≤n := by exact_mod_cast hn
  have hdev (j) : |(Z j:ℝ)-τ*g j|≤(m+n:ℤ)*r := by
    have he : (Z j:ℝ)-τ*g j=(m:ℝ)*((P j:ℝ)-t*g j)+ -((n:ℝ)*((Q j:ℝ)-u*g j)) := by
      dsimp only [Z,τ]; push_cast; ring
    rw [he]
    have hh := abs_add_le ((m:ℝ)*((P j:ℝ)-t*g j)) (-((n:ℝ)*((Q j:ℝ)-u*g j)))
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hm',abs_of_nonneg hn'] at hh
    push_cast
    rw [add_mul]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (hP j) hm'.le) (mul_le_mul_of_nonneg_left (hQ j) hn'))
  refine ⟨m,n,hm,hmL,hn,hnL,hτ,hdev,fun j => ?_,fun hz j => ?_⟩
  · have hh := abs_add_le ((Z j:ℝ)-τ*g j) (τ*g j)
    rw [sub_add_cancel,abs_mul] at hh
    have hmul := mul_le_mul hτ (hg j) (abs_nonneg _) (div_nonneg hu.le (by positivity))
    have hs : ((m+n:ℤ):ℝ)≤2*L := by push_cast; linarith only [hmL',show (n:ℝ)≤L by exact_mod_cast hnL]
    linarith only [hh,hdev j,hmul,mul_le_mul_of_nonneg_right hs hr]
  · have hzero : Z j=0 := congrFun hz j
    simpa only [hzero,Int.cast_zero,zero_sub,abs_neg,abs_mul] using hdev j

#print axioms two_packets
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
