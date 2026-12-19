import GaloisForLFunctions.HTGeometry.Thermofield.CornerLimits
import GaloisForLFunctions.HTGeometry.Thermofield.ColumnProfiles

/-!
# Thermal measurements with arbitrary simultaneous state budgets

One family of Gibbs mirrors is used in all experiments. Every excited
entry is coupled to a common ground level by a real analytic Hermitian
observable. A promise is boundedness for a specified subfamily of mirrors.
The detector is a linear quotient carrying multiplication by the parameter.

Interior spectra can prescribe arbitrary positive tradeoffs below L
while the full-family normalized limit algebra and every labelled limit
on every number of copies stay fixed. The marked observable has worst
entry magnitude exactly 1/t across the full family.
-/

open Filter Topology Module
open scoped RealInnerProductSpace
open HilbertMetric.AnalyticResponse
open HTGeometry.ConstraintRelativity
open HTGeometry.ConstraintRelativity.Continuation

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
noncomputable section

variable {ι σ κ : Type*}

namespace Column

/-- A Hermitian observable with entries connecting the ground to the
other levels and zero entries inside each of the two parts. -/
def starMatrix (b : regular ι) (t : ℝ) : Matrix (Option ι) (Option ι) ℂ
  | some i, none => b.val i t
  | none, some i => b.val i t
  | _, _ => 0

theorem hermitian (b : regular ι) (t : ℝ) : (starMatrix b t).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply]
  cases i <;> cases j <;> simp [starMatrix]

theorem bounded_scalar (m : ℕ) (i : ι) (b : regular ι) :
    coord i b ∈ realized (row m) ↔
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |b.val i t| / t^m ≤ M := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := (at_order m i b).mp h
    have hb := hg.continuousAt.abs.tendsto.eventually (gt_mem_nhds (lt_add_one |g 0|))
    refine ⟨|g 0|+1,?_⟩
    filter_upwards [he.filter_mono (nhdsGT_le_nhdsNE _), hb.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t et ht ep
    have hp := Set.mem_Ioi.mp ep
    rw [← et,abs_mul,abs_pow,abs_of_pos hp,mul_div_cancel_left₀ _ (pow_ne_zero m hp.ne')]
    exact ht.le
  · rintro ⟨M,h⟩
    rw [mem_realized]
    apply (liftable_iff _ _ _ (fun _ _ => (analyticAt_id.pow m).meromorphicAt)
      (fun j _ => ((coord i b).property j).meromorphicAt)).mpr
    refine ⟨M,Filter.Frequently.filter_mono (Eventually.frequently ?_) (nhdsGT_le_nhdsNE _)⟩
    filter_upwards [h,self_mem_nhdsWithin] with t ht ep
    have hp := Set.mem_Ioi.mp ep
    refine ⟨b.val i t / t^m,?_,?_⟩
    · intro j _
      change ⟪row m j t, b.val i t / t^m⟫ = b.val i t
      rw [Real.inner_apply,row,mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
    · rwa [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hp]

variable [Fintype ι]

/-- Entrywise boundedness for the direct operator and all the selected mirrors. -/
def Bounded (r : κ → ι → ℕ) (b : regular ι) : Prop :=
  ∀ i j : Option ι, ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ q, ‖channel (ground ∘ r) t (starMatrix b t) q i j‖ ≤ M

variable [Fintype κ]

theorem read_bound (r : κ → ι → ℕ) (b : regular ι) (i j : Option ι) :
    (∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ q, ‖channel (ground ∘ r) t (starMatrix b t) q i j‖ ≤ M) ↔
    ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖starMatrix b t i j‖ / t ^ distance (ground ∘ r) i j ≤ M := by
  apply exists_congr
  intro M
  apply eventually_congr
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with t ht h
  rw [(presents_distance _).bound (Set.mem_Ioi.mp ht) (Set.mem_Iio.mp h).le,
    div_le_iff₀ (pow_pos (Set.mem_Ioi.mp ht) _)]

/-- Boundedness of the physical mirrors imposes exactly the simultaneous
orders in the excited column. The conjugate row costs no extra order. -/
theorem bounded_iff (r : κ → ι → ℕ) (b : regular ι) :
    Bounded r b ↔ b ∈ orders (fun i => Finset.univ.sup (fun s => r s i)) := by
  have col (i : ι) :
      distance (ground ∘ r) (some i) none = Finset.univ.sup (fun s => r s i) := by
    simp [distance,ground]
  have back (i : ι) : distance (ground ∘ r) none (some i) = 0 := by
    simp [distance,ground]
  simp only [Bounded,read_bound]
  constructor
  · intro h i
    rw [bounded_scalar]
    simpa only [starMatrix,col,Complex.norm_real,Real.norm_eq_abs] using h (some i) none
  · intro h i j
    cases i with
    | none =>
      cases j with
      | none => exact ⟨0,Eventually.of_forall fun t => by simp [starMatrix]⟩
      | some j =>
        simpa only [starMatrix,back,Complex.norm_real,Real.norm_eq_abs] using
          (bounded_scalar 0 j b).mp (zero_order j b)
    | some i =>
      cases j with
      | none =>
        simpa only [starMatrix,col,Complex.norm_real,Real.norm_eq_abs] using
          (bounded_scalar _ i b).mp (h i)
      | some j => exact ⟨0,Eventually.of_forall fun t => by simp [starMatrix]⟩

omit [Fintype κ] in
theorem one (r : ι → ℕ) (b : regular ι) :
    Bounded (fun _ : Unit => r) b ↔ b ∈ orders r := by
  rw [bounded_iff]
  simp

end Column

namespace Box
open Column

/-- The direct channel imposes no order. Interior labels impose the
boundedness of their own Gibbs mirrors. -/
def promise (L : ℕ) (p : σ → ι → ℕ) : Option σ → ι → ℕ
  | none => fun _ => 0
  | some s => energies L p (.inr s)

/-- The top pole in every excited entry. -/
def signal (L : ℕ) (ι : Type*) := marked (fun _ : ι => L - 1)

/-- The dimension budget is on the whole analytic column at none and on
the subspace bounded for the selected mirror at each other index. -/
def accepts (L : ℕ) (p : σ → ι → ℕ) (b : regular ι) (n : Option σ → ℕ) :=
  Profile.feasible (single (shift ι)) (orders (fun _ => L))
    (fun s => orders (promise L p s)) b n

variable [Fintype ι] {L : ℕ} {p q : σ → ι → ℕ}

theorem promised (L : ℕ) (p : σ → ι → ℕ) (a : Option σ) (b : regular ι) :
    b ∈ orders (promise L p a) ↔ Bounded (fun _ : Unit => promise L p a) b :=
  (Column.one _ _).symm

theorem criteria (hL : 0 < L) (hp : Interior L p) (n : Option σ → ℕ) :
    accepts L p (signal L ι) n ↔
      L ≤ n none ∧ ∃ i, ∀ s, p s i ≤ n (some s) := by
  rw [accepts,signal,monomials]
  constructor
  · rintro ⟨i,_,he⟩
    have h := he none
    simp only [promise,add_zero] at h
    refine ⟨by omega,i,fun s => ?_⟩
    have hs := he (some s)
    have := hp s i
    simp only [promise,energies] at hs
    omega
  · rintro ⟨hn,i,hi⟩
    refine ⟨i,by omega,fun a => ?_⟩
    cases a with
    | none => simp only [promise,add_zero]; omega
    | some s =>
      have := hi s
      simp only [promise,energies]
      omega

variable [DecidableEq ι]

/-- Leaving just entry i short of its required order probes column i
of the table of budgets. All other entries have full order. -/
def target (L : ℕ) (i : ι) := marked (fun j => if j = i then L-1 else L)

theorem target_iff (hL : 0 < L) (hp : Interior L p) (i : ι) (n : Option σ → ℕ) :
    accepts L p (target L i) n ↔ L ≤ n none ∧ ∀ s, p s i ≤ n (some s) := by
  rw [accepts,target,monomials]
  constructor
  · rintro ⟨j,hj,he⟩
    have hj' : j = i := by by_contra h; simp [h] at hj
    subst j
    simp only [if_true] at he
    have h := he none
    simp only [promise,add_zero] at h
    refine ⟨by omega,fun s => ?_⟩
    have hs := he (some s)
    have := hp s i
    simp only [promise,energies] at hs
    omega
  · rintro ⟨hn,hi⟩
    refine ⟨i,by simp only [if_true]; omega,fun a => ?_⟩
    simp only [if_true]
    cases a with
    | none => simp only [promise,add_zero]; omega
    | some s =>
      have := hi s
      simp only [promise,energies]
      omega

/-- The labelled profiles recover the complete table of displacements,
including redundant labels and coordinates. -/
theorem recovery (hL : 0 < L) (hp : Interior L p) (hq : Interior L q) :
    (∀ i n, accepts L p (target L i) n ↔ accepts L q (target L i) n) ↔ p = q := by
  refine ⟨fun h => ?_,by intro h; rw [h]; intros; rfl⟩
  funext s i
  let cost (a : σ → ι → ℕ) : Option σ → ℕ
    | none => L
    | some j => a j i
  have h₁ := h i (cost q)
  have h₂ := h i (cost p)
  rw [target_iff hL hp, target_iff hL hq] at h₁ h₂
  exact le_antisymm ((h₁.mpr ⟨le_rfl,fun _ => le_rfl⟩).2 s)
    ((h₂.mp ⟨le_rfl,fun _ => le_rfl⟩).2 s)

variable [Fintype σ]

/-- The kernel to be forgotten consists exactly of responses with
bounded entries across the full thermal family. -/
theorem full (L : ℕ) (p : σ → ι → ℕ) (b : regular ι) :
    Bounded (energies L p) b ↔ b ∈ orders (fun _ => L) := by
  have he (i : ι) : Finset.univ.sup (fun s => energies L p s i) = L := by
    refine le_antisymm (Finset.sup_le fun s _ => le_height L p s i) ?_
    have h := Finset.le_sup (f := fun s => energies L p s i)
      (Finset.mem_univ (Sum.inl (fun _ => true)))
    simpa only [energies,if_true] using h
  rw [bounded_iff, funext he]

theorem peak (hL : 0 < L) (p : σ → ι → ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (i : ι) :
    IsGreatest (Set.range fun a =>
      ‖channel (spectra L p) t (starMatrix (signal L ι) t) a (some i) none‖) t⁻¹ := by
  have h : L - 1 < distance (spectra L p) (some i) none := by
    rw [column_distance]; omega
  have he : starMatrix (signal L ι) t (some i) none = (t : ℂ)^(L-1) :=
    Complex.ofReal_pow _ _
  have H := ((presents_distance _).precision _ _ h).2.1 t ht ht' _ he
  rwa [column_distance,show L - (L-1) = 1 from by omega,pow_one] at H

/-- All full-family observations at zero, for arbitrarily many copies,
are independent of the interior table. The worst singularity is fixed.
The common state budgets nevertheless realize its entire upward closure. -/
theorem separation (hL : 0 < L) (hp : Interior L p) (hq : Interior L q) :
    (∀ n, let r := together (spectra L p) n
          let s := together (spectra L q) n
          distance r = distance s ∧ compose (distance r) = compose (distance s) ∧
            chart r (distance r) 0 = chart s (distance s) 0) ∧
    (∀ t, 0 < t → t ≤ 1 → ∀ i : ι, IsGreatest (Set.range fun a =>
      ‖channel (spectra L p) t (starMatrix (signal L ι) t) a (some i) none‖) t⁻¹) ∧
    (∀ n, accepts L p (signal L ι) n ↔
      L ≤ n none ∧ ∃ i, ∀ s, p s i ≤ n (some s)) ∧
    ((∀ i n, accepts L p (target L i) n ↔ accepts L q (target L i) n) ↔ p = q) :=
  ⟨all_copies hp hq,fun _ ht ht' => peak hL p ht ht',criteria hL hp,recovery hL hp hq⟩

end Box
end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
