import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TwoLayers
import GaloisForLFunctions.HTGeometry.DirectionalProjectiveZeroLocusRealization
import GaloisForLFunctions.HTGeometry.GradedMultiplication

/-!
# Detecting relations by homogeneous forms

A single permitted step multiplies a linear form by a fixed form of degree d
and lands in degree d+1. There are no further products. For data in the upper
degree, a two-state linear test separates a form from prescribed rows precisely
when a common projective zero of the rows detects the form. At larger state
dimensions the test is restriction to a linear space, with formal polynomial
coefficients even over finite fields.

An arbitrary, possibly infinite, alphabet of multipliers is permitted. The
ambient data and state spaces here are finite when the variable set is finite.
-/

namespace HTGeometry.ConstraintRelativity.ProjectiveTests

open GaloisForLFunctions.HTGeometry MvPolynomial Module Continuation TwoLayers
noncomputable section

variable {K ι : Type*} [Field K] {d : ℕ}

/-- The space of forms of degree d. -/
abbrev Form (K ι : Type*) [Field K] (d : ℕ) := ↥(homogeneousSubmodule ι K d)

/-- A word regarded as a homogeneous monomial. -/
def mon {d : ℕ} (w : Fin d → ι) : Form K ι d :=
  ⟨∏ r, MvPolynomial.X (w r), by
    simpa using IsHomogeneous.prod Finset.univ (fun r => MvPolynomial.X (w r))
      (fun _ => 1) (fun r _ => isHomogeneous_X K (w r))⟩

def variableForm (i : ι) : Form K ι 1 := ⟨MvPolynomial.X i, isHomogeneous_X K i⟩

/-- Initial-to-terminal action of the multiplier p. -/
def multiply (p : Form K ι d) : Form K ι 1 →ₗ[K] Form K ι (d+1) :=
  mulDegreeHom p.property 1

def byLinear (L : Form K ι 1) : Form K ι d →ₗ[K] Form K ι (d+1) where
  toFun p := multiply p L
  map_add' p q := Subtype.ext (add_mul p.val q.val L.val)
  map_smul' c p := Subtype.ext (smul_mul_assoc c p.val L.val)

/-- Evaluation on a single layer. -/
def atPoint (c : ι → K) (d : ℕ) : Dual K (Form K ι d) where
  toFun p := eval c p.val
  map_add' p q := map_add (eval c) p.val q.val
  map_smul' a p := by
    change eval c (a • p.val) = a * eval c p.val
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

theorem atPoint_mul (c : ι → K) (p : Form K ι d) (x : Form K ι 1) :
    atPoint c (d+1) (multiply p x) = atPoint c d p * atPoint c 1 x :=
  map_mul (eval c) p.val x.val

theorem on_variable (c : ι → K) (i : ι) :
    atPoint c 1 (variableForm i) = c i := eval_X _

theorem atPoint_mon (c : ι → K) (w : Fin d → ι) :
    atPoint c d (mon w) = ∏ r, c (w r) := by
  change eval c (∏ r, MvPolynomial.X (w r)) = _
  simp only [map_prod,eval_X]

theorem atPoint_nonzero {c : ι → K} (hc : ∃ i, c i ≠ 0) (e : ℕ) :
    ∃ p, atPoint c e p ≠ 0 := by
  obtain ⟨i,hi⟩ := hc
  refine ⟨mon (fun _ : Fin e => i), ?_⟩
  simpa only [atPoint_mon, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using pow_ne_zero e hi

theorem mon_succ (w : Fin (d+1) → ι) :
    mon (K := K) w = multiply (mon (Fin.tail w)) (variableForm (w 0)) := by
  apply Subtype.ext
  change (∏ r, MvPolynomial.X (w r) : MvPolynomial ι K) =
    (∏ r, MvPolynomial.X (w (Fin.succ r))) * MvPolynomial.X (w 0)
  rw [Fin.prod_univ_succ,mul_comm]

variable [Fintype ι]

theorem word_span (p : Form K ι d) : ∃ a : (Fin d → ι) → K,
    (∑ w, a w • (mon w : Form K ι d)) = p := by
  obtain ⟨a, ha⟩ := exists_wordCoefficients_sum_eq_homogeneousPolynomial p.val d p.property
  refine ⟨a, Subtype.ext ?_⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,mon]
  exact ha

theorem finite_layer (K ι : Type*) [Field K] [Fintype ι] (d : ℕ) :
    FiniteDimensional K (Form K ι d) := by
  let p : ((Fin d → ι) → K) →ₗ[K] Form K ι d :=
    { toFun a := ∑ w, a w • mon w
      map_add' := fun a b => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun c a => by simp only [Pi.smul_apply,Finset.smul_sum,smul_assoc]; rfl }
  exact Module.Finite.of_surjective p fun x => word_span x

/-- Ordered words span the whole homogeneous layer over every field. -/
theorem on_words {f g : Dual K (Form K ι d)}
    (e : ∀ w, f (mon w) = g (mon w)) : f = g := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,hv⟩ := word_span p
  rw [← hv,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul,map_smul,e]

/-- A linear functional on degree one is evaluation at its coordinate vector. -/
theorem dual_linear (f : Dual K (Form K ι 1)) :
    f = atPoint (fun i => f (variableForm i)) 1 := by
  apply on_words
  intro w
  have e : mon (K := K) w = variableForm (w 0) := by
    apply Subtype.ext
    simp [mon, variableForm]
  rw [e, on_variable]

/-- All forms of positive degree are reached from degree one. -/
theorem onto (d : ℕ) :
    changes (@multiply K ι _ d) ⊤ = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  apply on_words
  intro w
  rw [mon_succ]
  exact (Submodule.mem_dualAnnihilator _).mp hf _ (mem_changes _ _ (Submodule.mem_top))

/-- Every codimension-one kernel in degree one comes from a point. -/
theorem point_of_kernel (N : Submodule K (Form K ι 1))
    [FiniteDimensional K (Form K ι 1 ⧸ N)]
    (hn : finrank K (Form K ι 1 ⧸ N) ≤ 1) (hne : N ≠ ⊤) :
    ∃ c : ι → K, (∃ i, c i ≠ 0) ∧ N = LinearMap.ker (atPoint c 1) := by
  have h : ∃ x, x ∉ N := by
    by_contra! he
    exact hne (eq_top_iff.mpr (fun x _ => he x))
  obtain ⟨x,hx⟩ := h
  obtain ⟨f,hf,hfx⟩ := TwoLayers.separate N x hx
  refine ⟨fun i => f (variableForm i), ?_, ?_⟩
  · by_contra! hz
    have he : f = 0 := by
      apply on_words
      intro w
      have ew : mon (K := K) w = variableForm (w 0) := by
        apply Subtype.ext
        simp [mon,variableForm]
      rw [ew, hz]
      rfl
    exact hfx (by rw [he]; rfl)
  · rw [← dual_linear f]
    exact same_kernel hf (hn.trans_eq (single_codim f hfx).2.symm)

omit [Fintype ι] in
private theorem replace_factor {c : ι → K} (L : Form K ι 1) (hL : atPoint c 1 L = 1)
    (f : Dual K (Form K ι (d+1)))
    (hf : changes multiply (LinearMap.ker (atPoint c 1)) ≤ LinearMap.ker f)
    (p : Form K ι d) (x : Form K ι 1) :
    f (multiply p x) = atPoint c 1 x * f (byLinear L p) := by
  have hx : x - atPoint c 1 x • L ∈ LinearMap.ker (atPoint c 1) := by
    rw [LinearMap.mem_ker,map_sub,map_smul,hL,smul_eq_mul,mul_one,sub_self]
  have h := LinearMap.mem_ker.mp (hf (mem_changes multiply p hx))
  rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h
  exact h

/-- A functional killing all multiples of linear forms vanishing at c
is proportional to evaluation at c. The proof includes finite fields. -/
theorem point_functional {c : ι → K} (hc : ∃ i, c i ≠ 0)
    (f : Dual K (Form K ι (d+1)))
    (hf : changes multiply (LinearMap.ker (atPoint c 1)) ≤ LinearMap.ker f) :
    ∃ a : K, f = a • atPoint c (d+1) := by
  obtain ⟨i, hi⟩ := hc
  let L := (c i)⁻¹ • (variableForm i : Form K ι 1)
  have hL : atPoint c 1 L = 1 := by
    unfold L
    rw [map_smul,on_variable,smul_eq_mul,inv_mul_cancel₀ hi]
  induction d with
  | zero =>
    let p := mon (K := K) (ι := ι) (fun _ : Fin 0 => i)
    refine ⟨f (byLinear L p), ?_⟩
    apply LinearMap.ext
    intro x
    have hp : multiply p x = x := by
      apply Subtype.ext
      change (∏ _ : Fin 0, MvPolynomial.X i) * x.val = x.val
      simp
    have hx := replace_factor L hL f hf p x
    rw [hp,mul_comm] at hx
    exact hx
  | succ d ih =>
    have hmul : changes multiply (LinearMap.ker (atPoint c 1)) ≤
        LinearMap.ker (f.comp (byLinear L : Form K ι (d+1) →ₗ[K] Form K ι (d+1+1))) := by
      apply changes_le.mpr
      intro p x hx
      have he : byLinear L (multiply p x) = multiply (byLinear L p) x := by
        apply Subtype.ext
        exact mul_right_comm p.val x.val L.val
      rw [LinearMap.mem_ker,LinearMap.comp_apply,he]
      exact LinearMap.mem_ker.mp (hf (mem_changes multiply _ hx))
    obtain ⟨a,ha⟩ := ih _ hmul
    refine ⟨a, ?_⟩
    apply on_words
    intro w
    rw [mon_succ,replace_factor L hL f hf]
    have eh := LinearMap.congr_fun ha (mon (Fin.tail w))
    rw [LinearMap.comp_apply, LinearMap.smul_apply,smul_eq_mul] at eh
    rw [eh,LinearMap.smul_apply,smul_eq_mul,atPoint_mul]
    ring

theorem point_kernel {c : ι → K} (hc : ∃ i, c i ≠ 0) (d : ℕ) :
    changes (@multiply K ι _ d) (LinearMap.ker (atPoint c 1)) =
      LinearMap.ker (atPoint c (d+1)) := by
  apply le_antisymm
  · apply changes_le.mpr
    intro p x hx
    rw [LinearMap.mem_ker,atPoint_mul,LinearMap.mem_ker.mp hx,mul_zero]
  · intro y hy
    by_contra he
    obtain ⟨f,hf,hfy⟩ := TwoLayers.separate _ y he
    obtain ⟨a,rfl⟩ := point_functional hc f hf
    exact hfy (by rw [LinearMap.smul_apply,LinearMap.mem_ker.mp hy,smul_zero])

/-- Detection on the first and terminal homogeneous layers. -/
def detects (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1)) (n : ℕ) : Prop :=
  retains (step multiply) (rows (Form K ι 1) M) (0,b) n

/-- Restriction to the linear space whose vanishing linear forms are N.
The quotient remembers coefficients even when the field is finite. -/
def restrictTo (N : Submodule K (Form K ι 1)) (d : ℕ) :=
  (changes (@multiply K ι _ d) N).mkQ

/-- The least dimension of a linear space on which b escapes the span
of the prescribed rows is exactly one less than its detection cost. -/
theorem restriction (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1)) (n : ℕ) :
    detects M b (n+1) ↔ ∃ N : Submodule K (Form K ι 1),
      finrank K (Form K ι 1 ⧸ N) ≤ n ∧ restrictTo N d b ∉ M.map (restrictTo N d) := by
  haveI := finite_layer K ι 1
  have e (N : Submodule K (Form K ι 1)) :
      restrictTo N d b ∈ M.map (restrictTo N d) ↔ b ∈ M ⊔ changes multiply N := by
    change b ∈ (M.map (restrictTo N d)).comap (restrictTo N d) ↔ _
    rw [Submodule.comap_map_eq, restrictTo, Submodule.ker_mkQ]
  rw [detects,TwoLayers.memory]
  simp only [e]
  exact ⟨fun ⟨N,_,h,hb⟩ => ⟨N,h,hb⟩, fun ⟨N,h,hb⟩ => ⟨N,inferInstance,h,hb⟩⟩

/-- Detection at dimension two is evaluation at an ordinary projective point. -/
theorem two_states (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1)) :
    detects M b 2 ↔ ∃ c : ι → K, (∃ i, c i ≠ 0) ∧
      M ≤ LinearMap.ker (atPoint c (d+1)) ∧ atPoint c (d+1) b ≠ 0 := by
  rw [detects, show 2 = 1+1 from rfl, TwoLayers.memory]
  constructor
  · rintro ⟨N,hfin,hn,hb⟩
    have hne : N ≠ ⊤ := by
      rintro rfl
      exact hb (by rw [onto, sup_top_eq]; trivial)
    obtain ⟨c,hc,rfl⟩ := point_of_kernel N hn hne
    rw [point_kernel hc] at hb
    refine ⟨c,hc,?_,fun h => hb (Submodule.mem_sup_right (LinearMap.mem_ker.mpr h))⟩
    intro p hp
    rw [LinearMap.mem_ker]
    by_contra he
    let a := atPoint c (d+1) b / atPoint c (d+1) p
    apply hb
    refine Submodule.mem_sup.mpr ⟨a • p, M.smul_mem a hp, b - a • p, ?_, add_sub_cancel _ _⟩
    unfold a
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]
  · rintro ⟨c,hc,hm,hb⟩
    obtain ⟨i,hi⟩ := hc
    have hx : atPoint c 1 (variableForm i) ≠ 0 := by rwa [on_variable]
    obtain ⟨hfin,hn⟩ := single_codim _ hx
    refine ⟨_,hfin,hn.le,?_⟩
    rw [point_kernel ⟨i,hi⟩, sup_eq_right.mpr hm]
    exact fun h => hb (LinearMap.mem_ker.mp h)

theorem no_single_state (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1)) :
    ¬ detects M b 1 := by
  change ¬ detects M b (0+1)
  rw [detects,TwoLayers.memory]
  rintro ⟨N,hfin,hn,hb⟩
  have h : N = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    by_contra he
    exact (Nat.not_succ_le_self 0) ((codim_positive N he).trans hn)
  exact hb (by rw [h,onto,sup_top_eq]; trivial)

universe v
variable {I J : Type v} [Fintype I]

/-- The row of terminal coefficients that already determines a complete jet. -/
def terminal (a : J → ProjectiveWordState I → K) (d : ℕ) (j : J) : Form K I (d+1) :=
  ⟨projectiveWordLawPolynomial a j (d+1),projectiveWordLawPolynomial_isHomogeneous a j (d+1)⟩

def terminalSpan (a : J → ProjectiveWordState I → K) (d : ℕ) :=
  Submodule.span K (Set.range (terminal a d))

/-- Identify a common projective zero with dependence of the actual
infinite jet tower for the same coefficients. -/
theorem dependent_iff [Fintype J] (a : J → ProjectiveWordState I → K) (d : ℕ)
    (c : I → K) (hc : ∃ i, c i ≠ 0) :
    (¬ AlgebraicIndependent K (fun r : ℕ =>
      directionalJet (projectiveCompleteDerivation a (d+1)) c r
        (projectiveCompleteRoot (K := K) (ι := I) (η := J)))) ↔
      terminalSpan a d ≤ LinearMap.ker (atPoint c (d+1)) := by
  rw [projectiveCompleteJet_dependent_iff_lawPolynomials_zero a d c hc,
    terminalSpan,Submodule.span_le]
  constructor
  · rintro h _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (h j)
  · exact fun h j => LinearMap.mem_ker.mp (h (Set.mem_range_self j))

/-- A test using two states distinguishes b from the terminal rows if and
only if b is nonzero somewhere on the full dependence horizon. -/
theorem complete_horizon [Fintype J] (a : J → ProjectiveWordState I → K)
    (d : ℕ) (b : Form K I (d+1)) :
    detects (terminalSpan a d) b 2 ↔ ∃ c : I → K, (∃ i, c i ≠ 0) ∧
      (¬ AlgebraicIndependent K (fun r : ℕ =>
        directionalJet (projectiveCompleteDerivation a (d+1)) c r
          (projectiveCompleteRoot (K := K) (ι := I) (η := J)))) ∧
      MvPolynomial.eval c b.val ≠ 0 := by
  rw [two_states]
  exact ⟨fun ⟨c,hc,hm,hb⟩ => ⟨c,hc,(dependent_iff a d c hc).mpr hm,hb⟩,
    fun ⟨c,hc,hm,hb⟩ => ⟨c,hc,(dependent_iff a d c hc).mp hm,hb⟩⟩

/-- Every list of homogeneous rows is the terminal list for a pencil.
The degree is shared, but neither linear independence nor reducedness
of the resulting zero locus is required. -/
theorem terminal_realization (F : J → Form K I (d+1)) :
    ∃ a : J → ProjectiveWordState I → K, terminal a d = F := by
  obtain ⟨a,ha⟩ := exists_projectiveWordCoefficients_lawPolynomials_eq
    (fun j => (F j).val) (d+1) (fun j => (F j).property)
  exact ⟨a,funext fun j => Subtype.ext (ha j)⟩

end
end HTGeometry.ConstraintRelativity.ProjectiveTests
