import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.WindowFraction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalErrors.PathOverlap
import GaloisForLFunctions.HTGeometry.PatchChainPullback
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PauliContextuality
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliNoncontextualCircuit

/-! # Commutator moments of single-site Pauli matrices on the chain

For H = ∑ u_l P_l over the on-site and nearest-neighbour Pauli words of a
path, [H,σ] keeps only the words anticommuting with σ, and its normalized
squared size is exactly 4 ∑ u_l² over those words. The double commutator
[H,[H,σ]] keeps only pairs of overlapping words whose first member meets
the site of σ, so it is bounded by the coefficients near that site, and
its sum over the sites is at most a constant times ∑ u_l⁴. With the
longitudinal fields of mean square α and couplings of mean fourth power β
this gives total high-frequency mass of order α²/β per site, hence a share
of expensive dates in every window. -/

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
noncomputable section

/-- A Pauli word commutes with a single-site Pauli matrix exactly when its
letter at that site is trivial or the same. -/
theorem spin_commute_iff {S : Type*} [Fintype S] [DecidableEq S] (v : S) (a : Fin 3)
    (W : S → Option (Fin 3)) :
    Commute (spin v a) (finitePauliMatrix W) ↔ W v=none ∨ W v=some a := by
  change Commute (finitePauliMatrix (singlePauliAxisLabel v a)) (finitePauliMatrix W) ↔ _
  rw [finitePauli_commute_iff_sign,finitePauliConjugationSign_singlePauliAxisLabel]
  unfold boolPauliConjugationSign
  by_cases h : W v=none ∨ W v=some a
  · have h' : (some a : Option (Fin 3))=none ∨ W v=none ∨ some a=W v := by
      rcases h with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
    rw [if_pos h']
    exact ⟨fun _ => h,fun _ => rfl⟩
  · have h' : ¬((some a : Option (Fin 3))=none ∨ W v=none ∨ some a=W v) := by
      rintro (h1|h1|h1)
      · exact Option.some_ne_none a h1
      · exact h (Or.inl h1)
      · exact h (Or.inr h1.symm)
    rw [if_neg h']
    exact ⟨fun hc => absurd hc (by norm_num),fun hc => absurd hc h⟩

/-- Right multiplication by a Hermitian involution keeps the Hilbert–Schmidt size. -/
theorem frobSq_mul_involution {d : Type*} [Fintype d] [DecidableEq d] (M : Matrix d d ℂ)
    {P : Matrix d d ℂ} (hP : P.IsHermitian) (hsq : P*P=1) : frobSq (M*P)=frobSq M := by
  apply Complex.ofReal_injective
  have hPs : star P=P := hP
  have he : M*P*(P*star M)=M*(P*P)*star M := by noncomm_ring
  rw [ofReal_frobSq_eq_trace,ofReal_frobSq_eq_trace,star_mul,hPs,trace_mul_comm,he,hsq,mul_one,
    trace_mul_comm]

variable {n : ℕ}

/-- Pauli matrix of a path label. -/
private abbrev term (l : PathLabel n) : SpinMatrix (Fin (n+2)) := finitePauliMatrix (pathWord l)

/-- Commutator of one term with a single-site Pauli matrix. -/
private def bracket (l : PathLabel n) (k : Fin (n+2) × Fin 3) : SpinMatrix (Fin (n+2)) :=
  term l*spin k.1 k.2-spin k.1 k.2*term l

private theorem norm_bracket_le (l : PathLabel n) (k : Fin (n+2) × Fin 3) : ‖bracket l k‖ ≤ 2 := by
  have h1 : ‖term l‖=1 := norm_finitePauliMatrix _
  have h2 : ‖spin k.1 k.2‖=1 := norm_finitePauliMatrix _
  calc
    _ ≤ ‖term l*spin k.1 k.2‖+‖spin k.1 k.2*term l‖ := norm_sub_le _ _
    _ ≤ ‖term l‖*‖spin k.1 k.2‖+‖spin k.1 k.2‖*‖term l‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 := by
      rw [h1,h2]
      norm_num

/-- A word trivial at a site commutes with the Pauli matrices of that site. -/
private theorem commute_term_spin {l : PathLabel n} {v : Fin (n+2)} (h : pathWord l v=none)
    (a : Fin 3) : Commute (term l) (spin v a) := by
  change Commute (finitePauliMatrix (pathWord l)) (finitePauliMatrix (siteLabel v a))
  apply commute_finitePauliMatrix_of_disjoint
  rw [labelSupport_siteLabel,Finset.disjoint_singleton_right,mem_labelSupport]
  exact fun hc => hc h

/-- A word disjoint from a word meeting the site commutes with its bracket. -/
private theorem commute_term_bracket {l q : PathLabel n} {k : Fin (n+2) × Fin 3}
    (hl : pathWord l k.1 ≠ none) (hq : q ∉ pathOverlaps l) :
    Commute (term q) (bracket l k) := by
  have hd : Disjoint (labelSupport (pathWord l)) (labelSupport (pathWord q)) := by
    by_contra h
    exact hq (mem_pathOverlaps.mpr h)
  have h1 : Commute (term q) (term l) := commute_finitePauliMatrix_of_disjoint hd.symm
  have h2 : Commute (term q) (spin k.1 k.2) := commute_term_spin (by
    by_contra h
    exact Finset.disjoint_left.mp hd (mem_labelSupport.mpr hl) (mem_labelSupport.mpr h)) k.2
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

private theorem commutator_eq_sum_univ (u : PathShell n) (X : SpinMatrix (Fin (n+2))) :
    pathHamiltonian u*X-X*pathHamiltonian u =
      ∑ l : PathLabel n, ((u l:ℝ):ℂ) • (term l*X-X*term l) := by
  rw [pathHamiltonian_eq_sum,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun l _ => by rw [smul_mul_assoc,mul_smul_comm,smul_sub]

/-- Only the words meeting the site enter [H,σ]. -/
private theorem commutator_eq_sum (u : PathShell n) (k : Fin (n+2) × Fin 3) :
    pathHamiltonian u*spin k.1 k.2-spin k.1 k.2*pathHamiltonian u =
      ∑ l ∈ pathIncidentLabels k.1, ((u l:ℝ):ℂ) • bracket l k := by
  classical
  rw [commutator_eq_sum_univ]
  exact (Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
    have hnone := pathWord_none_of_not_incidentSite k.1 l fun h =>
      hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [(commute_term_spin hnone k.2).eq,sub_self,smul_zero]).symm

/-- Twice the coefficients of the words anticommuting with the Pauli matrix. -/
private def antiShell (u : PathShell n) (k : Fin (n+2) × Fin 3) (l : PathLabel n) : ℝ :=
  if pathWord l k.1=none ∨ pathWord l k.1=some k.2 then 0 else 2*u l

private theorem frobSq_eq_hsNormSq {d : Type*} [Fintype d] (M : Matrix d d ℂ) :
    frobSq M=hsNormSq M := by
  unfold frobSq hsNormSq
  exact Finset.sum_comm

/-- Second moment on the chain: four times the squared couplings whose
letter at the site is a Pauli matrix different from the probe. -/
theorem secondMoment_path (u : PathShell n) (k : Fin (n+2) × Fin 3) :
    secondMoment (pathHamiltonian u) k =
      4*∑ l : PathLabel n,
        if pathWord l k.1=none ∨ pathWord l k.1=some k.2 then 0 else u l^2 := by
  have hbr (l : PathLabel n) :
      ((u l:ℝ):ℂ) • (term l*spin k.1 k.2-spin k.1 k.2*term l) =
        ((antiShell u k l:ℝ):ℂ) • term l*spin k.1 k.2 := by
    unfold antiShell
    by_cases h : pathWord l k.1=none ∨ pathWord l k.1=some k.2
    · rw [if_pos h,((spin_commute_iff k.1 k.2 (pathWord l)).mpr h).eq,sub_self,smul_zero,
        Complex.ofReal_zero,zero_smul,zero_mul]
    · have ha := finitePauliMatrix_anticommute_of_not_commute (siteLabel k.1 k.2) (pathWord l)
        fun hc => h ((spin_commute_iff k.1 k.2 (pathWord l)).mp hc)
      change spin k.1 k.2*term l= -(term l*spin k.1 k.2) at ha
      rw [if_neg h,ha,sub_neg_eq_add,smul_mul_assoc,←two_smul ℂ (term l*spin k.1 k.2),smul_smul]
      congr 1
      push_cast
      ring
  have hcomm : pathHamiltonian u*spin k.1 k.2-spin k.1 k.2*pathHamiltonian u =
      (∑ l : PathLabel n, ((antiShell u k l:ℝ):ℂ) • term l)*spin k.1 k.2 := by
    rw [commutator_eq_sum_univ,Finset.sum_mul]
    exact sum_congr rfl fun l _ => hbr l
  have hfs : frobSq (∑ l : PathLabel n, ((antiShell u k l:ℝ):ℂ) • term l) =
      2^(n+2)*∑ l : PathLabel n, antiShell u k l^2 := by
    rw [frobSq_eq_hsNormSq]
    exact hsNormSq_pauliCombination pathWord_injective _
  have hcard : (Fintype.card (Fin (n+2) → Bool):ℝ)=2^(n+2) := by simp
  unfold secondMoment
  rw [hcomm,frobSq_mul_involution _ (spin_isHermitian k.1 k.2) (spin_sq k.1 k.2),hfs,hcard,
    mul_div_cancel_left₀ _ (by positivity),Finset.mul_sum]
  exact sum_congr rfl fun l _ => by
    unfold antiShell
    split_ifs <;> ring

/-- A field along another axis at the site is seen by the second moment. -/
theorem le_secondMoment_path (u : PathShell n) (v : Fin (n+2)) {a b : Fin 3} (hab : b ≠ a) :
    4*u (.inl (v,b))^2 ≤ secondMoment (pathHamiltonian u) (v,a) := by
  rw [secondMoment_path]
  have hne : ¬(pathWord (Sum.inl (v,b) : PathLabel n) v=none ∨
      pathWord (Sum.inl (v,b) : PathLabel n) v=some a) := by
    simp [pathWord,onsiteWord,hab]
  have hs := Finset.single_le_sum
    (f:=fun l : PathLabel n => if pathWord l v=none ∨ pathWord l v=some a then (0:ℝ) else u l^2)
    (fun l _ => by
      split_ifs
      exacts [le_rfl,sq_nonneg _]) (Finset.mem_univ (Sum.inl (v,b)))
  dsimp only at hs ⊢
  rw [if_neg hne] at hs
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- Product weight of the overlapping pairs of words whose first member meets the site. -/
def overlapWeight (u : PathShell n) (v : Fin (n+2)) : ℝ :=
  ∑ l ∈ pathIncidentLabels v, ∑ q ∈ pathOverlaps l, |u l| * |u q|

/-- Fourth moment on the chain: [H,[H,σ]] is a sum over overlapping pairs
of words, the first meeting the site, each of norm at most four. -/
theorem fourthMoment_path_le (u : PathShell n) (k : Fin (n+2) × Fin 3) :
    fourthMoment (pathHamiltonian u) k ≤ 16*overlapWeight u k.1^2 := by
  classical
  have hinner (l : PathLabel n) (hl : l ∈ pathIncidentLabels k.1) :
      ‖pathHamiltonian u*bracket l k-bracket l k*pathHamiltonian u‖ ≤
        4*∑ q ∈ pathOverlaps l, |u q| := by
    have hinc : pathWord l k.1 ≠ none :=
      pathWord_ne_none_of_incident (Finset.mem_filter.mp hl).2
    have hres : ∑ q ∈ pathOverlaps l,
        ((u q:ℝ):ℂ) • (term q*bracket l k-bracket l k*term q) =
          ∑ q : PathLabel n, ((u q:ℝ):ℂ) • (term q*bracket l k-bracket l k*term q) :=
      Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by
        rw [(commute_term_bracket hinc hq).eq,sub_self,smul_zero]
    rw [commutator_eq_sum_univ,←hres]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro q _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : ‖term q‖=1 := norm_finitePauliMatrix _
    have h2 := norm_bracket_le l k
    calc
      _ ≤ ‖term q*bracket l k‖+‖bracket l k*term q‖ := norm_sub_le _ _
      _ ≤ ‖term q‖*‖bracket l k‖+‖bracket l k‖*‖term q‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 4 := by
        rw [h1]
        linarith only [h2]
  have houter : ‖pathHamiltonian u*(pathHamiltonian u*spin k.1 k.2-spin k.1 k.2*pathHamiltonian u)-
      (pathHamiltonian u*spin k.1 k.2-spin k.1 k.2*pathHamiltonian u)*pathHamiltonian u‖ ≤
        4*overlapWeight u k.1 := by
    rw [commutator_eq_sum u k,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold overlapWeight
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro l hl
    rw [mul_smul_comm,smul_mul_assoc,←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      ←Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (hinner l hl) (abs_nonneg (u l))
    linarith only [h]
  have hc : (0:ℝ)<Fintype.card (Fin (n+2) → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq := pow_le_pow_left₀ (norm_nonneg _) houter 2
  unfold fourthMoment
  rw [div_le_iff₀ hc]
  calc
    _ ≤ (Fintype.card (Fin (n+2) → Bool):ℝ)*
        ‖pathHamiltonian u*(pathHamiltonian u*spin k.1 k.2-spin k.1 k.2*pathHamiltonian u)-
          (pathHamiltonian u*spin k.1 k.2-spin k.1 k.2*pathHamiltonian u)*pathHamiltonian u‖^2 :=
      frobSq_le_card_mul_opNorm_sq _
    _ ≤ (Fintype.card (Fin (n+2) → Bool):ℝ)*(4*overlapWeight u k.1)^2 :=
      mul_le_mul_of_nonneg_left hsq hc.le
    _ = _ := by ring

/-- The pair weight in fourth powers: at most 21 words meet a site and at
most 42 words overlap a given one. -/
theorem overlapWeight_sq_le (u : PathShell n) (v : Fin (n+2)) :
    overlapWeight u v^2 ≤
      441*∑ l ∈ pathIncidentLabels v, ∑ q ∈ pathOverlaps l, (u l^4+u q^4) := by
  unfold overlapWeight
  have h1 := sq_sum_le_card_mul_sum_sq (s:=pathIncidentLabels v)
    (f:=fun l => ∑ q ∈ pathOverlaps l, |u l| * |u q|)
  have hc1 : ((pathIncidentLabels v).card:ℝ) ≤ 21 := by exact_mod_cast pathIncidentLabels_card v
  have h2 (l : PathLabel n) : (∑ q ∈ pathOverlaps l, |u l| * |u q|)^2 ≤
      21*∑ q ∈ pathOverlaps l, (u l^4+u q^4) := by
    have h := sq_sum_le_card_mul_sum_sq (s:=pathOverlaps l) (f:=fun q => |u l| * |u q|)
    have hc : ((pathOverlaps l).card:ℝ) ≤ 42 := by exact_mod_cast pathOverlaps_card_le l
    have hq (q : PathLabel n) : (|u l| * |u q|)^2 ≤ (u l^4+u q^4)/2 := by
      rw [mul_pow,sq_abs,sq_abs]
      nlinarith only [sq_nonneg (u l^2-u q^2)]
    have hs : ∑ q ∈ pathOverlaps l, (|u l| * |u q|)^2 ≤
        (∑ q ∈ pathOverlaps l, (u l^4+u q^4))/2 := by
      rw [Finset.sum_div]
      exact sum_le_sum fun q _ => hq q
    have hs0 : 0 ≤ ∑ q ∈ pathOverlaps l, (|u l| * |u q|)^2 := sum_nonneg fun q _ => sq_nonneg _
    calc
      _ ≤ ((pathOverlaps l).card:ℝ)*∑ q ∈ pathOverlaps l, (|u l| * |u q|)^2 := h
      _ ≤ 42*∑ q ∈ pathOverlaps l, (|u l| * |u q|)^2 := mul_le_mul_of_nonneg_right hc hs0
      _ ≤ 42*((∑ q ∈ pathOverlaps l, (u l^4+u q^4))/2) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have hs : ∑ l ∈ pathIncidentLabels v, (∑ q ∈ pathOverlaps l, |u l| * |u q|)^2 ≤
      21*∑ l ∈ pathIncidentLabels v, ∑ q ∈ pathOverlaps l, (u l^4+u q^4) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun l _ => h2 l
  have hs0 : 0 ≤ ∑ l ∈ pathIncidentLabels v, (∑ q ∈ pathOverlaps l, |u l| * |u q|)^2 :=
    sum_nonneg fun l _ => sq_nonneg _
  calc
    _ ≤ ((pathIncidentLabels v).card:ℝ)*
        ∑ l ∈ pathIncidentLabels v, (∑ q ∈ pathOverlaps l, |u l| * |u q|)^2 := h1
    _ ≤ 21*∑ l ∈ pathIncidentLabels v, (∑ q ∈ pathOverlaps l, |u l| * |u q|)^2 :=
      mul_le_mul_of_nonneg_right hc1 hs0
    _ ≤ 21*(21*∑ l ∈ pathIncidentLabels v, ∑ q ∈ pathOverlaps l, (u l^4+u q^4)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

/-- Summed over the sites, the fourth moments of one probe axis are at most
a constant times the fourth powers of all couplings. -/
theorem sum_fourthMoment_path_le (u : PathShell n) (a : Fin 3) :
    ∑ v : Fin (n+2), fourthMoment (pathHamiltonian u) (v,a) ≤
      1185408*∑ l : PathLabel n, u l^4 := by
  classical
  let F (l : PathLabel n) : ℝ := ∑ q ∈ pathOverlaps l, (u l^4+u q^4)
  have hF (l : PathLabel n) : 0 ≤ F l := sum_nonneg fun q _ => by positivity
  have hsite (v : Fin (n+2)) : fourthMoment (pathHamiltonian u) (v,a) ≤
      7056*∑ l ∈ pathIncidentLabels v, F l := by
    have h1 := fourthMoment_path_le u (v,a)
    have h2 := overlapWeight_sq_le u v
    change overlapWeight u v^2 ≤ 441*∑ l ∈ pathIncidentLabels v, F l at h2
    dsimp only at h1
    linarith only [h1,h2]
  -- every word meets at most two sites
  have hdouble : ∑ v : Fin (n+2), ∑ l ∈ pathIncidentLabels v, F l ≤
      2*∑ l : PathLabel n, F l := by
    have hr (v : Fin (n+2)) : ∑ l ∈ pathIncidentLabels v, F l =
        ∑ l : PathLabel n, if pathIncident v l then F l else 0 := by
      rw [←Finset.sum_filter]
      rfl
    simp_rw [hr]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply sum_le_sum
    intro l _
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hcard : (univ.filter fun v : Fin (n+2) => pathIncident v l).card ≤ 2 :=
      (Finset.card_le_card fun v hv => mem_labelSupport.mpr
        (pathWord_ne_none_of_incident (Finset.mem_filter.mp hv).2)).trans
          (pathWord_support_card_le_two l)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hF l)
  -- overlapping pairs cost 84 times the fourth powers
  have hov : ∑ l : PathLabel n, F l ≤ 84*∑ l : PathLabel n, u l^4 := by
    let w : PathShell n := WithLp.toLp 2 fun l => u l^2
    have h := path_sum_overlap_squares_le w
    have hn : ‖w‖^2=∑ l : PathLabel n, u l^4 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun l _ => by
        change ‖u l^2‖^2=u l^4
        rw [Real.norm_eq_abs,sq_abs]
        ring
    rw [hn] at h
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun l _ => sum_congr rfl fun q _ => by
      change u l^4+u q^4=(u l^2)^2+(u q^2)^2
      ring
  calc
    _ ≤ ∑ v : Fin (n+2), 7056*∑ l ∈ pathIncidentLabels v, F l := sum_le_sum fun v _ => hsite v
    _ = 7056*∑ v : Fin (n+2), ∑ l ∈ pathIncidentLabels v, F l := by rw [Finset.mul_sum]
    _ ≤ 7056*(2*(84*∑ l : PathLabel n, u l^4)) :=
      mul_le_mul_of_nonneg_left
        (hdouble.trans (mul_le_mul_of_nonneg_left hov (by norm_num))) (by norm_num)
    _ = _ := by ring

/-- Chain law. Longitudinal fields of mean square at least α and couplings
of mean fourth power at most β leave, in every window of length at least
4/√(2α), a share κ/24 of dates without a circuit of s gates at error ε,
whenever κ ≤ α²/(296352 β), κ ≤ 1 and 12 s + 6 ε² K ≤ κK/4. -/
theorem path_expensive_share (u : PathShell n) {α β κ : ℝ} (hα : 0<α) (hβ : 0<β)
    (hlow : α*(n+2:ℕ) ≤ ∑ v : Fin (n+2), u (.inl (v,2))^2)
    (hup : ∑ l : PathLabel n, u l^4 ≤ β*(n+2:ℕ)) (hκ1 : κ ≤ 1)
    (hκ : κ*(296352*β) ≤ α^2) {ε : ℝ} (s : ℕ) {a b : ℝ} (hw : 4/√(2*α) ≤ b-a)
    (hθ : 12*(s:ℝ)+6*ε^2*(n+2:ℕ) ≤ κ*(n+2:ℕ)/4) :
    κ/24*(b-a) ≤ volume.real ({t | ¬HasProjectiveCircuitApproximation (n+2) ε s
      (unitaryEvolution (pathHamiltonian u) t)} ∩ Set.Icc a b) := by
  have hH : (pathHamiltonian u).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_pathHamiltonian u)
  have hΩ : 0<√(2*α) := Real.sqrt_pos.mpr (by positivity)
  have hΩ2 : √(2*α)^2=2*α := Real.sq_sqrt (by positivity)
  have hN : (0:ℝ)<((n+2:ℕ):ℝ) := by positivity
  let G : Finset (Fin (n+2) × Fin 3) := univ ×ˢ {0}
  have hG (f : Fin (n+2) × Fin 3 → ℝ) : ∑ k ∈ G, f k=∑ v : Fin (n+2), f (v,0) := by
    rw [Finset.sum_product]
    exact sum_congr rfl fun v _ => Finset.sum_singleton _ _
  have hcard : (G.card:ℝ)=((n+2:ℕ):ℝ) := by
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Finset.card_singleton,mul_one]
  have hm2 : 4*(α*(n+2:ℕ)) ≤ ∑ k ∈ G, secondMoment (pathHamiltonian u) k := by
    rw [hG]
    calc
      _ ≤ 4*∑ v : Fin (n+2), u (.inl (v,2))^2 := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ = ∑ v : Fin (n+2), 4*u (.inl (v,2))^2 := Finset.mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun v _ => le_secondMoment_path u v (by decide)
  have hm4 : ∑ k ∈ G, fourthMoment (pathHamiltonian u) k ≤ 1185408*(β*(n+2:ℕ)) := by
    rw [hG]
    exact (sum_fourthMoment_path_le u 0).trans (mul_le_mul_of_nonneg_left hup (by norm_num))
  have hsf := sum_siteHighMass_ge hH (Ω:=√(2*α)) G (by
    rw [hcard,hΩ2]
    linarith only [hm2,mul_pos hα hN])
  rw [hcard,hΩ2] at hsf
  have hGle : ∑ k ∈ G, siteHighMass hH (√(2*α)) k ≤
      ∑ k : Fin (n+2) × Fin 3, siteHighMass hH (√(2*α)) k :=
    Finset.sum_le_univ_sum_of_nonneg fun k => siteHighMass_nonneg hH _ k
  have hG0 : 0 ≤ ∑ k ∈ G, siteHighMass hH (√(2*α)) k :=
    sum_nonneg fun k _ => siteHighMass_nonneg hH _ k
  have hsq : (2*(α*(n+2:ℕ)))^2 ≤
      ((∑ k ∈ G, secondMoment (pathHamiltonian u) k)-(n+2:ℕ)*(2*α))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hm2]) 2
  have hprod : (∑ k ∈ G, fourthMoment (pathHamiltonian u) k)*
      ∑ k ∈ G, siteHighMass hH (√(2*α)) k ≤
        1185408*(β*(n+2:ℕ))*∑ k : Fin (n+2) × Fin 3, siteHighMass hH (√(2*α)) k :=
    mul_le_mul hm4 hGle hG0 (by positivity)
  have hmass : κ*(n+2:ℕ) ≤ ∑ k : Fin (n+2) × Fin 3, siteHighMass hH (√(2*α)) k := by
    have hc : (0:ℝ)<1185408*(β*(n+2:ℕ)) := by positivity
    have h1 : 1185408*(β*(n+2:ℕ))*(κ*(n+2:ℕ)) ≤ (2*(α*(n+2:ℕ)))^2 := by
      have h := mul_le_mul_of_nonneg_right hκ (by positivity : (0:ℝ) ≤ 4*((n+2:ℕ):ℝ)^2)
      linarith only [h]
    exact le_of_mul_le_mul_left (h1.trans (hsq.trans (hsf.trans hprod))) hc
  exact expensive_share hH s hΩ hw (by linarith only [hκ1]) (by omega) hmass hθ

#print axioms secondMoment_path
#print axioms sum_fourthMoment_path_le
#print axioms path_expensive_share
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns