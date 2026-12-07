import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SignSymmetry
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.EnergyRotation.PhysicalEcho
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.OnsiteOperatorDistance
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalErrors.PathOverlap
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalErrors.BlockCommutators
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.GaussianMass

/-!
# Pauli words on the orbit pay for reversed fields with local masses

Conjugation by a Pauli word Q reverses the chain terms that anticommute
with Q; write H' for the conjugated chain. If the evolution comes within
operator distance d < 1 of Q at any date, the energy rotation test gives
4(1-d)‖H-H'‖² ≤ π²‖[H,H']‖. Here [H,H'] = -[H,H-H'], and H-H' contains only
terms meeting the support of Q, each of which fails to commute with at
most 42 terms of H. So the commutator is linear in the support of Q, while
two product states with opposite spins show that ‖H-H'‖ is at least twice
the total field transverse to the letters of Q. Hence the transverse field
of a word seen on the orbit is at most of order max|u| times the square
root of its support, and the support is at most twice the number of sites
with two weak field components plus a term of order (max|u|/r)².
-/

open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SparseWords
open UntouchedSites.ErrorLaw EnergyRotation
noncomputable section
variable {n : ℕ}

/-- Total absolute coupling of the chain terms that overlap the term l. -/
def localMass (u : PathShell n) (l : PathLabel n) : ℝ := ∑ q ∈ pathOverlaps l, |u q|

/-- The commutator of two chains is bounded by the difference of their
couplings weighted with the local masses of one of them. -/
theorem norm_commutator_le_localMass (u v : PathShell n) :
    ‖pathHamiltonian u*pathHamiltonian v-pathHamiltonian v*pathHamiltonian u‖ ≤
      2*∑ l, |v l-u l| * localMass u l := by
  classical
  let X (l : PathLabel n) : Matrix (Fin (n+2) → Bool) (Fin (n+2) → Bool) ℂ :=
    ((u l:ℝ):ℂ) • finitePauliMatrix (pathWord l)
  let Y (l : PathLabel n) : Matrix (Fin (n+2) → Bool) (Fin (n+2) → Bool) ℂ :=
    ((v l-u l:ℝ):ℂ) • finitePauliMatrix (pathWord l)
  have hX (l : PathLabel n) : ‖X l‖=|u l| := by
    simp only [X,norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hY (l : PathLabel n) : ‖Y l‖=|v l-u l| := by
    simp only [Y,norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hu : pathHamiltonian u=∑ l, X l := pathHamiltonian_eq_sum u
  have hv : pathHamiltonian v=(∑ l, X l)+∑ l, Y l := by
    rw [pathHamiltonian_eq_sum v,←sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    change _=((u l:ℝ):ℂ) • finitePauliMatrix (pathWord l)+
      ((v l-u l:ℝ):ℂ) • finitePauliMatrix (pathWord l)
    rw [←add_smul,←Complex.ofReal_add,add_sub_cancel]
  have hcomm : pathHamiltonian u*pathHamiltonian v-pathHamiltonian v*pathHamiltonian u =
      (∑ l, X l)*(∑ l, Y l)-(∑ l, Y l)*(∑ l, X l) := by
    rw [hv,hu]
    noncomm_ring
  rw [hcomm]
  apply (LocalErrors.norm_commutator_sums univ univ X Y).trans
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun l _ => ?_
  have hterm (q : PathLabel n) :
      ‖X q*Y l-Y l*X q‖ ≤ if q ∈ pathOverlaps l then 2*(|v l-u l| * |u q|) else 0 := by
    split_ifs with hq
    · have hn := (norm_sub_le (X q*Y l) (Y l*X q)).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      rw [hX,hY] at hn
      linarith only [hn]
    · have hd : Disjoint (labelSupport (pathWord l)) (labelSupport (pathWord q)) := by
        by_contra h
        exact hq (mem_pathOverlaps.mpr h)
      have h := ((commute_finitePauliMatrix_of_disjoint hd).smul_left ((v l-u l:ℝ):ℂ)).smul_right
        ((u q:ℝ):ℂ)
      rw [show X q*Y l=Y l*X q from h.eq.symm,sub_self,norm_zero]
  apply (sum_le_sum fun q _ => hterm q).trans_eq
  rw [sum_ite_mem,univ_inter,localMass,mul_sum,mul_sum]

/-- The chain conjugated by the Pauli word Q. -/
def flipShell (Q : Fin (n+2) → Option (Fin 3)) (u : PathShell n) : PathShell n :=
  WithLp.toLp 2 (flipCoupling Q fun l => u l)

theorem flipShell_apply (Q : Fin (n+2) → Option (Fin 3)) (u : PathShell n) (l : PathLabel n) :
    flipShell Q u l=flipSign Q l*u l := rfl

theorem conj_shell (Q : Fin (n+2) → Option (Fin 3)) (u : PathShell n) :
    finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q) =
      pathHamiltonian (flipShell Q u) := by
  rw [(finitePauliMatrix_isHermitian Q).isSelfAdjoint.star_eq]
  exact conj_pathHamiltonian Q fun l => u l

theorem flipSign_eq (Q : Fin (n+2) → Option (Fin 3)) (l : PathLabel n) :
    flipSign Q l=1 ∨ flipSign Q l= -1 := by
  unfold flipSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An onsite term transverse to the letter of Q at its site is reversed. -/
theorem flipSign_onsite (Q : Fin (n+2) → Option (Fin 3)) (s : Fin (n+2)) (j : Fin 3)
    (hQ : Q s ≠ none) (hj : Q s ≠ some j) : flipSign Q (.inl (s,j))= -1 := by
  have he : finitePauliConjugationSign Q (onsiteWord s j)= -1 := by
    unfold finitePauliConjugationSign
    rw [prod_eq_single s]
    · simp [onsiteWord,boolPauliConjugationSign,hQ,hj]
    · intro i _ hi
      simp [onsiteWord,hi,boolPauliConjugationSign]
    · simp
  norm_num [flipSign,pathWord,he]

private theorem mem_incident {v : Fin (n+2)} {l : PathLabel n} (h : pathIncident v l) :
    l ∈ pathIncidentLabels v := by
  classical
  unfold pathIncidentLabels
  exact mem_filter.mpr ⟨mem_univ _,h⟩

/-- A term reversed by Q meets the support of Q. -/
theorem mem_incident_of_flipSign (Q : Fin (n+2) → Option (Fin 3)) (l : PathLabel n)
    (h : flipSign Q l ≠ 1) : l ∈ (labelSupport Q).biUnion pathIncidentLabels := by
  classical
  by_contra hno
  apply h
  have hone : finitePauliConjugationSign Q (pathWord l)=1 := by
    unfold finitePauliConjugationSign
    refine prod_eq_one fun s _ => ?_
    unfold boolPauliConjugationSign
    by_cases hs : Q s=none
    · rw [if_pos (Or.inl hs)]
    · have hw : pathWord l s=none := by
        apply pathWord_none_of_not_incidentSite
        intro hinc
        exact hno (mem_biUnion.mpr ⟨s,mem_labelSupport.mpr hs,mem_incident hinc⟩)
      rw [if_pos (Or.inr (Or.inl hw))]
  unfold flipSign
  rw [if_pos hone]

/-- The coupling change under Q, weighted with local masses, is linear in
the support of Q. -/
theorem sum_flip_localMass_le (Q : Fin (n+2) → Option (Fin 3)) (u : PathShell n) {β : ℝ}
    (hβ : ∀ l, (u l)^2 ≤ β) :
    ∑ l, |flipShell Q u l-u l| * localMass u l ≤ 1764*β*(labelSupport Q).card := by
  classical
  let O := (labelSupport Q).biUnion pathIncidentLabels
  have hβ0 : 0 ≤ β := (sq_nonneg _).trans (hβ (.inl (0,0)))
  have hpair (l q : PathLabel n) : |u l| * |u q| ≤ β := by
    nlinarith only [hβ l,hβ q,sq_nonneg (|u l|-|u q|),sq_abs (u l),sq_abs (u q)]
  have hmass (l : PathLabel n) : |u l| * localMass u l ≤ 42*β := by
    rw [localMass,mul_sum]
    apply (sum_le_sum fun q _ => hpair l q).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pathOverlaps_card_le l) hβ0
  have hterm (l : PathLabel n) :
      |flipShell Q u l-u l| * localMass u l ≤ if l ∈ O then 84*β else 0 := by
    rw [flipShell_apply]
    rcases flipSign_eq Q l with h|h
    · rw [h,one_mul,sub_self,abs_zero,zero_mul]
      split_ifs
      · exact mul_nonneg (by norm_num) hβ0
      · exact le_rfl
    · have hl : l ∈ O := mem_incident_of_flipSign Q l (by rw [h]; norm_num)
      rw [if_pos hl,h,show -1*u l-u l= -(2*u l) by ring,abs_neg,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [hmass l]
  apply (sum_le_sum fun l _ => hterm l).trans
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  have hcard : (O.card:ℝ) ≤ 21*((labelSupport Q).card:ℝ) := by
    exact_mod_cast pathIncident_union_card (labelSupport Q)
  nlinarith only [mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num : (0:ℝ) ≤ 84) hβ0)]

section Rotation
variable (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) {β f : ℝ}

/-- The energy rotation inequality for the chain conjugated by Q bounds the
field transverse to the letters of Q by the support of Q. -/
theorem transverse_of_rotation_local (S : Finset (Fin (n+2))) (j : Fin (n+2) → Fin 3)
    (ha : ∀ s ∈ S, Q s ≠ none ∧ Q s ≠ some (j s)) (hβ : ∀ l, (u l)^2 ≤ β) (hf : 0 ≤ f)
    (h : 4*f*‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖^2 ≤
      π^2*‖pathHamiltonian u*pathHamiltonian (flipShell Q u)-
        pathHamiltonian (flipShell Q u)*pathHamiltonian u‖) :
    2*f*(∑ s ∈ S, |u (.inl (s,j s))|)^2 ≤ 441*π^2*β*(labelSupport Q).card := by
  have hc := (norm_commutator_le_localMass u (flipShell Q u)).trans
    (mul_le_mul_of_nonneg_left (sum_flip_localMass_le Q u hβ) zero_le_two)
  have hfield := signed_onsite_sum_le_pathHamiltonian_dist u (flipShell Q u) j
  have he (s) (hs : s ∈ S) :
      |u (.inl (s,j s))-flipShell Q u (.inl (s,j s))|=2*|u (.inl (s,j s))| := by
    rw [flipShell_apply,flipSign_onsite Q s (j s) (ha s hs).1 (ha s hs).2,neg_one_mul,
      sub_neg_eq_add,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : 2*(∑ s ∈ S, |u (.inl (s,j s))|) ≤
      ‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖ := by
    rw [mul_sum]
    exact (sum_congr rfl fun s hs => (he s hs).symm).le.trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans hfield)
  have hm : 0 ≤ ∑ s ∈ S, |u (.inl (s,j s))| := sum_nonneg fun _ _ => abs_nonneg _
  have hsq := pow_le_pow_left₀ (mul_nonneg zero_le_two hm) hl 2
  have hsmall := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hf)
  have hright := (hsmall.trans h).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg π))
  linarith only [hright]

open Classical in
/-- Active sites of Q with a field of size at least r transverse to the letter. -/
def strongSites (r : ℝ) : Finset (Fin (n+2)) :=
  univ.filter fun s => ∃ j : Fin 3, Q s ≠ none ∧ Q s ≠ some j ∧ r ≤ |u (.inl (s,j))|

open Classical in
/-- Sites where two of the three field components are below r. -/
def weakSites (r : ℝ) : Finset (Fin (n+2)) :=
  univ.filter fun s => ∃ q : Fin 3, ∀ j : Fin 3, j ≠ q → |u (.inl (s,j))| < r

/-- An active site is strong for its letter or weak. -/
theorem support_subset (r : ℝ) : labelSupport Q ⊆ strongSites u Q r ∪ weakSites u r := by
  classical
  intro s hs
  have hQ := mem_labelSupport.mp hs
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hQ
  by_cases hstrong : ∃ j : Fin 3, j ≠ q ∧ r ≤ |u (.inl (s,j))|
  · obtain ⟨j,hj,hr⟩ := hstrong
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,j,hQ,?_,hr⟩)
    rw [hq]
    exact fun h => hj (Option.some.inj h).symm
  · push Not at hstrong
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,q,fun j hj => hstrong j hj⟩)

/-- The number of strong active sites is of order (support)^(1/2)/r. -/
theorem strong_of_rotation (hβ : ∀ l, (u l)^2 ≤ β) (hf : 0 ≤ f)
    (h : 4*f*‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖^2 ≤
      π^2*‖pathHamiltonian u*pathHamiltonian (flipShell Q u)-
        pathHamiltonian (flipShell Q u)*pathHamiltonian u‖) {r : ℝ} (hr : 0 ≤ r) :
    2*f*(r*(strongSites u Q r).card)^2 ≤ 441*π^2*β*(labelSupport Q).card := by
  classical
  let j (s : Fin (n+2)) : Fin 3 :=
    if hs : ∃ j : Fin 3, Q s ≠ none ∧ Q s ≠ some j ∧ r ≤ |u (.inl (s,j))| then hs.choose else 0
  have hj (s) (hs : s ∈ strongSites u Q r) :
      Q s ≠ none ∧ Q s ≠ some (j s) ∧ r ≤ |u (.inl (s,j s))| := by
    have hex := (mem_filter.mp hs).2
    simp only [j,dif_pos hex]
    exact hex.choose_spec
  have hmain := transverse_of_rotation_local u Q (strongSites u Q r) j
    (fun s hs => ⟨(hj s hs).1,(hj s hs).2.1⟩) hβ hf h
  have hsum : r*(strongSites u Q r).card ≤ ∑ s ∈ strongSites u Q r, |u (.inl (s,j s))| := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun s hs => (hj s hs).2.2
  have hsq := pow_le_pow_left₀ (mul_nonneg hr (Nat.cast_nonneg _)) hsum 2
  exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg zero_le_two hf)).trans hmain

/-- The support of Q exceeds twice the number of weak sites by at most a
term of order β/(f r²). -/
theorem support_of_rotation (hβ : ∀ l, (u l)^2 ≤ β) (hf : 0 ≤ f)
    (h : 4*f*‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖^2 ≤
      π^2*‖pathHamiltonian u*pathHamiltonian (flipShell Q u)-
        pathHamiltonian (flipShell Q u)*pathHamiltonian u‖) {r : ℝ} (hr : 0 ≤ r) :
    2*f*r^2*((labelSupport Q).card-2*(weakSites u r).card) ≤ 882*π^2*β := by
  classical
  have hs := strong_of_rotation u Q hβ hf h hr
  have hcard : ((labelSupport Q).card:ℝ) ≤ (strongSites u Q r).card+(weakSites u r).card := by
    exact_mod_cast (card_le_card (support_subset u Q r)).trans (card_union_le _ _)
  have hβ0 : 0 ≤ β := (sq_nonneg _).trans (hβ (.inl (0,0)))
  have hE : 0 ≤ 441*π^2*β := mul_nonneg (by positivity) hβ0
  have hc : 0 ≤ 2*f*r^2 := mul_nonneg (mul_nonneg zero_le_two hf) (sq_nonneg r)
  generalize ((labelSupport Q).card:ℝ)=a at hs hcard ⊢
  have hσ0 : (0:ℝ) ≤ (strongSites u Q r).card := Nat.cast_nonneg _
  have hW0 : (0:ℝ) ≤ (weakSites u r).card := Nat.cast_nonneg _
  generalize ((strongSites u Q r).card:ℝ)=σ at hs hcard hσ0
  generalize ((weakSites u r).card:ℝ)=W at hcard hW0 ⊢
  by_cases hsmall : a ≤ 2*W
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith only [hsmall])).trans
      (by linarith only [hE])
  · have ha : 0 < a := by linarith only [hsmall,hW0]
    have hhalf : a/2 ≤ σ := by linarith only [hsmall,hcard]
    have h1 := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hc hσ0)
    have h2 : 2*f*r^2*σ*a ≤ 2*(441*π^2*β)*a := by nlinarith only [h1,hs]
    have h3 : 2*f*r^2*σ ≤ 2*(441*π^2*β) := le_of_mul_le_mul_right h2 ha
    have h4 := mul_le_mul_of_nonneg_left (by linarith only [hcard,hW0] : a-2*W ≤ σ) hc
    linarith only [h3,h4]
end Rotation

/-- A fit of the evolution by a Pauli word within 1-δ at one date gives
the energy rotation inequality with factor δ. -/
theorem rotation_of_fit (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) (t : ℝ) (z : ℂ)
    (hz : ‖z‖=1) {δ : ℝ}
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖ ≤ 1-δ) :
    4*δ*‖pathHamiltonian u-pathHamiltonian (flipShell Q u)‖^2 ≤
      π^2*‖pathHamiltonian u*pathHamiltonian (flipShell Q u)-
        pathHamiltonian (flipShell Q u)*pathHamiltonian u‖ := by
  have h : 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖)*
      ‖pathHamiltonian u-finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q)‖^2 ≤
      π^2*‖pathHamiltonian u*(finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q))-
        finitePauliMatrix Q*pathHamiltonian u*star (finitePauliMatrix Q)*pathHamiltonian u‖ :=
    physical_energy_rotation ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      ⟨finitePauliMatrix Q,finitePauliMatrix_mem_unitary Q⟩ t z hz
  rw [conj_shell] at h
  exact (mul_le_mul_of_nonneg_right (by linarith only [hfit]) (sq_nonneg _)).trans h

/-- At every date, a Pauli word within 1-δ of the orbit reverses a total
transverse field of order (β·support/δ)^(1/2), β the largest squared coupling. -/
theorem pauli_transverse_local (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) (t : ℝ) (z : ℂ)
    (hz : ‖z‖=1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖ ≤ 1-δ)
    (S : Finset (Fin (n+2))) (j : Fin (n+2) → Fin 3)
    (ha : ∀ s ∈ S, Q s ≠ none ∧ Q s ≠ some (j s)) {β : ℝ} (hβ : ∀ l, (u l)^2 ≤ β) :
    2*δ*(∑ s ∈ S, |u (.inl (s,j s))|)^2 ≤ 441*π^2*β*(labelSupport Q).card :=
  transverse_of_rotation_local u Q S j ha hβ hδ (rotation_of_fit u Q t z hz hfit)

/-- At every date, the support of a Pauli word within 1-δ of the orbit is
at most twice the number of weak sites plus 441π²β/(δr²). -/
theorem pauli_support_le (u : PathShell n) (Q : Fin (n+2) → Option (Fin 3)) (t : ℝ) (z : ℂ)
    (hz : ‖z‖=1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖ ≤ 1-δ)
    {β : ℝ} (hβ : ∀ l, (u l)^2 ≤ β) {r : ℝ} (hr : 0 ≤ r) :
    2*δ*r^2*((labelSupport Q).card-2*(weakSites u r).card) ≤ 882*π^2*β :=
  support_of_rotation u Q hβ hδ (rotation_of_fit u Q t z hz hfit) hr

/-- On one Gaussian draw the squared couplings of a long prefix are at most
4 log(BK); every word, date, phase and transverse selection obeys the
bound with this β. -/
theorem gaussian_pauli_transverse_local :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      (∀ l, (u l)^2 ≤ 4*log (B*((n+2:ℕ):ℝ))) ∧
      ∀ Q : Fin (n+2) → Option (Fin 3), ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ, 0 ≤ δ →
        ‖unitaryEvolution (pathHamiltonian u) t-z • finitePauliMatrix Q‖ ≤ 1-δ →
        (∀ S : Finset (Fin (n+2)), ∀ j : Fin (n+2) → Fin 3,
          (∀ s ∈ S, Q s ≠ none ∧ Q s ≠ some (j s)) →
          δ*(∑ s ∈ S, |u (.inl (s,j s))|)^2 ≤
            882*π^2*log (B*((n+2:ℕ):ℝ))*(labelSupport Q).card) ∧
        ∀ r : ℝ, 0 ≤ r →
          δ*r^2*((labelSupport Q).card-2*(weakSites u r).card) ≤
            1764*π^2*log (B*((n+2:ℕ):ℝ)) := by
  obtain ⟨B,hB,hω⟩ := FirstAscent.gaussian_subset_mass
  refine ⟨B,hB,?_⟩
  filter_upwards [hω] with ω hh
  filter_upwards [hh] with n hn
  intro u
  have hβ (l : PathLabel n) : (u l)^2 ≤ 4*log (B*((n+2:ℕ):ℝ)) := by
    have h := hn {l} (singleton_nonempty l)
    simpa only [sum_singleton,card_singleton,Nat.cast_one,one_pow,mul_one,div_one,sq_abs] using h
  refine ⟨hβ,fun Q t z hz δ hδ hfit => ⟨fun S j ha => ?_,fun r hr => ?_⟩⟩
  · linarith only [pauli_transverse_local u Q t z hz hδ hfit S j ha hβ]
  · linarith only [pauli_support_le u Q t z hz hδ hfit hβ hr]

#print axioms pauli_support_le
#print axioms gaussian_pauli_transverse_local
end
end GaloisForLFunctions.HTGeometry.SparseWords
