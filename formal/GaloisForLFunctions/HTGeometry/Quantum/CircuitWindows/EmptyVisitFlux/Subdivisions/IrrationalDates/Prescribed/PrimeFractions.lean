import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.Prescribed.Readings
import GaloisForLFunctions.HTGeometry.PolynomialPhaseAperture

/-! # Explicit independent observations strictly inside a scalar return -/
open Filter Topology MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open SharpOccupation
noncomputable section

/-- Each fixed irrational dilation has the exact orbit gate-count distribution
on almost every Gaussian draw, even if the dilation was chosen in advance. -/
theorem gaussian_prescribed_irrational_fraction (α : ℝ) (hα : Irrational α) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k s : ℕ, ∀ ε : ℝ, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∃ p : ℝ, (∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) ∧
        ∀ η∈Ioo (0:ℝ) (Real.sqrt 2), ∀ o : ℝ, let F := entryDates E (physicalArc η)
          Tendsto (fun T : ℝ => (((F T).filter (fun t => o+α*t∈visitSet H s ε)).card:ℝ)/(F T).card)
            atTop (𝓝 p) := by
  classical
  let v (_ : Unit) := α
  have hi : RationallyIndependentFrequency (withUnitSpeed v) := by
    intro m hm
    have he : (m none:ℝ)+(m (some ()):ℝ)*α=0 := by
      simpa [finiteTorusCharacterDetuning,Fintype.sum_option,withUnitSpeed,v,add_comm] using hm
    have hb : m (some ())=0 := by
      by_contra hn
      apply hα.ne_rational (-m none) (m (some ()))
      rw [Int.cast_neg,eq_div_iff (Int.cast_ne_zero.mpr hn),mul_comm α]
      linarith only [he]
    have ha : m none=0 := by exact_mod_cast (by simpa only [hb,Int.cast_zero,zero_mul,add_zero] using he : (m none:ℝ)=0)
    funext j
    cases j with
    | none => exact ha
    | some j => cases j; exact hb
  filter_upwards [gaussian_prescribed_entry_patterns v hi] with ω hw k s ε
  intro K H E
  obtain ⟨p,hp,hr⟩ := hw k s ε
  refine ⟨p,hp,?_⟩
  intro η hη o F
  simpa [v,F,H,E,K] using hr η hη (fun _ => o) (fun _ => true)

abbrev SmallerPrime (q : Nat.Primes) := {p : Nat.Primes // (p:ℕ)<(q:ℕ)}

/-- The logarithmic fraction for p<q lies strictly between zero and one. -/
def primeFraction (q : Nat.Primes) (p : SmallerPrime q) : ℝ := Real.log (p.val:ℕ)/Real.log (q:ℕ)

theorem primeFraction_mem (q : Nat.Primes) (p : SmallerPrime q) : primeFraction q p∈Ioo (0:ℝ) 1 := by
  have hq : 0<Real.log (q:ℕ) := Real.log_pos (by exact_mod_cast q.property.one_lt)
  have hp : 0<Real.log (p.val:ℕ) := Real.log_pos (by exact_mod_cast p.val.property.one_lt)
  exact ⟨div_pos hp hq,(div_lt_one hq).mpr (Real.log_lt_log (by exact_mod_cast p.val.property.pos)
    (by exact_mod_cast p.property))⟩

private theorem rank_ratios (q : Nat.Primes) (S : Finset (SmallerPrime q)) :
    RationallyIndependentFrequency (withUnitSpeed (fun j : S => primeFraction q j.val)) := by
  classical
  let P : Option S→Nat.Primes
    | none => q
    | some j => j.val.val
  have hi : Function.Injective P := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact ((ne_of_lt j.val.property) (congrArg Subtype.val he).symm).elim
    | some i =>
      cases j with
      | none => exact ((ne_of_lt i.val.property) (congrArg Subtype.val he)).elim
      | some j => exact congrArg some (Subtype.ext (Subtype.ext he))
  have hr : RationallyIndependentFrequency (fun j => Real.log (P j:ℕ)) :=
    rationallyIndependentFrequency_of_linearIndependent_int
      (GaloisForLFunctions.logPrime_linearIndependent_int.comp P hi)
  have hq : Real.log (q:ℕ)≠0 := (Real.log_pos (by exact_mod_cast q.property.one_lt)).ne'
  have he (j : Option S) : withUnitSpeed (fun j : S => primeFraction q j.val) j*Real.log (q:ℕ)=
      Real.log (P j:ℕ) := by
    cases j with
    | none => simp [P,withUnitSpeed]
    | some j => exact div_mul_cancel₀ _ hq
  intro m hm
  apply hr m
  calc
    _ = finiteTorusCharacterDetuning m (withUnitSpeed (fun j : S => primeFraction q j.val))*Real.log (q:ℕ) := by
      simp only [finiteTorusCharacterDetuning,Finset.sum_mul,mul_assoc,he]
    _ = 0 := by rw [hm,zero_mul]

/-- Every finite set of strictly interior prime-log fractions gives
independent circuit tests over distinct positive scalar entries, on one
frozen draw simultaneously for all prime denominators and prefixes. -/
theorem gaussian_prime_fraction_entry_patterns :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (q : Nat.Primes) (S : Finset (SmallerPrime q)),
      ∀ k s : ℕ, ∀ ε : ℝ, let K := k+3
        let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
          isSelfAdjoint_pathHamiltonian _⟩
        let E := fun l => -H.2.isHermitian.eigenvalues l
        ∃ p : ℝ, (∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) ∧
          ∀ η∈Ioo (0:ℝ) (Real.sqrt 2), ∀ (o : S→ℝ) (bits : S→Bool),
            let F := entryDates E (physicalArc η)
            Tendsto (fun T : ℝ => (((F T).filter (fun t => ∀ j : S,
              (o j+primeFraction q j.val*t∈visitSet H s ε ↔ bits j=true))).card:ℝ)/(F T).card) atTop
              (𝓝 (∏ j, if bits j then p else 1-p)) := by
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro S
  exact gaussian_prescribed_entry_patterns _ (rank_ratios q S)

#print axioms gaussian_prescribed_irrational_fraction
#print axioms gaussian_prime_fraction_entry_patterns
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
