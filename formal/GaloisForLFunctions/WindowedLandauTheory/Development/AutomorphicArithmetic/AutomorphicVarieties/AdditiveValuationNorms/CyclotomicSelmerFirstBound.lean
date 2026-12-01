import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.CyclotomicSelmerCentres
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicCentreSeparation

/-! Outside at most one weight per p-adic centre, the cyclotomic
Selmer bound on a finite weight interval has logarithmic loss. -/

noncomputable section

open NumberField UpperTheory.V UpperTheory.V.PropA UpperTheory.V.Tower UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Win

def FirstBound (l R c : ℕ) [Fact l.Prime] (F : Type) [Field F] (Z : ℕ) (Exc : Finset ℕ) : Prop :=
  Exc.card ≤ R ∧ ∀ e : ℕ, 1 ≤ e → e ≤ Z → e ∉ Exc →
    ∀ (m : ℕ) (E : Type) [Field E] [NumberField E] [Algebra F E], IsLayer l m F E →
      shaInv E l e ≤ ((R * (max m (jZero l R) + c + Nat.log l Z) : ℕ) : ℕ∞)

theorem exists_cyclotomicSelmer_firstBound {F : Type} [Field F] [NumberField F]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {R : ℕ} (hR : GenLE ℤ_[l] (XP l F) R) :
    ∀ Z : ℕ, ∃ Exc, FirstBound l R (cZero l F) F Z Exc := by
  obtain ⟨s, hs⟩ := exists_cyclotomicSelmer_centres l hF hR
  intro Z
  obtain ⟨Exc, hcard, hsep⟩ := padicCentres_finite_exception s Z
  exact ⟨Exc, hcard, fun e he heZ heExc m E _ _ _ hE =>
    hs e m (Nat.log l Z) he (hsep e heZ heExc) E hE⟩

end UpperTheory.V.Win

#print axioms UpperTheory.V.Win.exists_cyclotomicSelmer_firstBound
