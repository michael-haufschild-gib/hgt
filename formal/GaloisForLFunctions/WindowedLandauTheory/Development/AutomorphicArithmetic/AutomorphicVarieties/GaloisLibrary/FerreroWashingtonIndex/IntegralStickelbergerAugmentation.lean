import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.TwistedStickelbergerNonvanishing
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicPrincipalUnitProjection
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CharacterAugmentationIdeal
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.IntegralGroupAlgebraRelations
import Mathlib.FieldTheory.AlgebraicClosure

/-! A uniform power of the principal-unit augmentation lies in the integral Stickelberger ideal. -/

open UpperTheory.V.FW

private theorem toK_of (k G : Type) [CommRing k] [Monoid G] (g : G) :
    toK k G (MonoidAlgebra.of ℤ G g) = MonoidAlgebra.of k G g := by
  simp [toK]

private theorem memZ_of_field
    (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l] [IsAlgClosed k]
    (f c : ℕ) (hf : f.Coprime l) (hc : Odd c) (hc1 : 1 < c) (hcf : c.Coprime (f * l)) :
    ∃ N n₀ : ℕ, 2 ≤ n₀ ∧ ∀ (n : ℕ) [NeZero (f * l ^ n)], n₀ ≤ n →
      ∃ γ : (ZMod (f * l ^ n))ˣ, (γ : ZMod (f * l ^ n)) = 1 + f * l ^ ee l ∧
        (Subgroup.zpowers γ).index = Nat.totient (f * l ^ ee l) ∧
        (MonoidAlgebra.of ℤ _ γ - 1) ^ N ∈ Ideal.span
          {thetaH (f * l ^ n) c, 1 + MonoidAlgebra.of ℤ _ (-1 : (ZMod (f * l ^ n))ˣ),
            (l : MonoidAlgebra ℤ (ZMod (f * l ^ n))ˣ)} := by
  have hp : l.Prime := Fact.out
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hf
    exact hp.one_lt.ne' hf
  have ht : Nat.totient (f * l ^ ee l) ≠ 0 :=
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (mul_ne_zero hf0 (pow_ne_zero _ hp.ne_zero)))).ne'
  obtain ⟨a, m, hm, ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht l hp.one_lt.ne'
  have hml : m.Coprime l := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
  obtain ⟨n₀, h2, hnv⟩ := nonvan l f c hf hc hc1 hcf
  refine ⟨l ^ n₀ * l ^ a, n₀, h2, ?_⟩
  intro n _ hn
  have h : l ^ n₀ ∣ f * l ^ n := Dvd.dvd.mul_left (pow_dvd_pow l hn) f
  obtain ⟨γ, p, hγ, hγ1, hidx, hpz, hpow, hpJ, hπ⟩ := struct l f n hf (h2.trans hn)
  obtain ⟨hπ1, hπ2⟩ := hπ n₀ h hn
  refine ⟨γ, hγ, hidx, ?_⟩
  let G := (ZMod (f * l ^ n))ˣ
  letI : CommGroup G := inferInstanceAs (CommGroup (ZMod (f * l ^ n))ˣ)
  letI : Finite G := inferInstanceAs (Finite (ZMod (f * l ^ n))ˣ)
  let γ₀ : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G γ
  let j₀ : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G (-1)
  let θ := thetaH (f * l ^ n) c
  change (γ₀ - 1) ^ (l ^ n₀ * l ^ a) ∈ Ideal.span {θ, 1 + j₀, (l : MonoidAlgebra ℤ G)}
  refine descZ l k G _ _ _ ?_
  let Q := QQ l n₀
  letI : CommGroup Q := inferInstanceAs (CommGroup (QQ l n₀))
  let π : G →* Q := piQ l n₀ h
  have horder (g : G) : (g * (p g)⁻¹) ^ (l ^ a * m) = 1 :=
    (congrArg (fun j : ℕ => (g * (p g)⁻¹) ^ j = 1) ham) ▸ hpow g
  have hproj (g : G) : π (p g) = π g := hπ1 g
  have hgamma : π γ ^ l ^ n₀ = 1 := hπ2
  have hodd (χ : G →* kˣ) (hχ : χ (-1) = -1) :
      tw (Q := Q) χ π (toK k G θ) ≠ 0 :=
    hnv n h hn k χ hχ
  have key : (MonoidAlgebra.of k G γ - 1) ^ (l ^ n₀ * l ^ a) ∈
      Ideal.span {toK k G θ, 1 + MonoidAlgebra.of k G (-1)} := by
    refine @algK l ‹Fact l.Prime› a m n n₀ k G Q ‹Field k› ‹CharP k l› ‹IsAlgClosed k›
      ‹CommGroup G› ‹Finite G› ‹CommGroup Q› p π γ (-1) (toK k G θ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hml
    · exact hγ1
    · exact hpz
    · exact horder
    · exact hpJ
    · exact hproj
    · exact hgamma
    · exact hodd
  dsimp only [γ₀, j₀]
  simp only [map_pow, map_sub, map_add, map_one, toK_of]
  exact key

theorem UpperTheory.V.FW.memZ
    (l : ℕ) [Fact l.Prime]
    (f c : ℕ) (hf : f.Coprime l) (hc : Odd c) (hc1 : 1 < c) (hcf : c.Coprime (f * l)) :
    ∃ N n₀ : ℕ, 2 ≤ n₀ ∧ ∀ (n : ℕ) [NeZero (f * l ^ n)], n₀ ≤ n →
      ∃ γ : (ZMod (f * l ^ n))ˣ, (γ : ZMod (f * l ^ n)) = 1 + f * l ^ ee l ∧
        (Subgroup.zpowers γ).index = Nat.totient (f * l ^ ee l) ∧
        (MonoidAlgebra.of ℤ _ γ - 1) ^ N ∈ Ideal.span
          {thetaH (f * l ^ n) c, 1 + MonoidAlgebra.of ℤ _ (-1 : (ZMod (f * l ^ n))ˣ),
            (l : MonoidAlgebra ℤ (ZMod (f * l ^ n))ˣ)} :=
  memZ_of_field l (AlgebraicClosure (ZMod l)) f c hf hc hc1 hcf

#print axioms UpperTheory.V.FW.memZ
