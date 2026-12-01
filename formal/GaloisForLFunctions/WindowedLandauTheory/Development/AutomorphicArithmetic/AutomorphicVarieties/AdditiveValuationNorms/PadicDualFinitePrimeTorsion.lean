import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicDualSeparates

/-! When the p-adic dual is finitely generated, evaluation on its
generators embeds prime torsion into a finite product of residue modules. -/

open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Kum UpperTheory.V.Tower

theorem UpperTheory.V.PropA.torsFin :
    ∀ (l : ℕ) [Fact l.Prime] (D : Type) [AddCommGroup D] [Module ℤ_[l] D], Module.Finite ℤ_[l] (D →ₗ[ℤ_[l]] QZ l) →
      {φ : D | (l : ℤ_[l]) • φ = 0}.Finite := by
  intro l _ D _ _ hfin
  have hl : l.Prime := Fact.out
  obtain ⟨ι, hιinj, hιrange, -⟩ := zmodToQZ l 1
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  set Q : Set (QZ l) := {q | (l : ℤ_[l]) • q = 0} with hQ
  have hQfin : Q.Finite := by
    have : Q = Set.range ι := by
      ext q
      rw [hιrange q, pow_one]
      rfl
    rw [this]
    exact Set.finite_range ι
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hsep (x : D) (hx : ∀ f ∈ s, f x = 0) : x = 0 := by
    by_contra h
    obtain ⟨f, hf⟩ := qzSep l D x h
    have hl : LinearMap.applyₗ (R := ℤ_[l]) (M₂ := QZ l) x = 0 :=
      LinearMap.ext_on hs (fun f hf => by simpa using hx f hf)
    exact hf (by simpa using LinearMap.congr_fun hl f)
  let f : D → (s → QZ l) := fun φ g => (g : D →ₗ[ℤ_[l]] QZ l) φ
  have hpi : (Set.pi Set.univ (fun _ : s => Q)).Finite := Set.Finite.pi (fun _ => hQfin)
  apply Set.Finite.of_finite_image (f := f) _ _
  · apply hpi.subset
    rintro _ ⟨φ, hφ, rfl⟩ g _
    show (l : ℤ_[l]) • (g : D →ₗ[ℤ_[l]] QZ l) φ = 0
    rw [← map_smul, show (l : ℤ_[l]) • φ = 0 from hφ, map_zero]
  · intro φ _ ψ _ hfe
    have := hsep (φ - ψ) (fun g hg => by
      have := congr_fun hfe ⟨g, hg⟩
      simp only [f] at this
      rw [map_sub, this, sub_self])
    exact sub_eq_zero.mp this

#print axioms UpperTheory.V.PropA.torsFin
