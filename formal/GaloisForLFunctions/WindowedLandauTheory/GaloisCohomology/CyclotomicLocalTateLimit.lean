import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclotomicDecompositionCompletion
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.ContinuousCohomologyGroupTransport
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.FiniteZModModuleDual
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicH2FiniteReduction
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclotomicFiniteLevelCohomology
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ContinuousRepresentationEvaluation


/-! The local finite-level pairings give the length equality for
integral second cohomology and the invariants of the opposite twist. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology

namespace GlobalTheory.TateLimit

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime]

local instance (r : ℕ) : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

local instance (r : ℕ) : Finite (TDual (ZMod (l ^ r)) (ZMod (l ^ r))) := DFunLike.finite _

theorem finite_cohomology_and_card_H2_eq_card_H0_dual (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (hv : ((l : ℕ) : 𝓞 F) ∈ v.asIdeal)
    (hA : IsPlaceOver A v) (r : ℕ) (hr : 0 < r) (M : Type) [AddCommGroup M]
    [Module (ZMod (l ^ r)) M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    (ρ : Representation (ZMod (l ^ r)) (Dec (F := F) A) M) (hρ : ContAction ρ)
    (τ : Representation (ZMod (l ^ r)) (Dec (F := F) A) (TDual (ZMod (l ^ r)) M))
    (hτ : ∀ g φ m, τ g φ m = (cycMod F Ω l r g : ZMod (l ^ r)) * φ (ρ g⁻¹ m)) :
    Finite (H1 ρ) ∧ Finite (H2 ρ) ∧ Subsingleton (Hn ρ 3) ∧ Nat.card (H2 ρ) = Nat.card (H0 τ) := by
  obtain ⟨K, hK, e, he, he', hc⟩ := GlobalTheory.DecLocal.exists_mulEquiv_cyc F Ω l v A hv hA
  let ρK : Representation (ZMod (l ^ r)) (GK l K) M := ρ.comp e.symm.toMonoidHom
  have hρK : ContAction ρK := hρ.comp' he'
  obtain ⟨-, f1, f2, f3⟩ := hF l K hK r M ρK hr hρK
  obtain ⟨⟨j⟩, -, -, -, hb⟩ := hT l K hK r M ρK hr hρK
  obtain ⟨⟨e1⟩, ⟨e2⟩, e3⟩ := GlobalTheory.contCohomology_transport_mulEquiv _ _ _ M e he he' ρK ρ fun g m => by simp [ρK]
  refine ⟨Finite.of_equiv _ e1, Finite.of_equiv _ e2, e3 (f3 3 le_rfl), ?_⟩
  have hfin : Finite (TDual (ZMod (l ^ r)) M) := DFunLike.finite _
  have hH : H0 τ = H0 ((twDual (cycK l K r) ρK).comp (MonoidHom.id _)) := by
    have key : ∀ g φ, τ g φ = twDual (cycK l K r) ρK (e g) φ := fun g φ => TDual.ext fun m => by
      rw [hτ, twDual_apply, hc]
      simp [ρK]
    ext φ
    change (∀ g, τ g φ = φ) ↔ ∀ g, twDual (cycK l K r) ρK g φ = φ
    refine ⟨fun h g => ?_, fun h g => (key g φ).trans (h (e g))⟩
    obtain ⟨g, rfl⟩ := e.surjective g
    exact (key g φ).symm.trans (h g)
  let E : H2 ρK ≃ Module.Dual (ZMod (l ^ r)) (H0 ((twDual (cycK l K r) ρK).comp (MonoidHom.id _))) :=
    (Equiv.ofBijective _ hb).trans (LinearEquiv.congrRight j).toEquiv
  rw [← Nat.card_congr e2, Nat.card_congr E, GlobalTheory.ZModDual.card_dual_eq, hH]

theorem local_zr (hF : LocalFinitenessK) (hT : LocalTateDualityK) (D : LData F Ω l) (n : ℤ)
    (v : D.S) (r : ℕ) (hr : 0 < r) :
    Finite (H1 ((zr D n r).comp (locFam D.S D.A v))) ∧
    Finite (H2 ((zr D n r).comp (locFam D.S D.A v))) ∧
    Subsingleton (Hn ((zr D n r).comp (locFam D.S D.A v)) 3) ∧
    Nat.card (H2 ((zr D n r).comp (locFam D.S D.A v))) =
      Nat.card (H0 ((zd D n r).comp (locFam D.S D.A v))) :=
  finite_cohomology_and_card_H2_eq_card_H0_dual hF hT v.1 (D.A v) ((mem_above D v.1).1 v.2) (D.hA v) r hr _ _
    ((contAction_zr D n r).comp' (continuous_locFam D.S D.A v)) _ fun g φ m => by
      change ((redChar D.chi r (locFam D.S D.A v g) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * _ = _
      rw [redChar_coe, chi_loc, ← map_inv]
      rfl

abbrev redLoc (D : LData F Ω l) (n : ℤ) (v : D.S) (r : ℕ) :=
  reduceH2ModPrimePow ((zlTw D n).comp (locFam D.S D.A v)) r ((zr D n r).comp (locFam D.S D.A v))
    fun g x => red_zlTw D n r (locFam D.S D.A v g) x

theorem local_lim (hF : LocalFinitenessK) (hT : LocalTateDualityK) (D : LData F Ω l) (n : ℤ)
    (v : D.S) : Module.Finite ℤ_[l] (H2 ((zlTw D n).comp (locFam D.S D.A v))) ∧
      ∀ r, Function.Surjective (redLoc D n v r) ∧
        ∀ x, redLoc D n v r x = 0 ↔ ∃ y, (l : ℤ_[l]) ^ r • y = x := by
  have hc : ContAction ((zlTw D n).comp (locFam D.S D.A v)) :=
    (contAction_zlTw D n).comp_monoidHom (continuous_locFam D.S D.A v)
  exact ⟨finite_h2_padic_representation _ hc (fun r => (zr D n r).comp (locFam D.S D.A v))
      (fun r g x => red_zlTw D n r _ x) (fun r hr => (local_zr hF hT D n v r hr).1)
      (local_zr hF hT D n v 1 one_pos).2.1 (local_zr hF hT D n v 1 one_pos).2.2.1,
    fun r => ⟨reduction_h2_surjective _ hc (fun r => (zr D n r).comp (locFam D.S D.A v))
      (fun r g x => red_zlTw D n r _ x) (local_zr hF hT D n v 1 one_pos).2.2.1 r,
      reduction_h2_eq_zero_iff _ hc r _ _⟩⟩

theorem local_tate_duality_h2_limit (hF : LocalFinitenessK) (hT : LocalTateDualityK) (D : LData F Ω l) (e : ℤ) :
    TateLocalDualityH2AtPlaces D e := by
  intro v
  obtain ⟨hfg, h⟩ := local_lim hF hT D (e + 1) v
  choose ι h1 h2 h3 using exists_iota D.chi e
  exact length_eq_length_invariants_of_torsion_levels _ (GlobalTheory.qz_torsion_zmod_embedding l).1 _ (fun r => (zd D (e + 1) r).comp (locFam D.S D.A v)) ι
    h1 h2 (fun r g n => h3 r _ n) fun r hr =>
      (card_quot_lpow r _ (h r).1 (h r).2).trans (local_zr hF hT D (e + 1) v r hr).2.2.2

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.local_tate_duality_h2_limit
