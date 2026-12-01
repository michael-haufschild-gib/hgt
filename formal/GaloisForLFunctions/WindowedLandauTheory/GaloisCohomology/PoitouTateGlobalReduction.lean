import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateFiniteDuality
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.CyclotomicLocalTateLimit
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicReductionExactness

/-! Global second cohomology and localization reduce to the finite levels of Poitou–Tate duality. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology
open GlobalTheory.Published GlobalTheory.Published.PoitouTate

namespace GlobalTheory.TateLimit

variable {l : ℕ} [Fact l.Prime]
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

local instance (r : ℕ) : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩

local instance (r : ℕ) : Finite (TDual (ZMod (l ^ r)) (ZMod (l ^ r))) := DFunLike.finite _

theorem finite_of_ker {R X Y : Type} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] [Finite Y] (f : X →ₗ[R] Y) [Finite (LinearMap.ker f)] : Finite X := by
  have : Finite (X ⧸ LinearMap.ker f) := Finite.of_equiv _ f.quotKerEquivRange.toEquiv.symm
  refine Nat.finite_of_card_ne_zero ?_
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

variable (D : LData F Ω l) (e : ℤ)
  (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  (hN : ∀ r, 0 < r → ∃ j, NineTermExact D.S D.A (redChar D.chi r) j (zr D (e + 1) r)
    (contAction_zr D (e + 1) r))
  (hS : ∀ r, 0 < r → ShaDual D.S D.A (redChar D.chi r) (zr D (e + 1) r))
  (h3 : Subsingleton (Hn (zr D (e + 1) 1) 3))

abbrev LocalIntegralH2 := ∀ v : D.S, H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v))

private abbrev LocalFiniteH1 (r : ℕ) :=
  ∀ v : D.S, H1 ((zr D (e + 1) r).comp (locFam D.S D.A v))

abbrev LocalFiniteH2 (r : ℕ) := ∀ v : D.S, H2 ((zr D (e + 1) r).comp (locFam D.S D.A v))

instance : Module ℤ_[l] (LocalIntegralH2 D e) :=
  Pi.module D.S (fun v => H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v))) ℤ_[l]

local instance (r : ℕ) : Module (ZMod (l ^ r)) (LocalFiniteH1 D e r) :=
  Pi.module D.S (fun v => H1 ((zr D (e + 1) r).comp (locFam D.S D.A v))) (ZMod (l ^ r))

local instance (r : ℕ) : Module (ZMod (l ^ r)) (LocalFiniteH2 D e r) :=
  Pi.module D.S (fun v => H2 ((zr D (e + 1) r).comp (locFam D.S D.A v))) (ZMod (l ^ r))

abbrev finiteLocalH2 (r : ℕ) :
    H2 (zr D (e + 1) r) →ₗ[ZMod (l ^ r)] LocalFiniteH2 D e r :=
  loc2 D.S D.A (zr D (e + 1) r)

private abbrev FiniteH2Cokernel (r : ℕ) :=
  Quotient (Submodule.quotientRel (R := ZMod (l ^ r)) (M := LocalFiniteH2 D e r)
    (finiteLocalH2 D e r).range)

abbrev IntegralH2Cokernel := LocalIntegralH2 D e ⧸ LinearMap.range (localH2 D e)

abbrev redGl (r : ℕ) := reduceH2ModPrimePow (zlTw D (e + 1)) r (zr D (e + 1) r) (red_zlTw D (e + 1) r)

include hF hT hS h3 in
theorem global_lim : Module.Finite ℤ_[l] (H2 (zlTw D (e + 1))) ∧
    ∀ r, Function.Surjective (redGl D e r) ∧
      ∀ x, redGl D e r x = 0 ↔ ∃ y, (l : ℤ_[l]) ^ r • y = x := by
  have hc := contAction_zlTw D (e + 1)
  refine ⟨finite_h2_padic_representation _ hc (zr D (e + 1)) (red_zlTw D (e + 1)) (fun r hr => ?_) ?_ h3,
    fun r => ⟨reduction_h2_surjective _ hc (zr D (e + 1)) (red_zlTw D (e + 1)) h3 r,
      reduction_h2_eq_zero_iff _ hc r _ _⟩⟩
  · have := fun v => (local_zr hF hT D (e + 1) v r hr).1
    have : Finite (LinearMap.ker (loc1 D.S D.A (zr D (e + 1) r))) := by
      rw [loc1, LinearMap.ker_pi]; exact (hS r hr).2.1
    exact finite_of_ker (R := ZMod (l ^ r)) (Y := LocalFiniteH1 D e r) (loc1 D.S D.A (zr D (e + 1) r))
  · have := fun v => (local_zr hF hT D (e + 1) v 1 one_pos).2.1
    have : Finite (LinearMap.ker (loc2 D.S D.A (zr D (e + 1) 1))) := by
      rw [loc2, LinearMap.ker_pi]; exact (hS 1 one_pos).1.2.1
    exact finite_of_ker (R := ZMod (l ^ 1)) (Y := LocalFiniteH2 D e 1) (finiteLocalH2 D e 1)

def redPi (r : ℕ) : LocalIntegralH2 D e →+ LocalFiniteH2 D e r :=
  AddMonoidHom.pi fun v => (redLoc D (e + 1) v r).comp (Pi.evalAddMonoidHom _ v)

include hF hT in
private theorem redPi_surjective (r : ℕ) : Function.Surjective (redPi D e r) := by
  intro y
  choose x hx using fun v => ((local_lim hF hT D (e + 1) v).2 r).1 (y v)
  exact ⟨x, funext hx⟩

include hF hT in
private theorem redPi_eq_zero_iff (r : ℕ) (x : LocalIntegralH2 D e) :
    redPi D e r x = 0 ↔ ∃ y : LocalIntegralH2 D e, (l : ℤ_[l]) ^ r • y = x := by
  have hl v := ((local_lim hF hT D (e + 1) v).2 r).2
  constructor
  · intro h
    choose y hy using fun v => (hl v (x v)).1 (congrFun h v)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, hy⟩
    exact funext fun v => (hl v (x v)).2 ⟨y v, congrFun hy v⟩

private theorem redPi_localH2 (r : ℕ) (x : H2 (zlTw D (e + 1))) :
    redPi D e r (localH2 D e x) = finiteLocalH2 D e r (redGl D e r x) := by
  induction x using Submodule.Quotient.induction_on with
  | H z => rfl

include hF hT hS h3 in
/-- The finite restriction cokernel is the prime-power reduction of the integral cokernel.
The same holds for the kernel when the image satisfies the indicated divisibility criterion. -/
theorem cok_ker (r : ℕ) :
    Nat.card (IntegralH2Cokernel D e ⧸ lpow l (IntegralH2Cokernel D e) r) =
      Nat.card (FiniteH2Cokernel D e r) ∧
    ((∀ x p, localH2 D e x = (l : ℤ_[l]) ^ r • p →
        ∃ x', localH2 D e x = (l : ℤ_[l]) ^ r • localH2 D e x') →
      Nat.card ((localH2 D e).ker ⧸ (lpow l _ r).comap (localH2 D e).ker.subtype) =
        Nat.card (finiteLocalH2 D e r).ker) := by
  have hg := (global_lim D e hF hT hS h3).2 r
  have reduction := GlobalTheory.natCard_coker_ker_mod_pow l r (H2 (zlTw D (e + 1)))
    (LocalIntegralH2 D e) (localH2 D e) (ZMod (l ^ r)) (H2 (zr D (e + 1) r))
    (LocalFiniteH2 D e r) (finiteLocalH2 D e r) (redGl D e r) (redPi D e r)
    hg.1 (redPi_surjective D e hF hT r) hg.2 (redPi_eq_zero_iff D e hF hT r) (redPi_localH2 D e r)
  exact ⟨reduction.1, reduction.2⟩

include hF hT hN hS h3 in
theorem card_cok (r : ℕ) (hr : 0 < r) :
    Nat.card (IntegralH2Cokernel D e ⧸ lpow l (IntegralH2Cokernel D e) r) =
      Nat.card (H0 (zd D (e + 1) r)) := by
  obtain ⟨j, _, _, -, -, -, -, -, -, -, hex, hs⟩ := hN r hr
  refine ((cok_ker D e hF hT hS h3 r).1).trans ?_
  have hker := LinearMap.exact_iff.1 hex
  change Nat.card (Quotient (Submodule.quotientRel (R := ZMod (l ^ r)) (M := LocalFiniteH2 D e r)
    (LinearMap.range (loc2 D.S D.A (zr D (e + 1) r))))) = _
  rw [← hker]
  exact (Nat.card_congr (LinearMap.quotKerEquivOfSurjective _ hs).toEquiv).trans
    (GlobalTheory.ZModDual.card_dual_eq _ _)

include hF hT in
theorem finite_pi : Module.Finite ℤ_[l] (LocalIntegralH2 D e) :=
  have := fun v => (local_lim hF hT D (e + 1) v).1
  inferInstance

include hF hT hN hS h3 in
theorem ptCokerAt : PTCokerAt D e := by
  intro _
  have := finite_pi D e hF hT
  choose ι h1 h2 h4 using exists_iota D.chi e
  exact length_eq_length_invariants_of_torsion_levels _ (GlobalTheory.qz_torsion_zmod_embedding l).1 _ (zd D (e + 1)) ι h1 h2 h4 (card_cok D e hF hT hN hS h3)

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.cok_ker

#print axioms GlobalTheory.TateLimit.ptCokerAt
