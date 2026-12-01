import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionFibreBump
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group

/-! Compact support leaves finitely many double cosets for a fixed
open stabilizer. The fibre integral lifts the summand on each coset. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] [IsTopologicalGroup M] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V)
    (f : G →* M) (s : M →* G) (hs : Function.LeftInverse f s)
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hsec : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)
    (K₀ : CompactOpenSubgroup f.ker)
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ L : CompactOpenSubgroup f.ker, C ⊆ L.val)

private abbrev fibreSurjectiveSmoothSpace := (coind P.subtype ρ).smoothVectors
private abbrev fibreSurjectiveSupport := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(fibreSurjectiveSmoothSpace P ρ) :=
  Submodule.addCommGroup (fibreSurjectiveSmoothSpace P ρ)

local instance : AddCommGroup ↥(fibreSurjectiveSupport P ρ) :=
  Submodule.addCommGroup (fibreSurjectiveSupport P ρ)

private def conjugatedCompactOpen (J : CompactOpenSubgroup M) (q : M) : CompactOpenSubgroup M :=
  let a : M ≃ₜ* M :=
    { MulAut.conj q with
      continuous_toFun := IsTopologicalGroup.continuous_conj q
      continuous_invFun := by
        change Continuous (fun m : M => q⁻¹ * m * q)
        exact (continuous_const.mul continuous_id).mul continuous_const }
  ⟨⟨J.val.toSubgroup.map a.toMonoidHom, a.toHomeomorph.isOpenMap _ J.val.isOpen'⟩,
    J.2.image a.continuous⟩

private theorem exists_finset_doubleCosets_of_compact (Q J : Subgroup M)
    (hJ : IsOpen (J : Set M)) (D : Set M) (hD : IsCompact D) :
    ∃ T : Finset (DoubleCoset.Quotient (Q : Set M) J), ∀ d ∈ D, DoubleCoset.mk Q J d ∈ T := by
  classical
  let O (q : M) := (fun x => q⁻¹ * x) ⁻¹' (J : Set M)
  have hO (q : M) : IsOpen (O q) := hJ.preimage (continuous_const.mul continuous_id)
  have hcov : D ⊆ ⋃ q : M, O q := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, by change x⁻¹ * x ∈ J; rw [inv_mul_cancel]; exact one_mem J⟩
  obtain ⟨R, hR⟩ := hD.elim_finite_subcover O hO hcov
  refine ⟨R.image (DoubleCoset.mk Q J), fun d hd => ?_⟩
  obtain ⟨q, hq, hdq⟩ := Set.mem_iUnion₂.mp (hR hd)
  apply Finset.mem_image.mpr
  refine ⟨q, hq, (DoubleCoset.eq _ _ _ _).mpr ⟨1, one_mem Q, q⁻¹ * d, hdq, ?_⟩⟩
  rw [one_mul, mul_inv_cancel_left]

local notation "I" => compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal
local notation "β" => splitInductionFibreCoefficients P ρ f s K₀
local notation "F" => splitInductionFibreMap P ρ f s hs hP hf hsec hPsec K₀ cofinal

open Classical in
private theorem exists_compactInductionFibreBump_at
    (J : CompactOpenSubgroup M) (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v})
    (w : fibreSurjectiveSupport (P.comap s) β)
    (hw : ∀ j ∈ J.val, ∀ m : M, w.val.val.val (m * j) = w.val.val.val m) (q : M) :
    ∃ u : fibreSurjectiveSupport P ρ, ∀ m : M,
      I u m = if _ : DoubleCoset.mk (P.comap s) J.val.toSubgroup m =
          DoubleCoset.mk (P.comap s) J.val.toSubgroup q then
        w.val.val.val m else 0 := by
  classical
  let J' := conjugatedCompactOpen J q
  have hz (p : P.comap s) (hp : p.val ∈ J'.val) : β p (w.val.val.val q) = w.val.val.val q := by
    obtain ⟨j, hj, he⟩ := hp
    have e : p.val * q = q * j := by
      change q * j * q⁻¹ = p.val at he
      rw [← he, inv_mul_cancel_right]
    rw [← smoothInduction_equivariance (P.comap s).subtype β w.val p]
    change w.val.val.val (p.val * q) = w.val.val.val q
    rw [e, hw j hj]
  obtain ⟨v, hv, hright, hsup⟩ := exists_compactInductionFibreBump
    P ρ f s hs hP hf hsec hPsec K₀ cofinal J' hρ (w.val.val.val q) hz
  refine ⟨compactInduction P ρ (s q⁻¹) v, fun m => ?_⟩
  rw [compactInductionFibreIntegral_right]
  by_cases h : DoubleCoset.mk (P.comap s) J.val.toSubgroup m =
      DoubleCoset.mk (P.comap s) J.val.toSubgroup q
  · rw [dif_pos h]
    obtain ⟨p, hp, j, hj, e⟩ := (DoubleCoset.eq _ _ _ _).mp h.symm
    let p' : P.comap s := ⟨p, hp⟩
    have hj' : q * j * q⁻¹ ∈ J'.val := ⟨j, hj, rfl⟩
    have em : m * q⁻¹ = p * (q * j * q⁻¹) := by rw [e]; group
    have hI : I v (p'.val * (q * j * q⁻¹)) = β p' (I v (q * j * q⁻¹)) :=
      compactInductionFibreIntegral_left P ρ f s hs hP hf hsec hPsec K₀ cofinal
        (q * j * q⁻¹) p'.val p'.2 v
    have hval : I v (q * j * q⁻¹) = w.val.val.val q :=
      (by simpa only [one_mul] using hright _ hj' 1 : I v (q * j * q⁻¹) = I v 1).trans hv
    have eqw : w.val.val.val m = β p' (w.val.val.val q) := by
      calc
        _ = w.val.val.val (p * (q * j)) := congrArg w.val.val.val (e.trans (mul_assoc _ _ _))
        _ = β p' (w.val.val.val (q * j)) :=
          smoothInduction_equivariance (P.comap s).subtype β w.val p' (q * j)
        _ = _ := congrArg (β p') (hw j hj q)
    exact (congrArg (I v) em).trans (hI.trans ((congrArg (β p') hval).trans eqw.symm))
  · rw [dif_neg h]
    by_contra hn
    obtain ⟨p, j', hj', he⟩ := hsup _ hn
    obtain ⟨j, hj, rfl⟩ := hj'
    apply h
    apply ((DoubleCoset.eq _ _ _ _).mpr ⟨p.val, p.2, j, hj, ?_⟩).symm
    calc
      m = (m * q⁻¹) * q := (inv_mul_cancel_right m q).symm
      _ = p.val * q * j := by
        change m * q⁻¹ = p.val * (q * j * q⁻¹) at he
        rw [he]
        group

open Classical in
private theorem exists_preimage_of_finite_partition
    {X Y A B : Type*} [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
    (L : X →ₗ[ℂ] (A → Y)) (w : A → Y) (q : A → B) (T : Finset B)
    (hT : ∀ a, w a ≠ 0 → q a ∈ T)
    (hF : ∀ b : T, ∃ x, ∀ a, L x a = if q a = b.val then w a else 0) :
    ∃ x, L x = w := by
  choose u hu using hF
  refine ⟨∑ b : T, u b, ?_⟩
  funext a
  rw [map_sum]
  simp only [Finset.sum_apply, hu]
  by_cases hq : q a ∈ T
  · let b : T := ⟨q a, hq⟩
    rw [Finset.sum_eq_single b]
    · exact if_pos rfl
    · intro c _ hc
      exact if_neg (fun he => hc (Subtype.ext he.symm))
    · simp
  · have hz : w a = 0 := by by_contra h; exact hq (hT a h)
    simp only [hz, ite_self, Finset.sum_const_zero]

private theorem fibreIntegral_exists_preimage_when_fixed
    (J : CompactOpenSubgroup M) (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v})
    (w : fibreSurjectiveSupport (P.comap s) β)
    (hright : ∀ j ∈ J.val, ∀ m : M, w.val.val.val (m * j) = w.val.val.val m) :
    ∃ u : fibreSurjectiveSupport P ρ, I u = w.val.val.val := by
  classical
  let Q := P.comap s
  obtain ⟨D, hD, hDsup⟩ := (show w.val ∈ compactInductionSupport Q β from w.2)
  obtain ⟨T, hT⟩ := exists_finset_doubleCosets_of_compact Q J.val.toSubgroup J.val.isOpen' D hD
  have hws (m : M) (hm : w.val.val.val m ≠ 0) : DoubleCoset.mk Q J.val.toSubgroup m ∈ T := by
    obtain ⟨p, d, hd, e⟩ := hDsup m hm
    have he := (DoubleCoset.eq Q J.val.toSubgroup d m).mpr
      ⟨p.val, p.2, 1, one_mem _, by rw [mul_one]; exact e⟩
    exact he ▸ hT d hd
  let L : fibreSurjectiveSupport P ρ →ₗ[ℂ] (M → SplitFibreCoinvariants P ρ f) := I
  exact exists_preimage_of_finite_partition L w.val.val.val
    (DoubleCoset.mk Q J.val.toSubgroup) T hws (fun x => by
      obtain ⟨v, hv⟩ := exists_compactInductionFibreBump_at
        P ρ f s hs hP hf hsec hPsec K₀ cofinal J hρ w hright x.val.out
      refine ⟨v, fun m => ?_⟩
      simpa only [DoubleCoset.out_eq', dite_eq_ite] using hv m)

theorem splitInductionFibreMap_surjective (J₀ : CompactOpenSubgroup M)
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v}) : Function.Surjective F := by
  classical
  intro w
  let Q := P.comap s
  let σ : Representation ℂ M (fibreSurjectiveSupport Q β) := compactInduction Q β
  have hw := smooth_subrepresentation (V := fibreSurjectiveSmoothSpace Q β) (smoothInduction Q.subtype β)
    (compactInductionSubrepresentation Q β) (smooth_smoothInduction Q.subtype β) w
  let S := σ.vectorStabilizer w
  let J : CompactOpenSubgroup M :=
    ⟨⟨J₀.val.toSubgroup ⊓ S, J₀.val.isOpen'.inter hw⟩, J₀.2.inter_right (S.isClosed_of_isOpen hw)⟩
  have hright (j : M) (hj : j ∈ J.val) (m : M) :
      w.val.val.val (m * j) = w.val.val.val m :=
    congrArg (fun v => v.val.val.val m) (show σ j w = w from hj.2)
  obtain ⟨u, hu⟩ := fibreIntegral_exists_preimage_when_fixed
    P ρ f s hs hP hf hsec hPsec K₀ cofinal J hρ w hright
  refine ⟨u, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext m
  exact (splitInductionFibreMap_apply P ρ f s hs hP hf hsec hPsec K₀ cofinal u m).trans (congrFun hu m)

end Representation

#print axioms Representation.splitInductionFibreMap_surjective
