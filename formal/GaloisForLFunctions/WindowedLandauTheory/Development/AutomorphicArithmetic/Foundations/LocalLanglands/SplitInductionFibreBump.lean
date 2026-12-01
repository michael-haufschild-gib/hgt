import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitCompactOpenSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionFibreCoefficientAction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionCoinvariantMap
import Mathlib.Tactic.Group

/-! A vector fixed on the projected inducing intersection lifts to a
compactly induced function whose fibre integral is the corresponding
double-coset function. Averaging a lift over the compact inducing
intersection keeps its image in the fibre coinvariants. -/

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

private abbrev bumpFibreGroup := cellIntersection P f.ker 1
private abbrev bumpFibreRep := ρ.comp (cellIntersectionToLeft P f.ker 1)

local notation "I" => compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal
local notation "β" => splitInductionFibreCoefficients P ρ f s K₀

private theorem bump_volume_ne_zero (L : CompactOpenSubgroup f.ker) :
    (quotientRelativeVolume (bumpFibreGroup P f) K₀.val.toSubgroup L.val.toSubgroup : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (quotientRelativeVolume_pos (bumpFibreGroup P f)
    K₀.val.toSubgroup L.val.toSubgroup
    (Subgroup.relIndex_ne_zero_of_compact_open L.2 K₀.val.isOpen')
    (Subgroup.relIndex_ne_zero_of_compact_open K₀.2 L.val.isOpen')).ne'

private theorem bump_volume_character_eq_one (L : CompactOpenSubgroup f.ker) (g : P)
    (hL : L.val.toSubgroup.map (kernelConjugation f g.val).toMonoidHom = L.val.toSubgroup) :
    kernelQuotientVolumeCharacter P f K₀ g = 1 := by
  have h := quotientRelativeVolume_map_scale (kernelConjugation f g.val)
    (map_kernelFibreGroup_conjugation P f g) K₀.2 K₀.val.isOpen' L.val.isOpen'
  rw [hL] at h
  have hc := bump_volume_ne_zero P f K₀ L
  apply mul_right_cancel₀ hc
  have h' := congrArg Complex.ofReal h
  rw [Complex.ofReal_mul] at h'
  exact h'.symm.trans (one_mul _).symm

include hP hPsec in
private theorem exists_fixed_fibre_lift
    (J : CompactOpenSubgroup M) (L : CompactOpenSubgroup f.ker)
    (hL : ∀ (j : J.val.toSubgroup) (n : f.ker), n ∈ L.val → kernelConjugation f (s j.val) n ∈ L.val)
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v}) (z : SplitFibreCoinvariants P ρ f)
    (hz : ∀ m : P.comap s, m.val ∈ J.val → β m z = z) :
    ∃ w : V, Coinvariants.mk (bumpFibreRep P ρ f) w = z ∧
      ∀ p : P, p.val ∈ (splitCompactOpenSubgroup f s hs J L hL hf hsec).val → ρ p w = w := by
  let D := splitCompactOpenSubgroup f s hs J L hL hf hsec
  let H := D.val.toSubgroup.subgroupOf P
  let A := bumpFibreGroup P f
  let r := bumpFibreRep P ρ f
  let Q := Coinvariants.mk r
  obtain ⟨v, hv⟩ := Coinvariants.mk_surjective r z
  have hmap (j : J.val.toSubgroup) :
      L.val.toSubgroup.map (kernelConjugation f (s j.val)).toMonoidHom = L.val.toSubgroup := by
    apply le_antisymm
    · rintro _ ⟨n, hn, rfl⟩
      exact hL j n hn
    · intro n hn
      refine ⟨kernelConjugation f (s (j⁻¹ : J.val.toSubgroup).val) n, hL j⁻¹ n hn, Subtype.ext ?_⟩
      change s j.val * (s j.val⁻¹ * n.val * (s j.val⁻¹)⁻¹) * (s j.val)⁻¹ = n.val
      rw [map_inv]
      group
  have hQ (p : H) : Q (ρ p.val v) = Q v := by
    obtain ⟨n, hn, j, hj, he⟩ := (mem_splitCompactOpenSubgroup f s hs J L hL hf hsec _).mp p.2
    change p.val.val = n.val * s j at he
    have hfj : f p.val.val = j := by
      rw [he, map_mul, n.2, hs, one_mul]
    let q : P.comap s := ⟨j, hfj ▸ hPsec p.val⟩
    let q' : P := ⟨s j, q.2⟩
    have hnP : n.val ∈ P := by
      have he' : n.val = p.val.val * (s j)⁻¹ := by rw [he, mul_inv_cancel_right]
      rw [he']
      exact P.mul_mem p.val.2 (P.inv_mem q.2)
    let a : A := ⟨n, by
      change (1 : G) * n.val * 1⁻¹ ∈ P
      simpa only [one_mul, inv_one, mul_one] using hnP⟩
    have hp' : p.val = cellIntersectionToLeft P f.ker 1 a * q' := by
      apply Subtype.ext
      change p.val.val = (1 * n.val * 1⁻¹) * s j
      simpa only [one_mul, inv_one, mul_one] using he
    have hc : kernelQuotientVolumeCharacter P f K₀ q' = 1 :=
      bump_volume_character_eq_one P f K₀ L q' (hmap ⟨j, hj⟩)
    have hfixed := hz q hj
    change (kernelQuotientVolumeCharacter P f K₀ q') • splitFibreCoinvariantAction P ρ f q' z = z at hfixed
    rw [hc, one_smul, ← hv, splitFibreCoinvariantAction_mk] at hfixed
    rw [hp', map_mul, Module.End.mul_apply,
      show ρ (cellIntersectionToLeft P f.ker 1 a) = r a from rfl, Coinvariants.mk_self_apply]
    exact hfixed
  have hH : IsCompact (H : Set P) := hP.isClosedEmbedding_subtypeVal.isCompact_preimage D.2
  let w := compactFixedProjection ρ hρ H hH v
  have hw : Q w = z := (compactFixedProjection_evaluation_eq_of_orbit ρ hρ H hH Q v hQ).trans hv
  exact ⟨w, hw, fun p hp => compactFixedProjection_fixed ρ hρ H hH v ⟨p, hp⟩⟩

private theorem exists_normalized_fibre_bump
    {X W H : Type*} [AddCommMonoid X] [Module ℂ X] [AddCommMonoid W] [Module ℂ W]
    [MulOneClass H] (L : X →ₗ[ℂ] (H → W)) (J : Set H) (C : H → Prop)
    (u : X) (c : ℂ) (hc : c ≠ 0) (z : W) (h₁ : L u 1 = c • z)
    (hJ : ∀ j ∈ J, ∀ m : H, L u (m * j) = L u m)
    (hC : ∀ m : H, L u m ≠ 0 → C m) :
    ∃ v : X, L v 1 = z ∧ (∀ j ∈ J, ∀ m : H, L v (m * j) = L v m) ∧
      ∀ m : H, L v m ≠ 0 → C m := by
  refine ⟨c⁻¹ • u, ?_, ?_, ?_⟩
  · rw [map_smul]
    change c⁻¹ • L u 1 = z
    rw [h₁, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro j hj m
    rw [map_smul]
    exact congrArg (fun a => c⁻¹ • a) (hJ j hj m)
  · intro m hm
    apply hC m
    intro hz
    apply hm
    rw [map_smul]
    change c⁻¹ • L u m = 0
    rw [hz, smul_zero]

theorem exists_compactInductionFibreBump
    (J : CompactOpenSubgroup M) (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v})
    (z : SplitFibreCoinvariants P ρ f)
    (hz : ∀ m : P.comap s, m.val ∈ J.val → β m z = z) :
    ∃ u : (compactInductionSubrepresentation P ρ).toSubmodule,
      I u 1 = z ∧
      (∀ j ∈ J.val, ∀ m : M, I u (m * j) = I u m) ∧
      (∀ m : M, I u m ≠ 0 → ∃ p : P.comap s, ∃ j ∈ J.val, m = p.val * j) := by
  obtain ⟨L, hL⟩ := exists_kernelCompactOpen_normalized_section f s J K₀ hsec cofinal
  let D := splitCompactOpenSubgroup f s hs J L hL hf hsec
  let A := bumpFibreGroup P f
  let r := bumpFibreRep P ρ f
  let Q := Coinvariants.mk r
  have hD (j : M) (hj : j ∈ J.val) : s j ∈ D.val := by
    refine (mem_splitCompactOpenSubgroup f s hs J L hL hf hsec _).mpr ⟨1, one_mem _, j, hj, ?_⟩
    exact (one_mul _).symm
  obtain ⟨w, hw, hfixed⟩ := exists_fixed_fibre_lift P ρ f s hs hP hf hsec hPsec K₀ J L hL hρ z hz
  have hfix (p : P) (hp : p.val ∈ D.val.toSubgroup.map (MulAut.conj (1 : G)).toMonoidHom) :
      ρ p w = w := by
    obtain ⟨k, hk, he⟩ := hp
    have he' : k = p.val := by simpa using he
    have hpD : p.val ∈ D.val := he' ▸ hk
    exact hfixed p hpD
  let B := smoothInductionDoubleCosetFunction D.val.isOpen' hfix
  have hsup (g : G) (hg : B.val.val g ≠ 0) : ∃ p : P, ∃ k ∈ D.val, g = p.val * k := by
    by_contra h
    apply hg
    rw [smoothInductionDoubleCosetFunction_val]
    apply doubleCosetFunction_eq_zero
    rintro ⟨p, k, hk, rfl⟩
    exact h ⟨p, k, hk, by rw [mul_one]⟩
  let u : (compactInductionSubrepresentation P ρ).toSubmodule := ⟨B, D.val, D.2, hsup⟩
  let R := compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec
  let ν := smoothInduction A.subtype r
  have hfixR : (R u).val ∈ invariants (ν.comp L.val.toSubgroup.subtype) := by
    intro n
    have hn : n.val.val ∈ D.val := (kernel_mem_splitCompactOpenSubgroup_iff f s hs J L hL hf hsec _).mpr n.2
    have he : compactInduction P ρ n.val.val u = u :=
      Subtype.ext (smoothInductionDoubleCosetFunction_act D.val.isOpen' hfix hn)
    change (compactInduction A r n.val (R u)).val = (R u).val
    rw [← compactInductionRestrictKernel_act, he]
  have hR (n : f.ker) (hn : (R u).val.val.val n ≠ 0) :
      ∃ a : A, ∃ k ∈ L.val, n = a.val * k := by
    rw [compactInductionRestrictKernel_apply] at hn
    obtain ⟨p, k, hk, hk'⟩ := hsup n.val hn
    have hj : f k ∈ J.val := by
      obtain ⟨t, ht, j, hj, rfl⟩ := (mem_splitCompactOpenSubgroup f s hs J L hL hf hsec _).mp hk
      rwa [map_mul, t.2, hs, one_mul]
    have hfk : f p.val * f k = 1 := by rw [← map_mul, ← hk']; exact n.2
    let t : f.ker := ⟨(s (f k))⁻¹ * k, by
      change f ((s (f k))⁻¹ * k) = 1
      rw [map_mul, map_inv, hs, inv_mul_cancel]⟩
    have ht : t ∈ L.val := (kernel_mem_splitCompactOpenSubgroup_iff f s hs J L hL hf hsec _).mp
      (D.val.toSubgroup.mul_mem (D.val.toSubgroup.inv_mem (hD _ hj)) hk)
    let a : A := ⟨⟨p.val * s (f k), by change f (p.val * s (f k)) = 1; rwa [map_mul, hs]⟩, by
      change (1 : G) * (p.val * s (f k)) * 1⁻¹ ∈ P
      rw [one_mul, inv_one, mul_one]
      have hp' : f k = (f p.val)⁻¹ := (inv_eq_of_mul_eq_one_right hfk).symm
      rw [hp', map_inv]
      exact P.mul_mem p.2 (P.inv_mem (hPsec p))⟩
    refine ⟨a, t, ht, Subtype.ext ?_⟩
    change n.val = (p.val * s (f k)) * ((s (f k))⁻¹ * k)
    rw [hk']
    group
  let c : ℂ := quotientRelativeVolume A K₀.val.toSubgroup L.val.toSubgroup
  have hc : c ≠ 0 := bump_volume_ne_zero P f K₀ L
  have hR1 : (R u).val.val.val 1 = w := by
    rw [compactInductionRestrictKernel_apply, show (1 : f.ker).val = 1 from rfl]
    change B.val.val 1 = w
    rw [smoothInductionDoubleCosetFunction_val]
    simpa only [Subgroup.coe_one, mul_one, map_one, Module.End.one_apply] using
      doubleCosetFunction_apply hfix 1 D.val.toSubgroup.one_mem
  have hI : I u 1 = c • z := by
    rw [show I u 1 = compactInductionIntegral A r K₀ cofinal (R u) by
      change compactInductionIntegral A r K₀ cofinal (R (compactInduction P ρ (s 1) u)) = _
      rw [map_one, map_one, Module.End.one_apply],
      compactInductionIntegral_eq_projectedAverage A r K₀ cofinal (R u) L hR,
      projectedCompactAverage, compactFixedProjection_eq_self _ _ _ _ hfixR]
    change c • Q ((R u).val.val.val 1) = c • z
    exact (congrArg (fun x => c • Q x) hR1).trans (congrArg (c • ·) hw)
  have hright (j : M) (hj : j ∈ J.val) (m : M) : I u (m * j) = I u m := by
    rw [← compactInductionFibreIntegral_right]
    exact congrArg (fun v => I v m)
      (Subtype.ext (smoothInductionDoubleCosetFunction_act D.val.isOpen' hfix (hD j hj)))
  have hproj (m : M) (hm : I u m ≠ 0) : ∃ p : P.comap s, ∃ j ∈ J.val, m = p.val * j := by
    obtain ⟨n, hn⟩ := exists_nonzero_of_compactInductionFibreIntegral_ne_zero
      P ρ f s hs hP hf hsec hPsec K₀ cofinal u m hm
    obtain ⟨p, k, hk, he⟩ := hsup _ hn
    obtain ⟨t, _, j, hj, rfl⟩ := (mem_splitCompactOpenSubgroup f s hs J L hL hf hsec _).mp hk
    refine ⟨⟨f p.val, hPsec p⟩, j, hj, ?_⟩
    have e := congrArg f he
    rwa [map_mul, n.2, hs, one_mul, map_mul, map_mul, t.2, hs, one_mul] at e
  exact exists_normalized_fibre_bump I (J.val : Set M)
    (fun m => ∃ p : P.comap s, ∃ j ∈ J.val, m = p.val * j)
    u c hc z hI hright hproj

end Representation

#print axioms Representation.exists_compactInductionFibreBump
