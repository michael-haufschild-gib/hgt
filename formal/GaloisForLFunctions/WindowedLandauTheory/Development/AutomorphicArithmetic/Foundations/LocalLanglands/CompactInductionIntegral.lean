import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CellQuotientVolume
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.InductionSupportRepresentations
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionNaturality
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalUnipotentCoinvariants
import Mathlib.RepresentationTheory.Coinvariants

/-! On a group whose compact sets lie in compact open subgroups,
weighted averages define the integral of a compactly induced
function with values in the inducing coinvariants. -/

noncomputable section

open Topology

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (P : Subgroup G) (ρ : Representation ℂ P V)

abbrev CompactOpenSubgroup (G : Type*) [Group G] [TopologicalSpace G] :=
  {K : OpenSubgroup G // IsCompact (K : Set G)}

private abbrev compactIntegralSpace := (coind P.subtype ρ).smoothVectors

private abbrev indSupport := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(compactIntegralSpace P ρ) :=
  Submodule.addCommGroup (compactIntegralSpace P ρ)

local instance : AddCommGroup ↥(indSupport P ρ) :=
  Submodule.addCommGroup (indSupport P ρ)

private def captured (K : Subgroup G) (u : compactIntegralSpace P ρ) : Prop :=
  ∀ g, u.val.val g ≠ 0 → ∃ p : P, ∃ k ∈ K, g = p.val * k

private theorem captured_mono {K L : Subgroup G} (hKL : K ≤ L) {u : compactIntegralSpace P ρ}
    (h : captured P ρ K u) : captured P ρ L u := by
  intro g hg
  obtain ⟨p, k, hk, he⟩ := h g hg
  exact ⟨p, k, hKL hk, he⟩

private theorem captured_add {K : Subgroup G} {u v : compactIntegralSpace P ρ}
    (hu : captured P ρ K u) (hv : captured P ρ K v) : captured P ρ K (u + v) := by
  intro g hg
  change u.val.val g + v.val.val g ≠ 0 at hg
  by_cases h : u.val.val g = 0
  · exact hv g (by simpa only [h, zero_add] using hg)
  · exact hu g h

private theorem captured_smul {K : Subgroup G} {u : compactIntegralSpace P ρ}
    (hu : captured P ρ K u) (a : ℂ) : captured P ρ K (a • u) := by
  intro g hg
  apply hu g
  intro hz
  exact hg (show a • u.val.val g = 0 by rw [hz, smul_zero])

private theorem captured_translate {K : Subgroup G} {u : compactIntegralSpace P ρ}
    (hu : captured P ρ K u) {g : G} (hg : g ∈ K) :
    captured P ρ K (smoothInduction P.subtype ρ g u) := by
  intro x hx
  rw [smoothInduction_apply] at hx
  obtain ⟨p, k, hk, he⟩ := hu _ hx
  exact ⟨p, k * g⁻¹, K.mul_mem hk (K.inv_mem hg), by rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩

variable (K₀ : CompactOpenSubgroup G)

private def weightedEval (K : CompactOpenSubgroup G) : compactIntegralSpace P ρ →ₗ[ℂ] Coinvariants ρ where
  toFun u := (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) •
    projectedCompactAverage ρ (Coinvariants.mk ρ) K.val.toSubgroup K.2 u 1
  map_add' u v := by
    unfold projectedCompactAverage
    rw [map_add, map_add, smul_add]
  map_smul' a u := by
    unfold projectedCompactAverage
    rw [map_smul, map_smul, smul_comm]
    rfl

private theorem weightedEval_eq_of_le (K H : CompactOpenSubgroup G) (hKH : K.val.toSubgroup ≤ H.val.toSubgroup)
    (u : compactIntegralSpace P ρ) (hu : captured P ρ K.val.toSubgroup u) :
    weightedEval P ρ K₀ H u = weightedEval P ρ K₀ K u := by
  apply weightedCompactAverage_eq_of_le ρ (Coinvariants.mk ρ) P K₀.val.toSubgroup K.val.toSubgroup
    H.val.toSubgroup le_rfl hKH K.2 H.2
    (Subgroup.relIndex_ne_zero_of_compact_open K.2 K₀.val.isOpen')
    (Subgroup.relIndex_ne_zero_of_compact_open K₀.2 K.val.isOpen')
    (Subgroup.relIndex_ne_zero_of_compact_open H.2 K.val.isOpen')
  · exact fun a ha w => Coinvariants.mk_self_apply ρ ⟨a, ha⟩ w
  · intro g hg h
    obtain ⟨p, k, hk, he⟩ := hu g (fun hz => h (by rw [hz, map_zero]))
    exact ⟨p.val, p.2, k, hk, he⟩

variable (cofinal : ∀ S : Set G, IsCompact S → ∃ K : CompactOpenSubgroup G, S ⊆ K.val)

include cofinal in
private theorem exists_capturing (u : indSupport P ρ) :
    ∃ K : CompactOpenSubgroup G, captured P ρ K.val.toSubgroup u.val := by
  have hu : u.val ∈ compactInductionSupport P ρ := u.2
  obtain ⟨D, hD, hd⟩ := hu
  obtain ⟨K, hK⟩ := cofinal D hD
  exact ⟨K, fun g hg => by
    obtain ⟨p, k, hk, he⟩ := hd g hg
    exact ⟨p, k, hK hk, he⟩⟩

include cofinal in
private theorem exists_common_compact_open (K L : CompactOpenSubgroup G) :
    ∃ H : CompactOpenSubgroup G, K.val.toSubgroup ≤ H.val.toSubgroup ∧ L.val.toSubgroup ≤ H.val.toSubgroup := by
  obtain ⟨H, hH⟩ := cofinal ((K.val : Set G) ∪ L.val) (K.2.union L.2)
  exact ⟨H, fun _ hk => hH (Or.inl hk), fun _ hl => hH (Or.inr hl)⟩

private def integralValue (u : indSupport P ρ) : Coinvariants ρ :=
  weightedEval P ρ K₀ (exists_capturing P ρ cofinal u).choose u.val

private theorem integralValue_eq (u : indSupport P ρ) (K : CompactOpenSubgroup G)
    (hu : captured P ρ K.val.toSubgroup u.val) :
    integralValue P ρ K₀ cofinal u = weightedEval P ρ K₀ K u.val := by
  let L := (exists_capturing P ρ cofinal u).choose
  have hL := (exists_capturing P ρ cofinal u).choose_spec
  obtain ⟨H, hLH, hKH⟩ := exists_common_compact_open cofinal L K
  exact (weightedEval_eq_of_le P ρ K₀ L H hLH u.val hL).symm.trans
    (weightedEval_eq_of_le P ρ K₀ K H hKH u.val hu)

def compactInductionIntegral : indSupport P ρ →ₗ[ℂ] Coinvariants ρ where
  toFun := integralValue P ρ K₀ cofinal
  map_add' u v := by
    obtain ⟨K, hK⟩ := exists_capturing P ρ cofinal u
    obtain ⟨L, hL⟩ := exists_capturing P ρ cofinal v
    obtain ⟨H, hKH, hLH⟩ := exists_common_compact_open cofinal K L
    have hu := captured_mono P ρ hKH hK
    have hv := captured_mono P ρ hLH hL
    rw [integralValue_eq P ρ K₀ cofinal (u + v) H (captured_add P ρ hu hv),
      integralValue_eq P ρ K₀ cofinal u H hu, integralValue_eq P ρ K₀ cofinal v H hv]
    exact map_add _ _ _
  map_smul' a u := by
    obtain ⟨K, hK⟩ := exists_capturing P ρ cofinal u
    rw [integralValue_eq P ρ K₀ cofinal (a • u) K (captured_smul P ρ hK a),
      integralValue_eq P ρ K₀ cofinal u K hK]
    exact map_smul _ _ _

/-- The integral of a function captured by an inducing coset times a compact open
subgroup is the projected average at one times the relative quotient volume. -/
theorem compactInductionIntegral_eq_projectedAverage (u : indSupport P ρ) (K : CompactOpenSubgroup G)
    (hu : ∀ g, u.val.val.val g ≠ 0 → ∃ p : P, ∃ k ∈ K.val, g = p.val * k) :
    compactInductionIntegral P ρ K₀ cofinal u =
      (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) •
        projectedCompactAverage ρ (Coinvariants.mk ρ) K.val.toSubgroup K.2 u.val 1 :=
  integralValue_eq P ρ K₀ cofinal u K hu

theorem compactInductionIntegral_act (g : G) (u : indSupport P ρ) :
    compactInductionIntegral P ρ K₀ cofinal (compactInduction P ρ g u) =
      compactInductionIntegral P ρ K₀ cofinal u := by
  obtain ⟨L, hL⟩ := exists_capturing P ρ cofinal u
  obtain ⟨K, hK⟩ := cofinal ((L.val : Set G) ∪ {g}) (L.2.union isCompact_singleton)
  have hg : g ∈ K.val := hK (Or.inr rfl)
  have hu := captured_mono P ρ (fun _ h => hK (Or.inl h)) hL
  have hgu := captured_translate P ρ hu hg
  change integralValue P ρ K₀ cofinal (compactInduction P ρ g u) = integralValue P ρ K₀ cofinal u
  rw [integralValue_eq P ρ K₀ cofinal _ K hgu, integralValue_eq P ρ K₀ cofinal _ K hu]
  change (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) •
      projectedCompactAverage ρ (Coinvariants.mk ρ) K.val.toSubgroup K.2 (smoothInduction P.subtype ρ g u.val) 1 =
    (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) •
      projectedCompactAverage ρ (Coinvariants.mk ρ) K.val.toSubgroup K.2 u.val 1
  unfold projectedCompactAverage
  let τ : Representation ℂ G (compactIntegralSpace P ρ) := smoothInduction P.subtype ρ
  have he := compactFixedProjection_act τ (smooth_smoothInduction P.subtype ρ)
    K.val.toSubgroup K.2 ⟨g, hg⟩ u.val
  exact congrArg (fun z => (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) •
    Coinvariants.mk ρ (z.val.val 1)) he

def compactInductionCoinvariantIntegral :
    Coinvariants (compactInduction P ρ) →ₗ[ℂ] Coinvariants ρ :=
  Coinvariants.lift (compactInduction P ρ) (compactInductionIntegral P ρ K₀ cofinal)
    (fun g => LinearMap.ext (compactInductionIntegral_act P ρ K₀ cofinal g))

theorem compactInductionIntegral_surjective
    (hbase : ∀ S ∈ 𝓝 (1 : G), ∃ K : CompactOpenSubgroup G, (K.val : Set G) ⊆ S)
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v}) :
    Function.Surjective (compactInductionIntegral P ρ K₀ cofinal) := by
  intro y
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ y
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp (hρ v)
  have h1 : (1 : G) ∈ U := by
    have h : (1 : P) ∈ {p : P | ρ p v = v} := by simp
    rwa [← he] at h
  obtain ⟨K, hK⟩ := hbase U (hU.mem_nhds h1)
  let H := K.val.toSubgroup
  have hv (p : P) (hp : p.val ∈ H.map (MulAut.conj (1 : G)).toMonoidHom) : ρ p v = v := by
    obtain ⟨k, hk, hk'⟩ := hp
    have hk'' : k = p.val := by simpa using hk'
    have h : p ∈ (Subtype.val : P → G) ⁻¹' U := by
      change p.val ∈ U
      rw [← hk'']
      exact hK hk
    rwa [he] at h
  let f := smoothInductionDoubleCosetFunction K.val.isOpen' hv
  have hf : captured P ρ H f := by
    intro g hg
    by_contra h
    apply hg
    rw [smoothInductionDoubleCosetFunction_val]
    apply doubleCosetFunction_eq_zero
    rintro ⟨p, k, hk, hg⟩
    exact h ⟨p, k, hk, by simpa only [mul_one] using hg⟩
  let u : indSupport P ρ := ⟨f, H, K.2, hf⟩
  have hfix : f ∈ invariants ((smoothInduction P.subtype ρ).comp H.subtype) := by
    intro k
    exact smoothInductionDoubleCosetFunction_act K.val.isOpen' hv k.2
  have heval : f.val.val 1 = v := by
    rw [smoothInductionDoubleCosetFunction_val]
    simpa only [Subgroup.coe_one, mul_one, map_one, Module.End.one_apply] using
      doubleCosetFunction_apply hv 1 H.one_mem
  let c : ℂ := quotientRelativeVolume P K₀.val.toSubgroup H
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (quotientRelativeVolume_pos P K₀.val.toSubgroup H
      (Subgroup.relIndex_ne_zero_of_compact_open K.2 K₀.val.isOpen')
      (Subgroup.relIndex_ne_zero_of_compact_open K₀.2 K.val.isOpen')).ne'
  refine ⟨c⁻¹ • u, ?_⟩
  rw [map_smul]
  change c⁻¹ • integralValue P ρ K₀ cofinal u = Coinvariants.mk ρ v
  rw [integralValue_eq P ρ K₀ cofinal u K hf]
  change c⁻¹ • (c • projectedCompactAverage ρ (Coinvariants.mk ρ) H K.2 f 1) = Coinvariants.mk ρ v
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, projectedCompactAverage,
    compactFixedProjection_eq_self _ _ _ _ hfix]
  exact congrArg (Coinvariants.mk ρ) heval

theorem compactInductionCoinvariantIntegral_surjective
    (hbase : ∀ S ∈ 𝓝 (1 : G), ∃ K : CompactOpenSubgroup G, (K.val : Set G) ⊆ S)
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v}) :
    Function.Surjective (compactInductionCoinvariantIntegral P ρ K₀ cofinal) := by
  intro y
  obtain ⟨u, hu⟩ := compactInductionIntegral_surjective P ρ K₀ cofinal hbase hρ y
  exact ⟨Coinvariants.mk (compactInduction P ρ) u, (Coinvariants.lift_mk _ _ _ _).trans hu⟩

variable (hP : IsClosed (P : Set G))
    (hρ : ∀ v : V, IsOpen {p : P | ρ p v = v})

include hP in
private theorem intersection_compact (K : CompactOpenSubgroup G) :
    IsCompact (K.val.toSubgroup.subgroupOf P : Set P) :=
  hP.isClosedEmbedding_subtypeVal.isCompact_preimage K.2

private theorem support_of_average (K : CompactOpenSubgroup G)
    (u : compactIntegralSpace P ρ) (hu : captured P ρ K.val.toSubgroup u) :
    captured P ρ K.val.toSubgroup
      (compactFixedProjection (smoothInduction P.subtype ρ)
        (smooth_smoothInduction P.subtype ρ) K.val.toSubgroup K.2 u) := by
  intro x hx
  obtain ⟨p, hp, k, hk, he⟩ :=
    projectedCompactAverage_support ρ (LinearMap.id : V →ₗ[ℂ] V) P K.val.toSubgroup
      ⊤ le_top K.2 u (fun y _ h => by
        obtain ⟨p, k, hk, he⟩ := hu y h
        exact ⟨p.val, p.2, k, hk, he⟩) x (Subgroup.mem_top x) hx
  exact ⟨⟨p, hp⟩, k, hk, he⟩

private theorem eval_eq_at_one_of_fixed (u : compactIntegralSpace P ρ) (g : G)
    (h : smoothInduction P.subtype ρ g u = u) :
    u.val.val g = u.val.val 1 := by
  have e := congrArg (fun w : compactIntegralSpace P ρ => w.val.val 1) h
  simpa only [smoothInduction_apply, one_mul] using e

include hP hρ in
private theorem compactInductionIntegral_mk_zero (u : indSupport P ρ)
    (hu : compactInductionIntegral P ρ K₀ cofinal u = 0) :
    Coinvariants.mk (compactInduction P ρ) u = 0 := by
  obtain ⟨K, hK⟩ := exists_capturing P ρ cofinal u
  let τ := smoothInduction P.subtype ρ
  let hτ := smooth_smoothInduction P.subtype ρ
  let F (L : CompactOpenSubgroup G) := compactFixedProjection τ hτ L.val.toSubgroup L.2
  let u₀ := F K u.val
  let v := u₀.val.val 1
  have hKfix := compactFixedProjection_fixed τ hτ K.val.toSubgroup K.2 u.val
  have hKsupp : captured P ρ K.val.toSubgroup u₀ := support_of_average P ρ K u.val hK
  have hc : (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (quotientRelativeVolume_pos P _ _
      (Subgroup.relIndex_ne_zero_of_compact_open K.2 K₀.val.isOpen')
      (Subgroup.relIndex_ne_zero_of_compact_open K₀.2 K.val.isOpen')).ne'
  change integralValue P ρ K₀ cofinal u = 0 at hu
  rw [integralValue_eq P ρ K₀ cofinal u K hK] at hu
  change (quotientRelativeVolume P K₀.val.toSubgroup K.val.toSubgroup : ℂ) •
    Coinvariants.mk ρ v = 0 at hu
  have hv : v ∈ Coinvariants.ker ρ := (Coinvariants.mk_eq_zero ρ).mp
    ((smul_eq_zero.mp hu).resolve_left hc)
  have hfinite (T : Finset P) : ∃ J : Subgroup P, IsCompact (J : Set P) ∧ ∀ p ∈ T, p ∈ J := by
    let D := (Subtype.val : P → G) '' (T : Set P)
    obtain ⟨L, hL⟩ := cofinal D (T.finite_toSet.isCompact.image continuous_subtype_val)
    exact ⟨L.val.toSubgroup.subgroupOf P, intersection_compact P hP L,
      fun p hp => hL ⟨p, hp, rfl⟩⟩
  obtain ⟨J, hJ, hvJ⟩ := exists_compact_coinvariant_relation ρ hfinite hv
  obtain ⟨L, hL⟩ := cofinal ((K.val : Set G) ∪ (Subtype.val : P → G) '' (J : Set P))
    (K.2.union (hJ.image continuous_subtype_val))
  have hKL : K.val.toSubgroup ≤ L.val.toSubgroup := fun k hk => hL (Or.inl hk)
  let A := L.val.toSubgroup.subgroupOf P
  have hJA : J ≤ A := fun p hp => hL (Or.inr ⟨p, hp, rfl⟩)
  let D := compactFixedProjection ρ hρ A (intersection_compact P hP L)
  have hvA : v ∈ Coinvariants.ker (ρ.comp A.subtype) := by
    apply (show Coinvariants.ker (ρ.comp J.subtype) ≤ Coinvariants.ker (ρ.comp A.subtype) from ?_) hvJ
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p, w⟩, rfl⟩
    exact Coinvariants.sub_mem_ker (ρ := ρ.comp A.subtype) (⟨p.val, hJA p.2⟩ : A) w
  have hvD : D v = 0 := compactFixedProjection_eq_zero_of_mem_ker ρ hρ A _ hvA
  have hev : D ((F L u₀).val.val 1) = 0 := by
    change projectedCompactAverage ρ D L.val.toSubgroup L.2 u₀ 1 = 0
    apply projectedCompactAverage_eq_zero_of_forall
    intro k hk
    rw [one_mul]
    by_cases h : u₀.val.val k = 0
    · rw [h, map_zero]
    · obtain ⟨p, g, hg, he⟩ := hKsupp k h
      have hp' : p.val = k * g⁻¹ := by rw [he, mul_inv_cancel_right]
      have hp : p ∈ A := by
        change p.val ∈ L.val.toSubgroup
        rw [hp']
        exact L.val.toSubgroup.mul_mem hk (L.val.toSubgroup.inv_mem (hKL hg))
      have hgv : u₀.val.val g = v := eval_eq_at_one_of_fixed P ρ u₀ g (hKfix ⟨g, hg⟩)
      rw [he]
      exact (congrArg D (smoothInduction_equivariance P.subtype ρ u₀ p g)).trans
        ((congrArg (fun w => D (ρ p w)) hgv).trans
          ((compactFixedProjection_act ρ hρ A _ ⟨p, hp⟩ v).trans hvD))
  have hval : (F L u₀).val.val 1 = 0 := by
    have hfix := compactFixedProjection_fixed τ hτ L.val.toSubgroup L.2 u₀
    have hA : (F L u₀).val.val 1 ∈ invariants (ρ.comp A.subtype) := by
      intro p
      change ρ p.val ((F L u₀).val.val 1) = _
      have he := smoothInduction_equivariance P.subtype ρ (F L u₀) p.val 1
      change (F L u₀).val.val (p.val.val * 1) = ρ p.val ((F L u₀).val.val 1) at he
      rw [mul_one] at he
      exact he.symm.trans (eval_eq_at_one_of_fixed P ρ (F L u₀) p.val.val (hfix ⟨p.val.val, p.2⟩))
    exact (compactFixedProjection_eq_self ρ hρ A _ hA).symm.trans hev
  have hzero : F L u₀ = 0 := by
    have hfix := compactFixedProjection_fixed τ hτ L.val.toSubgroup L.2 u₀
    have hs := support_of_average P ρ L u₀ (captured_mono P ρ hKL hKsupp)
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (F L u₀).val.val x = 0
    by_contra h
    obtain ⟨p, k, hk, he⟩ := hs x h
    have hk' := eval_eq_at_one_of_fixed P ρ (F L u₀) k (hfix ⟨k, hk⟩)
    apply h
    rw [he]
    exact (smoothInduction_equivariance P.subtype ρ (F L u₀) p k).trans
      ((congrArg (ρ p) (hk'.trans hval)).trans (map_zero _))
  have hzero' : F L u.val = 0 :=
    (compactFixedProjection_larger_apply τ hτ K.val.toSubgroup L.val.toSubgroup K.2 L.2 hKL u.val).symm.trans hzero
  let σ := compactInduction P ρ
  let hσ := smooth_subrepresentation τ (compactInductionSubrepresentation P ρ) hτ
  let i : σ.IntertwiningMap τ :=
    ⟨(compactInductionSupport P ρ).subtype, fun _ => rfl⟩
  have havg : compactFixedProjection σ hσ L.val.toSubgroup L.2 u = 0 := by
    apply Subtype.ext
    exact (compactFixedProjection_map σ τ hσ hτ L.val.toSubgroup L.2 i u).trans hzero'
  rw [← compactFixedProjection_mk σ hσ L.val.toSubgroup L.2 u, havg, map_zero]

include hP hρ in
/-- Integration on compact induction is injective after passing to coinvariants. -/
theorem compactInductionCoinvariantIntegral_injective :
    Function.Injective (compactInductionCoinvariantIntegral P ρ K₀ cofinal) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨u, rfl⟩ := Coinvariants.mk_surjective (compactInduction P ρ) y
  rw [LinearMap.mem_ker, compactInductionCoinvariantIntegral, Coinvariants.lift_mk] at hy
  rw [Submodule.mem_bot]
  exact compactInductionIntegral_mk_zero P ρ K₀ cofinal hP hρ u hy

end Representation

#print axioms Representation.compactInductionCoinvariantIntegral

#print axioms Representation.compactInductionCoinvariantIntegral_surjective

#print axioms Representation.compactInductionCoinvariantIntegral_injective
