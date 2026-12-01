import Mathlib.Tactic.Group
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitCompactInductionFibreIntegral
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCompactAveragingRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactOpenInvariantUnderCompactAction

/-! If every fibre integral vanishes, one compact kernel average
annihilates the inducing function. A compact cover of the projected
support lets finitely many fibre averages control all fibres. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] [IsTopologicalGroup M] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V) (f : G →* M)
    (s : M →* G) (hs : Function.LeftInverse f s)
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hsec : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)
    (K₀ : CompactOpenSubgroup f.ker)
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ K : CompactOpenSubgroup f.ker, C ⊆ K.val)

private abbrev compactSmoothSpace := (coind P.subtype ρ).smoothVectors
private abbrev compactSpace := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(compactSmoothSpace P ρ) :=
  Submodule.addCommGroup (compactSmoothSpace P ρ)

local instance : AddCommGroup ↥(compactSpace P ρ) :=
  Submodule.addCommGroup (compactSpace P ρ)


private abbrev fibreKernelGroup := cellIntersection P f.ker 1
private abbrev fibreKernelRep := ρ.comp (cellIntersectionToLeft P f.ker 1)

private theorem isClosed_fibreKernelGroup (hP : IsClosed (P : Set G)) :
    IsClosed (fibreKernelGroup P f : Set f.ker) := by
  have he : (fibreKernelGroup P f : Set f.ker) = Subtype.val ⁻¹' (P : Set G) := by
    ext k
    change (1 * k.val * 1⁻¹ ∈ P) ↔ k.val ∈ P
    rw [one_mul, inv_one, mul_one]
  rw [he]
  exact hP.preimage continuous_subtype_val

private theorem smooth_fibreKernelRep (hρ : ∀ v : V, IsOpen {g : P | ρ g v = v}) (v : V) :
    IsOpen {g : fibreKernelGroup P f | fibreKernelRep P ρ f g v = v} := by
  let j := cellIntersectionToLeft P f.ker 1
  have hj : Continuous j :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const).subtype_mk _
  exact (hρ v).preimage hj

private theorem compactInduction_eq_zero_of_fibre_cover
    (J : CompactOpenSubgroup M) (T : Finset M) (v : compactSpace P ρ)
    (hfix : ∀ j : J.val.toSubgroup, compactInduction P ρ (s j.val) v = v)
    (hzero : ∀ m : T, compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec
      (compactInduction P ρ (s m.val) v) = 0)
    (hcover : ∀ g : G, v.val.val.val g ≠ 0 →
      ∃ (p : P) (m : T) (j : J.val.toSubgroup), f g = f p.val * (m.val * j.val)) :
    v = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change v.val.val.val g = 0
  by_contra hg
  obtain ⟨p, m, j, hproj⟩ := hcover g hg
  let n : f.ker := ⟨p.val⁻¹ * g * (s m.val * s j.val)⁻¹, by
    change f (p.val⁻¹ * g * (s m.val * s j.val)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, hs, hs, hproj]
    group⟩
  have he : g = p.val * ((n.val * s m.val) * s j.val) := by
    change g = p.val * (((p.val⁻¹ * g * (s m.val * s j.val)⁻¹) * s m.val) * s j.val)
    group
  have hj : v.val.val.val ((n.val * s m.val) * s j.val) = v.val.val.val (n.val * s m.val) := by
    exact congrArg (fun v => v.val.val.val (n.val * s m.val)) (hfix j)
  have hv := congrArg (fun v => v.val.val.val n) (hzero m)
  change v.val.val.val ((1 * n.val) * s m.val) = 0 at hv
  rw [one_mul] at hv
  apply hg
  rw [he]
  have hp : v.val.val.val (p.val * ((n.val * s m.val) * s j.val)) =
      ρ p (v.val.val.val ((n.val * s m.val) * s j.val)) :=
    smoothInduction_equivariance P.subtype ρ v.val p _
  exact hp.trans ((congrArg (ρ p) (hj.trans hv)).trans (map_zero _))

theorem compactInductionFibreIntegral_mk_eq_zero
    (J₀ : CompactOpenSubgroup M)
    (hρ : ∀ v : V, IsOpen {g : P | ρ g v = v})
    (u : compactSpace P ρ)
    (hu : compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u = 0) :
    Coinvariants.mk (kernelRestrictionRepresentation (V := compactSpace P ρ)
      f (compactInduction P ρ)) u = 0 := by
  classical
  let σ : Representation ℂ G (compactSpace P ρ) := compactInduction P ρ
  let hσ := smooth_subrepresentation (V := compactSmoothSpace P ρ) (smoothInduction P.subtype ρ)
    (compactInductionSubrepresentation P ρ) (smooth_smoothInduction P.subtype ρ)
  let τ := kernelRestrictionRepresentation f σ
  let hτ := smooth_kernelRestrictionRepresentation f σ hσ
  let U : Representation ℂ M _ := σ.comp s
  let Js := U.vectorStabilizer u
  have hJs : IsOpen (Js : Set M) := (hσ u).preimage hsec
  let J : CompactOpenSubgroup M :=
    ⟨⟨J₀.val.toSubgroup ⊓ Js, J₀.val.isOpen'.inter hJs⟩, J₀.2.inter_right (Js.isClosed_of_isOpen hJs)⟩
  obtain ⟨D, hcD, hD⟩ := (show u.val ∈ compactInductionSupport P ρ from u.2)
  let O (m : M) : Set M := (fun x => m⁻¹ * x) ⁻¹' (J.val : Set M)
  have hO (m : M) : IsOpen (O m) := J.val.isOpen'.preimage (continuous_const.mul continuous_id)
  have hcov : f '' D ⊆ ⋃ m : M, O m := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, by change x⁻¹ * x ∈ J.val; rw [inv_mul_cancel]; exact one_mem _⟩
  obtain ⟨T, hT⟩ := (hcD.image hf).elim_finite_subcover O hO hcov
  let A := fibreKernelGroup P f
  let β : Representation ℂ A V := fibreKernelRep P ρ f
  let R := compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec
  let w (m : M) := R (σ (s m) u)
  let ν : Representation ℂ f.ker (compactSpace A β) := compactInduction A β
  let hν := smooth_subrepresentation (V := compactSmoothSpace A β) (smoothInduction A.subtype β)
    (compactInductionSubrepresentation A β) (smooth_smoothInduction A.subtype β)
  have hzero (m : M) : Coinvariants.mk ν (w m) = 0 := by
    apply compactInductionCoinvariantIntegral_injective A β K₀ cofinal
      (isClosed_fibreKernelGroup P f hP) (smooth_fibreKernelRep P ρ f hρ)
    rw [map_zero, compactInductionCoinvariantIntegral, Coinvariants.lift_mk]
    exact congrFun hu m
  choose C hC using fun m : T => exists_compactOpen_projection_eq_zero_of_coinvariant_mk_eq_zero
    ν hν cofinal (w m.val) (hzero m.val)
  let B (m : T) : CompactOpenSubgroup f.ker := conjugateKernelCompactOpen f (s m.val)⁻¹ (C m)
  obtain ⟨K, hK⟩ := cofinal (⋃ m : T, (B m).val : Set f.ker)
    (isCompact_iUnion (fun m : T => (B m).2))
  let I : J.val.toSubgroup →* MulAut f.ker := (kernelConjugationHom f).comp (s.comp J.val.toSubgroup.subtype)
  letI : CompactSpace J.val.toSubgroup := isCompact_iff_compactSpace.mp J.2
  have hI : Continuous (fun x : J.val.toSubgroup × f.ker => I x.1 x.2) := by
    have hc : Continuous (fun x : J.val.toSubgroup × f.ker => s x.1.val) :=
      hsec.comp (continuous_subtype_val.comp continuous_fst)
    exact ((hc.mul (continuous_subtype_val.comp continuous_snd)).mul hc.inv).subtype_mk _
  obtain ⟨L, hKL, hL⟩ := exists_invariant_compactOpen_enlargement I hI cofinal K
  let u' := compactFixedProjection τ hτ L.val.toSubgroup L.2 u
  have hJ (j : J.val.toSubgroup) : σ (s j.val) u' = u' := by
    have he := compactFixedProjection_translateKernel f σ hσ (s j.val) L u
    have hsub : (conjugateKernelCompactOpen f (s j.val) L).val.toSubgroup = L.val.toSubgroup := hL j
    have hL' : conjugateKernelCompactOpen f (s j.val) L = L :=
      Subtype.ext (OpenSubgroup.ext fun x => Iff.of_eq (congrArg (fun H : Subgroup f.ker => x ∈ H) hsub))
    change σ (s j.val) u' = _ at he
    rw [hL', show σ (s j.val) u = u from j.2.2] at he
    exact he
  have hzeroT (m : T) : R (σ (s m.val) u') = 0 := by
    let L' := conjugateKernelCompactOpen f (s m.val) L
    have hsub : (C m).val.toSubgroup ≤ L'.val.toSubgroup := by
      intro k hk
      let x := (kernelConjugation f (s m.val)⁻¹) k
      have hx : x ∈ (B m).val := ⟨k, hk, rfl⟩
      refine ⟨x, hKL (hK (Set.mem_iUnion.mpr ⟨m, hx⟩)), Subtype.ext ?_⟩
      change s m.val * ((s m.val)⁻¹ * k.val * ((s m.val)⁻¹)⁻¹) * (s m.val)⁻¹ = k.val
      group
    have hr (k : f.ker) (v : compactSpace P ρ) : R (σ k.val v) = ν k (R v) :=
      compactInductionRestrictKernel_act P ρ f s hs hP hf hsec hPsec v k
    exact translatedCompactKernelAverage_map_eq_zero
      (V := compactSpace P ρ) (W := compactSpace A β)
      f σ ν hσ hν R hr (s m.val) L (C m) hsub u (hC m)
  have hzero' : u' = 0 := by
    apply compactInduction_eq_zero_of_fibre_cover P ρ f s hs hP hf hsec hPsec J T u' hJ hzeroT
    intro g hg
    let e : compactSpace P ρ →ₗ[ℂ] V :=
      ⟨⟨fun v => v.val.val.val g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hnon : ∃ k : L.val.toSubgroup, u.val.val.val (g * k.val.val) ≠ 0 := by
      by_contra! h
      exact hg (compactFixedProjection_evaluation_eq_zero_of_orbit τ hτ _ L.2 e u h)
    obtain ⟨k, hk⟩ := hnon
    obtain ⟨p, d, hd, hgd⟩ := hD _ hk
    have hproj : f g = f p.val * f d := by
      have he := congrArg f hgd
      rwa [map_mul, map_mul, show f k.val.val = 1 from k.val.2, mul_one] at he
    obtain ⟨m, hm, hmj⟩ := Set.mem_iUnion₂.mp (hT (show f d ∈ f '' D from ⟨d, hd, rfl⟩))
    let j : J.val.toSubgroup := ⟨m⁻¹ * f d, hmj⟩
    refine ⟨p, ⟨m, hm⟩, j, ?_⟩
    change f g = f p.val * (m * (m⁻¹ * f d))
    rw [mul_inv_cancel_left, hproj]
  have hmk := compactFixedProjection_mk τ hτ L.val.toSubgroup L.2 u
  exact hmk.symm.trans ((congrArg (Coinvariants.mk τ) hzero').trans (map_zero _))

end Representation

#print axioms Representation.compactInductionFibreIntegral_mk_eq_zero
