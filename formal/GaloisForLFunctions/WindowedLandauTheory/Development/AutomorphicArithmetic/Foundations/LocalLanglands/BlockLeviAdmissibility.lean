import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.BlockLeviCuspidalAveraging
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactSubgroupCosets

/-! Compact averaging and the block Cartan decomposition prove admissibility
for smooth irreducible cuspidal representations of the block-diagonal Levi. -/

noncomputable section

open Matrix Representation ValuativeRel Topology
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n m : ℕ} {d : Fin m → ℕ} (e : (Σ j : Fin m, Fin (d j)) ≃ Fin n)

local notation "L" => BlockLeviGroup (K := K) e

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (BlockLeviGroup (K := K) e) V) [ρ.IsIrreducible]

theorem finite_invariants_of_smoothLeviCuspidal (hρ : IsSmoothLeviCuspidal (K := K) e ρ)
    (H : Subgroup L) (hH : IsOpen (H : Set L)) :
    FiniteDimensional ℂ (invariants (ρ.comp H.subtype)) := by
  classical
  let M := Matrix (Fin n) (Fin n) K
  letI : SecondCountableTopology K := localField_secondCountable
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → K))
  letI : SecondCountableTopology Mᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := M)).symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology (GL (Fin n) K) :=
    (Units.isEmbedding_embedProduct (M := M)).secondCountableTopology
  letI : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hn : (H : Set L) ∩ {g : L | ρ g v = v} ∈ 𝓝 (1 : L) :=
    (hH.inter (hρ.1 v)).mem_nhds ⟨H.one_mem, show ρ (1 : L) v = v from by rw [map_one, Module.End.one_apply]⟩
  obtain ⟨r, hr, hr₀, hQ⟩ := exists_localCongruence_subgroupOf_subset L hn
  let Q := (localCongruence (n := Fin n) K hr).subgroupOf L
  have hL : IsClosed (L : Set (GL (Fin n) K)) := isClosed_blockLeviGroup e
  let hQc := isCompact_localCongruence_subgroupOf L hL hr hr₀
  let P := compactFixedProjection ρ hρ.1 Q hQc
  let I := (localIntegralGL K).subgroupOf L
  have hvQ : v ∈ invariants (ρ.comp Q.subtype) := fun q => (hQ q.2).2
  obtain ⟨R, -, hR⟩ := Subgroup.exists_finset_cosetRepresentatives I Q
    (isCompact_localIntegralGL_subgroupOf L hL) (isOpen_localCongruence_subgroupOf L hr hr₀)
  have hrep (k : L) (hk : k ∈ I) :
      ∃ b ∈ R, ∀ w ∈ invariants (ρ.comp Q.subtype), ρ k w = ρ b w := by
    obtain ⟨b, hb, hbk⟩ := hR k hk
    refine ⟨b, hb, fun w hw => ?_⟩
    have he : ρ (b⁻¹ * k) w = w := hw ⟨_, hbk⟩
    rw [show k = b * (b⁻¹ * k) by rw [mul_inv_cancel_left], map_mul, Module.End.mul_apply, he]
  let Vs := R.image (fun b => ρ b v)
  obtain ⟨C, hC, hvan⟩ := exists_leviGap_vanishes_compactFixedProjection e hρ hr hr₀ Vs
  let N := Fintype.piFinset fun _ : Fin n => Finset.Icc 0 ((n : ℤ) * C)
  let U := (R ×ˢ (N ×ˢ R)).image fun x => ρ x.1 (P (ρ (leviDiagPow e x.2.1) (ρ x.2.2 v)))
  let Z := Subgroup.center L
  obtain ⟨ω, _, hω⟩ := exists_smooth_centralCharacter ρ hρ.1 Z.subtype continuous_subtype_val
    (fun z g => ((Subgroup.mem_center_iff.mp z.2) g).symm)
  let centerDiag (c : Fin m → ℤ) : Z :=
    ⟨leviDiagPow e (fun i => c (e.symm i).1), leviDiagPow_block_const_mem_center e c⟩
  have hscalar (c : Fin m → ℤ) (u : V) :
      ρ (leviDiagPow e (fun i => c (e.symm i).1)) u = (ω (centerDiag c) : ℂ) • u :=
    hω (centerDiag c) u
  have hspan (g : L) : P (ρ g v) ∈ Submodule.span ℂ (U : Set V) := by
    obtain ⟨a, g₁, g₂, hg₁, hg₁i, hg₂, hg₂i, hg⟩ := exists_localBlockCartan e g.2
    let k₁ : L := ⟨g₁, hg₁⟩
    let k₂ : L := ⟨g₂, hg₂⟩
    have hact : g = k₁ * leviDiagPow e a * k₂ := Subtype.ext hg
    obtain ⟨b₁, hb₁, hab₁⟩ := hrep k₁ hg₁i
    obtain ⟨b₂, hb₂, hab₂⟩ := hrep k₂ hg₂i
    have hcomm (w : V) : P (ρ k₁ w) = ρ k₁ (P w) :=
      compactFixedProjection_normalizer ρ hρ.1 Q hQc
        (fun u hu => integral_conj_mem_localCongruence K (hr := hr) hg₁i hu)
        (fun u hu => by
          have hk : g₁⁻¹ ∈ localIntegralGL K := (localIntegralGL K).inv_mem hg₁i
          change g₁⁻¹ * u.val * g₁ ∈ localCongruence K hr
          have hmem := integral_conj_mem_localCongruence K (hr := hr) hk
            (show u.val ∈ localCongruence K hr from hu)
          rwa [inv_inv] at hmem) w
    let w := ρ b₂ v
    have hw : w ∈ Vs := Finset.mem_image_of_mem _ hb₂
    have he : P (ρ g v) = ρ b₁ (P (ρ (leviDiagPow e a) w)) := by
      rw [hact, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hab₂ v hvQ]
      change P (ρ k₁ (ρ (leviDiagPow e a) w)) = _
      rw [hcomm, hab₁ _ (compactFixedProjection_fixed ρ hρ.1 Q hQc _)]
    rw [he]
    rcases gap_or_bounded (β := fun i => (e.symm i).1) a hC with
      ⟨θ, b, ⟨i, hi, hiθ⟩, ⟨j, hj, hjθ⟩, hgap⟩ | hbd
    · have h₀ : P (ρ (leviDiagPow e a) w) = 0 :=
        hvan a θ b ⟨i, congrArg Fin.val hi, hiθ⟩ ⟨j, congrArg Fin.val hj, hjθ⟩
          (fun x hx => hgap x (Fin.ext hx)) w hw
      rw [h₀, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨c, b, hab, hb⟩ := bounded_exponents_mod_block_center e a C
        (fun i j hij => hbd i j (Fin.ext hij))
      have hbN : b ∈ N := Fintype.mem_piFinset.mpr
        (fun i => Finset.mem_Icc.mpr (hb i))
      rw [hab, leviDiagPow_add, map_mul, Module.End.mul_apply, hscalar, P.map_smul, map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨(b₁, b, b₂),
        Finset.mem_product.mpr ⟨hb₁, Finset.mem_product.mpr ⟨hbN, hb₂⟩⟩, rfl⟩
  have hP : invariants (ρ.comp Q.subtype) ≤ Submodule.span ℂ (U : Set V) := by
    intro x hx
    have htop := Representation.orbit_span_eq_top ρ hv
    have hmap : Submodule.map P (Submodule.span ℂ (Set.range fun g => ρ g v)) ≤
        Submodule.span ℂ (U : Set V) := by
      rw [Submodule.map_span]
      exact Submodule.span_le.mpr (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hspan g)
    exact hmap ⟨x, htop.symm ▸ Submodule.mem_top, compactFixedProjection_eq_self ρ hρ.1 Q hQc hx⟩
  have hHQ : invariants (ρ.comp H.subtype) ≤ invariants (ρ.comp Q.subtype) :=
    fun _ hx q => hx ⟨q.val, (hQ q.2).1⟩
  letI : FiniteDimensional ℂ (Submodule.span ℂ (U : Set V)) :=
    FiniteDimensional.span_of_finite ℂ U.finite_toSet
  exact Submodule.finiteDimensional_of_le (hHQ.trans hP)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.finite_invariants_of_smoothLeviCuspidal
