import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CuspidalDiagonalAveraging
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CartanExponentGaps
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IrreducibleOrbitSpan
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothIrreducibleCentralCharacter
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactSubgroupCosets

/-! A smooth irreducible cuspidal representation has finite-dimensional
fixed spaces. Cartan gaps eliminate all but finitely many diagonal
translates modulo the centre. -/

noncomputable section

open Matrix Representation ValuativeRel Topology
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

theorem localDiagPow_const_central (c : ℤ) (g : GL (Fin n) K) :
    Commute (localDiagPow K (fun _ : Fin n => c)) g := by
  show localDiagPow K (fun _ : Fin n => c) * g = g * localDiagPow K (fun _ : Fin n => c)
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, localDiagPow_val]
  exact Matrix.ext fun i j => by rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private theorem bounded_diagonal_mod_center (a : Fin n → ℤ) (C : ℤ)
    (h : ∀ i j, a i < a j + (n : ℤ) * C) :
    ∃ c : ℤ, ∃ b : Fin n → ℤ, a = (fun _ => c) + b ∧ ∀ i, 0 ≤ b i ∧ b i ≤ (n : ℤ) * C := by
  classical
  by_cases hn : Nonempty (Fin n)
  · letI := hn
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ a
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)
    refine ⟨a j, (fun i => a i - a j), ?_, fun i => ?_⟩
    · funext i
      change a i = a j + (a i - a j)
      omega
    · have hmin := hj i (Finset.mem_univ i)
      have hmax := h i j
      change 0 ≤ a i - a j ∧ a i - a j ≤ (n : ℤ) * C
      omega
  · letI := not_nonempty_iff.mp hn
    exact ⟨0, a, funext isEmptyElim, isEmptyElim⟩

open scoped Valued in
theorem localField_secondCountable : SecondCountableTopology K := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  infer_instance

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GL (Fin n) K) V) [ρ.IsIrreducible]

theorem finite_invariants_of_smoothCuspidal (hρ : IsSmoothCuspidal ρ)
    (H : Subgroup (GL (Fin n) K)) (hH : IsOpen (H : Set (GL (Fin n) K))) :
    FiniteDimensional ℂ (invariants (ρ.comp H.subtype)) := by
  classical
  let G := GL (Fin n) K
  let M := Matrix (Fin n) (Fin n) K
  letI : SecondCountableTopology K := localField_secondCountable
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → K))
  letI : SecondCountableTopology Mᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := M)).symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology G := (Units.isEmbedding_embedProduct (M := M)).secondCountableTopology
  let I := localIntegralGL (n := Fin n) K
  letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hn : (H : Set G) ∩ {g : G | ρ g v = v} ∈ 𝓝 (1 : G) :=
    (hH.inter (hρ.1 v)).mem_nhds ⟨H.one_mem, show ρ (1 : G) v = v from by rw [map_one, Module.End.one_apply]⟩
  obtain ⟨r, hr, hr₀, hQ⟩ := exists_localCongruence_subset K hn
  let Q := localCongruence (n := Fin n) K hr
  let hQc := isCompact_localCongruence (n := Fin n) K hr hr₀
  let P := compactFixedProjection ρ hρ.1 Q hQc
  have hvQ : v ∈ (invariants (ρ.comp Q.subtype)) := fun q => (hQ q.2).2
  obtain ⟨R, -, hcoset⟩ := Subgroup.exists_finset_cosetRepresentatives I Q
    (isCompact_localIntegralGL K) (isOpen_localCongruence K hr hr₀)
  have hR (k : G) (hk : k ∈ I) :
      ∃ b ∈ R, ∀ w ∈ (invariants (ρ.comp Q.subtype)), ρ k w = ρ b w := by
    obtain ⟨b, hb, hu⟩ := hcoset k hk
    refine ⟨b, hb, fun w hw => ?_⟩
    have hwu : ρ (b⁻¹ * k) w = w := hw (⟨_, hu⟩ : Q)
    rw [show k = b * (b⁻¹ * k) by rw [mul_inv_cancel_left], map_mul, Module.End.mul_apply, hwu]
  let Vs := R.image fun b => ρ b v
  obtain ⟨C, hC, hvan⟩ := exists_gap_vanishes_compactFixedProjection hρ hr hr₀ Vs
  let N := Fintype.piFinset fun _ : Fin n => Finset.Icc 0 ((n : ℤ) * C)
  let U := (R ×ˢ (N ×ˢ R)).image fun x => ρ x.1 (P (ρ (localDiagPow K x.2.1) (ρ x.2.2 v)))
  let Z := Subgroup.center G
  obtain ⟨ω, _, hω⟩ := exists_smooth_centralCharacter ρ hρ.1 Z.subtype continuous_subtype_val
    (fun z g => ((Subgroup.mem_center_iff.mp z.2) g).symm)
  let centerDiag (c : ℤ) : Z := ⟨localDiagPow K (fun _ : Fin n => c),
    Subgroup.mem_center_iff.mpr fun g => (localDiagPow_const_central c g).eq.symm⟩
  have hscalar (c : ℤ) (u : V) :
      ρ (localDiagPow K (fun _ : Fin n => c)) u = (ω (centerDiag c) : ℂ) • u :=
    hω (centerDiag c) u
  have hspan (g : G) : P (ρ g v) ∈ Submodule.span ℂ (U : Set V) := by
    obtain ⟨a, _, k₁, hk₁, k₂, hk₂, hg⟩ := exists_localCartan K g
    obtain ⟨b₁, hb₁, hb₁act⟩ := hR k₁ hk₁
    obtain ⟨b₂, hb₂, hb₂act⟩ := hR k₂ hk₂
    have hcomm (w : V) : P (ρ k₁ w) = ρ k₁ (P w) :=
      compactFixedProjection_normalizer ρ hρ.1 Q hQc
        (fun _ hx => integral_conj_mem_localCongruence K hk₁ hx)
        (fun x hx => by simpa only [inv_inv] using
          integral_conj_mem_localCongruence K (I.inv_mem hk₁) hx) w
    let w := ρ b₂ v
    have hw : w ∈ Vs := Finset.mem_image_of_mem _ hb₂
    have he : P (ρ g v) = ρ b₁ (P (ρ (localDiagPow K a) w)) := by
      rw [hg, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb₂act v hvQ]
      change P (ρ k₁ (ρ (localDiagPow K a) w)) = _
      rw [hcomm, hb₁act _ (compactFixedProjection_fixed ρ hρ.1 Q hQc _)]
    rw [he]
    rcases gap_or_bounded (β := fun _ : Fin n => (0 : ℕ)) a hC with
      ⟨θ, _, ⟨i, hiw, hi⟩, ⟨j, _, hj⟩, hg⟩ | hbd
    · rw [show P (ρ (localDiagPow K a) w) = 0 from
        hvan a θ ⟨i, hi⟩ ⟨j, hj⟩ (fun x hx => hg x hiw hx) w hw, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨c, b, hab, hb⟩ := bounded_diagonal_mod_center a C (fun i j => hbd i j rfl)
      have hbN : b ∈ N := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hb i)
      rw [hab, localDiagPow_add, map_mul, Module.End.mul_apply, hscalar, P.map_smul, map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨(b₁, b, b₂), Finset.mem_product.mpr
        ⟨hb₁, Finset.mem_product.mpr ⟨hbN, hb₂⟩⟩, rfl⟩
  have hP : (invariants (ρ.comp Q.subtype)) ≤ Submodule.span ℂ (U : Set V) := by
    intro x hx
    have he : P x = x := compactFixedProjection_eq_self ρ hρ.1 Q hQc hx
    have htop := Representation.orbit_span_eq_top ρ hv
    have hmap : Submodule.map P (Submodule.span ℂ (Set.range fun g => ρ g v)) ≤
        Submodule.span ℂ (U : Set V) := by
      rw [Submodule.map_span]
      exact Submodule.span_le.mpr (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hspan g)
    exact hmap ⟨x, htop.symm ▸ Submodule.mem_top, he⟩
  have hHsub : (invariants (ρ.comp H.subtype)) ≤ (invariants (ρ.comp Q.subtype)) :=
    fun _ hx q => hx ⟨q.val, (hQ q.2).1⟩
  letI : FiniteDimensional ℂ (Submodule.span ℂ (U : Set V)) :=
    FiniteDimensional.span_of_finite ℂ U.finite_toSet
  exact Submodule.finiteDimensional_of_le (hHsub.trans hP)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.finite_invariants_of_smoothCuspidal
