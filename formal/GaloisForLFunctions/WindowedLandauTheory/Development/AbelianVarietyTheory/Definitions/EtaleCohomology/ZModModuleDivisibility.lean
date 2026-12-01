import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! In a flat or injective module over ZMod Q, the kernel of multiplication
by one factor of Q is the image of multiplication by the other factor. -/

noncomputable section

open CategoryTheory

namespace GlobalTheory.EtC

private theorem zmod_dvd_of_mul_eq_zero (Q q e : ℕ) [NeZero Q] (hQ : q * e = Q) (r : ZMod Q)
    (hr : (e : ZMod Q) * r = 0) : ∃ s : ZMod Q, r = (q : ZMod Q) * s := by
  have he : e ≠ 0 := by
    rintro rfl; exact NeZero.ne Q (by rw [← hQ, mul_zero])
  have h1 : ((e * r.val : ℕ) : ZMod Q) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact hr
  rw [ZMod.natCast_eq_zero_iff] at h1
  have h2 : e * q ∣ e * r.val := by rw [mul_comm e q, hQ]; exact h1
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero he) h2
  refine ⟨t, ?_⟩
  rw [← ZMod.natCast_zmod_val r, ht]; push_cast; ring

theorem flat_dvd (Q q e : ℕ) [NeZero Q] (hQ : q * e = Q) (N : Type*) [AddCommGroup N]
    [Module (ULift.{1} (ZMod Q)) N] [Module.Flat (ULift.{1} (ZMod Q)) N] (n : N) (hn : e • n = 0) :
    ∃ n' : N, n = q • n' := by
  have hs : ∑ _i : Unit, (e : ULift.{1} (ZMod Q)) • n = 0 := by
    simpa [Nat.cast_smul_eq_nsmul] using hn
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => (e : ULift.{1} (ZMod Q))) (x := fun _ : Unit => n) hs
  have hb : ∀ j, ∃ s : ZMod Q, (a () j).down = (q : ZMod Q) * s := fun j => by
    refine zmod_dvd_of_mul_eq_zero Q q e hQ _ ?_
    have := congrArg ULift.down (ha j)
    simpa using this
  choose s hs using hb
  refine ⟨∑ j, (ULift.up (s j) : ULift.{1} (ZMod Q)) • y j, ?_⟩
  rw [show n = ∑ j, a () j • y j from hx (), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod Q)), smul_smul]
  congr 1
  apply ULift.ext
  simp [hs j]

theorem div_of_injective (q : ℕ) [NeZero q] (N : ModuleCat.{1} (ULift.{1} (ZMod q))) [Injective N] :
    ∀ d e : ℕ, d * e = q → ∀ x : N, d • x = 0 → ∃ y : N, x = e • y := by
  intro d e hde x hx
  let R := ULift.{1} (ZMod q)
  let I : Submodule R R := Submodule.span R {(d : R)}
  have hI : I ≤ LinearMap.ker (LinearMap.lsmul R R (e : R)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change (e : R) • (d : R) = 0
    rw [smul_eq_mul, ← Nat.cast_mul, mul_comm, hde]
    ext; simp
  have hJ : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R N x) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change (d : R) • x = 0
    rw [Nat.cast_smul_eq_nsmul, hx]
  let i : (R ⧸ I) →ₗ[R] R := I.liftQ _ hI
  let f : (R ⧸ I) →ₗ[R] N := I.liftQ _ hJ
  have hmono : Mono (ModuleCat.ofHom i) := by
    rw [ModuleCat.mono_iff_injective]
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro r hr
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I r
    rw [LinearMap.mem_ker] at hr
    change (e : R) • r = 0 at hr
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    obtain ⟨c, hc⟩ := zmod_dvd_of_mul_eq_zero q d e hde r.down (by
      have := congrArg ULift.down hr
      rw [smul_eq_mul, ULift.mul_down, ULift.down_natCast] at this
      exact this)
    rw [Submodule.mem_span_singleton]
    refine ⟨ULift.up c, ?_⟩
    apply ULift.down_injective
    rw [hc]
    change (ULift.up c * (d : R)).down = _
    rw [ULift.mul_down, ULift.down_natCast, mul_comm]
  let g := Injective.factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom i)
  have hg := Injective.comp_factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom i)
  refine ⟨g.hom 1, ?_⟩
  have h2 := congrArg (fun φ => φ.hom (Submodule.Quotient.mk (p := I) (1 : R))) hg
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h2
  have hi1 : i (Submodule.Quotient.mk 1) = (e : R) := by
    simp only [i]
    erw [Submodule.liftQ_apply]
    simp
  have hf1 : f (Submodule.Quotient.mk 1) = x := by
    simp only [f]
    erw [Submodule.liftQ_apply]
    simp
  rw [hi1, hf1] at h2
  rw [← h2, ← Nat.cast_smul_eq_nsmul R, ← map_smul, smul_eq_mul, mul_one]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.flat_dvd
#print axioms GlobalTheory.EtC.div_of_injective
