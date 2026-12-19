import GaloisForLFunctions.HTGeometry.ConstraintRelativity.RelativeDuality
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExtension

/-!
# The algebra carried by a smallest detector

A finite detector for a datum outside a commutative algebra H is a
quotient stable under H and zero on H. On any smallest detector, each
scalar readout nonzero on the datum generates the entire dual under H.
The image algebra is its own commutant. The detector is the dual of that
algebra, including when H is infinite or the action has a kernel.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
variable {A : Subalgebra k B} {δ : B} {ρ : R →ₐ[k] End k M} {z : Dual k M}

/-- Record a state against all translates of the chosen readout. -/
def record (ρ : R →ₐ[k] End k M) (z : Dual k M) : M →ₗ[k] Dual k R :=
  (show R →ₗ[k] Dual k M from
    { toFun := fun h => z.comp (ρ h)
      map_add' := by
        intro a b
        ext u
        simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
      map_smul' := by
        intro c a
        ext u
        simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply] }).flip

theorem record_apply (ρ : R →ₐ[k] End k M) (z : Dual k M) (u : M) (h : R) :
    record ρ z u h = z (ρ h u) := rfl

theorem translate (ρ : R →ₐ[k] End k M) (z : Dual k M) (u : M) (a b : R) :
    record ρ z (ρ a u) b = record ρ z u (b*a) := by
  rw [record_apply,record_apply,map_mul,Module.End.mul_apply]

/-- Once the records separate states, translating the output gives
all scalar questions about a state. -/
theorem cyclic [FiniteDimensional k M] (hi : Function.Injective (record ρ z))
    (f : Dual k M) : ∃ a, ∀ u, z (ρ a u) = f u := by
  obtain ⟨a,ha⟩ := (LinearMap.flip_injective_iff₂ (B := (record ρ z).flip)).mp hi f
  exact ⟨a,fun u => LinearMap.congr_fun ha u⟩

theorem out_kernel (hi : Function.Injective (record ρ z)) :
    LinearMap.ker (record ρ z).flip = LinearMap.ker ρ.toLinearMap := by
  ext a
  rw [LinearMap.mem_ker,LinearMap.mem_ker,AlgHom.toLinearMap_apply]
  constructor
  · intro ha
    ext u
    apply hi
    rw [LinearMap.zero_apply,map_zero]
    ext b
    rw [translate,mul_comm,← translate,LinearMap.zero_apply]
    exact LinearMap.congr_fun ha (ρ b u)
  · intro h
    ext u
    rw [LinearMap.flip_apply,record_apply,h,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

/-- The detectable functionals on R are exactly the records of states. -/
theorem range [FiniteDimensional k M] (hi : Function.Injective (record ρ z)) :
    LinearMap.range (record ρ z) = (LinearMap.ker ρ.toLinearMap).dualAnnihilator := by
  rw [← out_kernel hi,← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨evalEquiv k M u,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨u,rfl⟩ := (evalEquiv k M).surjective a
    exact ⟨u,rfl⟩

/-- No change to the algebra of operators occurs upon taking the commutant. -/
theorem commutant [FiniteDimensional k M] (hi : Function.Injective (record ρ z)) (L : End k M) :
    (∀ a, L * ρ a = ρ a * L) ↔ ∃ a, ρ a = L := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := cyclic hi (z.comp L)
    refine ⟨a,?_⟩
    ext u
    apply hi
    ext b
    rw [translate,mul_comm,← translate,record_apply,record_apply,ha,LinearMap.comp_apply,
      ← Module.End.mul_apply,h,Module.End.mul_apply]
  · rintro ⟨a,rfl⟩ b
    rw [← map_mul,mul_comm, map_mul]

/-- The linear dimension of the image algebra is the number of states. -/
theorem size [FiniteDimensional k M] (hi : Function.Injective (record ρ z)) :
    finrank k (LinearMap.range ρ.toLinearMap) = finrank k M := by
  have hs := (LinearMap.flip_injective_iff₂ (B := (record ρ z).flip)).mp hi
  rw [← ρ.toLinearMap.quotKerEquivRange.finrank_eq,← out_kernel hi,
    ((record ρ z).flip.quotKerEquivOfSurjective hs).finrank_eq,Subspace.dual_finrank_eq]

theorem faithful [FiniteDimensional k M] [FiniteDimensional k R]
    (hi : Function.Injective (record ρ z)) (he : finrank k R = finrank k M) :
    Function.Injective ρ := by
  have h := ρ.toLinearMap.finrank_range_add_finrank_ker
  rw [size hi,he] at h
  exact (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (show
    finrank k (LinearMap.ker ρ.toLinearMap) = 0 by omega)) : Function.Injective ρ.toLinearMap)

variable {τ : A →ₐ[k] End k M} {q : B →ₗ[k] M}

/-- A linear detector quotient in arbitrary state coordinates. -/
def Detects (τ : A →ₐ[k] End k M) (q : B →ₗ[k] M) (δ : B) :=
  Function.Surjective q ∧ (∀ a : A, q a = 0) ∧ q δ ≠ 0 ∧
    ∀ (a : A) (y : B), q (a.val*y) = τ a (q y)

/-- A smaller record space would itself detect the marked change. -/
theorem minimal [FiniteDimensional k M] (hq : Detects τ q δ)
    (hm : ∀ n, retains (action A) A.toSubmodule δ n → finrank k M ≤ n)
    (hz : z (q δ) ≠ 0) : Function.Injective (record τ z) := by
  let f := (record τ z).comp q
  have hstable : Stable (action A) (LinearMap.ker f) := by
    intro a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    ext b
    change record τ z (q (a.val*x)) b = 0
    rw [hq.2.2.2,translate]
    exact LinearMap.congr_fun hx _
  have he : LinearMap.range f = LinearMap.range (record τ z) := by
    rw [show f = (record τ z).comp q from rfl,LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hq.1,Submodule.map_top]
  haveI : FiniteDimensional k (LinearMap.range f) := by rw [he]; infer_instance
  have hf := Module.Finite.of_surjective f.quotKerEquivRange.symm.toLinearMap
    f.quotKerEquivRange.symm.surjective
  have hd := hm (finrank k (LinearMap.range f)) (by
    refine ⟨_,?_,hstable,?_,hf,
      f.quotKerEquivRange.finrank_eq.le⟩
    · intro a ha
      rw [LinearMap.mem_ker]
      change record τ z (q a) = 0
      rw [show q a = 0 from hq.2.1 ⟨a,ha⟩,map_zero]
    · intro h
      have e := LinearMap.congr_fun (LinearMap.mem_ker.mp h) (1 : A)
      change z (τ 1 (q δ)) = 0 at e
      rw [map_one,Module.End.one_apply] at e
      exact hz e)
  rw [he] at hd
  have h := (record τ z).finrank_range_add_finrank_ker
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  omega

/-- Multipliers descend on every allowed quotient. -/
def quotient (N : Submodule k B) (hs : Stable (action A) N) :
    A →ₐ[k] End k (B ⧸ N) where
  toFun := induced (action A) N hs
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    change N.mkQ (1*y) = N.mkQ y
    rw [one_mul]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    change N.mkQ (a.val*b.val*y) = N.mkQ (a.val*(b.val*y))
    rw [mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    change N.mkQ (0*y) = 0
    rw [zero_mul,map_zero]
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    change N.mkQ ((a.val+b.val)*y) = N.mkQ (a.val*y) + N.mkQ (b.val*y)
    rw [add_mul,map_add]
  commutes' c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := N.mkQ_surjective x
    rw [Algebra.algebraMap_eq_smul_one (A := End k (B ⧸ N)),LinearMap.smul_apply,
      Module.End.one_apply]
    change N.mkQ (algebraMap k B c * y) = c • N.mkQ y
    rw [← Algebra.smul_def,map_smul]

theorem detects_quotient {N : Submodule k B} (ha : A.toSubmodule ≤ N)
    (hs : Stable (action A) N) (hδ : δ ∉ N) :
    Detects (quotient N hs) N.mkQ δ :=
  ⟨N.mkQ_surjective,fun a => (Submodule.Quotient.mk_eq_zero N).mpr (ha a.property),
    fun he => hδ ((Submodule.Quotient.mk_eq_zero N).mp he),fun _ _ => rfl⟩

theorem output (hq : Detects τ q δ) : ∃ z : Dual k M, z (q δ) = 1 := by
  obtain ⟨f,h⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff k (q δ)).mp hq.2.2.1)
  refine ⟨(f (q δ))⁻¹ • f,?_⟩
  rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ h]

/-- In particular, a finite minimum always supplies an actual
representation with separating records. -/
theorem exists_minimum {n : ℕ}
    (hn : ∀ m, retains (action A) A.toSubmodule δ m ↔ n ≤ m) :
    ∃ N : Submodule k B, ∃ τ : A →ₐ[k] End k (B ⧸ N), ∃ z : Dual k (B ⧸ N),
      FiniteDimensional k (B ⧸ N) ∧ finrank k (B ⧸ N) = n ∧
      Detects τ N.mkQ δ ∧ z (N.mkQ δ) = 1 ∧ Function.Injective (record τ z) := by
  obtain ⟨N,ha,hs,hδ,hf,he⟩ := (hn n).mpr le_rfl
  have hq := detects_quotient ha hs hδ
  obtain ⟨z,hz⟩ := output hq
  refine ⟨N,_,z,hf,le_antisymm he ((hn _).mp ⟨N,ha,hs,hδ,hf,le_rfl⟩),hq,hz,?_⟩
  exact minimal hq (fun m hm => he.trans ((hn m).mp hm)) (by rw [hz]; exact one_ne_zero)

end
end HTGeometry.ConstraintRelativity.Detector
