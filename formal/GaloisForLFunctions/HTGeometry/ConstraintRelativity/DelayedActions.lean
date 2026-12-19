import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExtension
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ConfigurationMinimum

/-!
# A filtered algebra read off from subspaces with one operator

For Pᵢ ⊆ M and T preserving the Pᵢ, ask which lists of scalars aᵢ
can be realized by one endomorphism acting as aᵢ Tⁿ on Pᵢ. These
spaces increase with n and multiplication adds orders. They can
be computed by testing linear relations among the Pᵢ.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

variable {M H' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup H'] [Module k H']
    {P : ι → Submodule k M} {T : End k M} {m n : ℕ} {a b : ι → k}

def level (T : End k M) (P : ι → Submodule k M) (n : ℕ) : Submodule k (ι → k) where
  carrier := {a | ∃ F : End k M, ∀ i, ∀ u ∈ P i, F u = a i • (T^n) u}
  zero_mem' := ⟨0,fun i u _ => by rw [LinearMap.zero_apply,Pi.zero_apply,zero_smul]⟩
  add_mem' := by
    rintro a b ⟨F,hF⟩ ⟨G,hG⟩
    exact ⟨F+G,fun i u hu => by rw [LinearMap.add_apply,hF i u hu,hG i u hu,
      Pi.add_apply,add_smul]⟩
  smul_mem' := by
    rintro c a ⟨F,hF⟩
    exact ⟨c • F,fun i u hu => by rw [LinearMap.smul_apply,hF i u hu,
      Pi.smul_apply,smul_eq_mul,mul_smul]⟩

theorem level_one (T : End k M) (P : ι → Submodule k M) (n : ℕ) :
    (1 : ι → k) ∈ level T P n :=
  ⟨T^n,fun _ _ _ => (one_smul k _).symm⟩

theorem level_mono (T : End k M) (P : ι → Submodule k M) : Monotone (level T P) := by
  intro m n h a ha
  obtain ⟨F,hF⟩ := ha
  refine ⟨(T^(n-m))*F,fun i u hu => ?_⟩
  rw [End.mul_apply,hF i u hu,map_smul,← End.mul_apply,← pow_add,Nat.sub_add_cancel h]

def Invariant (T : End k M) (P : ι → Submodule k M) :=
  ∀ i, ∀ u ∈ P i, T u ∈ P i

theorem Invariant.pow (h : Invariant T P) (n : ℕ) : Invariant (T^n) P := by
  induction n with
  | zero => intro i u hu;rw [pow_zero,End.one_apply];exact hu
  | succ n ih =>
    intro i u hu
    rw [pow_succ',End.mul_apply]
    exact h i _ (ih i u hu)

theorem level_mul (h : Invariant T P) (ha : a ∈ level T P m) (hb : b ∈ level T P n) :
    a*b ∈ level T P (m+n) := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  refine ⟨F*G,fun i u hu => ?_⟩
  rw [End.mul_apply,hG i u hu,map_smul,hF i _ (h.pow n i u hu),smul_smul,
    mul_comm (b i),Pi.mul_apply,pow_add,End.mul_apply]

theorem level_top (h : T^n = 0) (P : ι → Submodule k M) : level T P n = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  exact fun _ => ⟨0,fun _ _ _ => by rw [h,LinearMap.zero_apply,smul_zero]⟩

/-- A change of state basis preserving the subspaces and the common
operator respects all levels, even if the sites are unlabelled. -/
theorem level_transport {κ : Type*} {Q : κ → Submodule k H'} {S : End k H'}
    {e : M ≃ₗ[k] H'} {σ : κ ≃ ι} (he : Identifies e T (fun i => P (σ i)) S Q)
    (ha : a ∈ level T P n) : a ∘ σ ∈ level S Q n := by
  obtain ⟨F,hF⟩ := ha
  have hp (u : M) (j : ℕ) : e ((T^j) u) = (S^j) (e u) := by
    induction j with
    | zero => rw [pow_zero,pow_zero,End.one_apply,End.one_apply]
    | succ j ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,he.1,ih]
  refine ⟨e.toLinearMap.comp (F.comp e.symm.toLinearMap),?_⟩
  intro i v
  obtain ⟨u,rfl⟩ := e.surjective v
  intro hu
  change e (F (e.symm (e u))) = _
  rw [LinearEquiv.symm_apply_apply,hF _ _ ((he.2 i u).mpr hu),map_smul,hp]
  rfl

section
variable [Fintype ι]

def linearCombination (P : ι → Submodule k M) (T : End k M) (a : ι → k) :
    ((i : ι) → P i) →ₗ[k] M where
  toFun v := ∑ i, a i • T (v i).val
  map_add' v w := by
    simp only [Pi.add_apply,Submodule.coe_add,map_add,smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply,Submodule.coe_smul,map_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem single_input [DecidableEq ι] (P : ι → Submodule k M)
    (T : End k M) (a : ι → k) (i : ι) (u : P i) :
    linearCombination P T a (Pi.single i u) = a i • T u.val := by
  change ∑ j, a j • T (Pi.single (M := fun l => ↥(P l)) i u j).val = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,Submodule.coe_zero,map_zero,smul_zero]

theorem relations :
    a ∈ level T P n ↔ ∀ v : (i : ι) → P i, (∑ i, (v i).val) = 0 →
      ∑ i, a i • (T^n) (v i).val = 0 := by
  classical
  constructor
  · rintro ⟨F,hF⟩ v hv
    rw [← map_zero F,← hv,map_sum]
    exact Finset.sum_congr rfl fun i _ => (hF i _ (v i).property).symm
  · intro h
    obtain ⟨F,hF,_⟩ := extend_readout (f := linearCombination P 1 1)
      (N := ⊥) (q := linearCombination P (T^n) a) (fun v hv => by
        apply h v
        rw [Submodule.mem_bot] at hv
        change (∑ i, (1 : k) • (1 : End k M) (v i).val) = 0 at hv
        simpa only [one_smul,End.one_apply] using hv)
    refine ⟨F,fun i u hu => ?_⟩
    have he := hF (Pi.single i (⟨u,hu⟩ : P i))
    rwa [single_input,single_input,End.one_apply,Pi.one_apply,one_smul] at he
end

/-- Pairwise intersections give necessary equalities. -/
theorem agreement (ha : a ∈ level T P n) {i j : ι} {v : M}
    (hi : v ∈ P i) (hj : v ∈ P j) (hv : (T^n) v ≠ 0) : a i = a j := by
  obtain ⟨F,hF⟩ := ha
  have h : (a i - a j) • (T^n) v = 0 := by
    rw [sub_smul,← hF i v hi,← hF j v hj,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv)

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
