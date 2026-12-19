import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ControlConfiguration

/-!
# Comparing embedded laws using only states

In each detector keep one linear operator and the family of subspaces
supplied by single sites. If this control generates all local algebras
and both marked discrepancies are erased by every nonzero ambient
ideal, a linear intertwiner taking the larger law's subspaces onto
the smaller law's exists exactly for inclusion. The quantifier is
over one map for the whole family.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

variable {M P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]

def Projects (S : End k M) (X : ι → Submodule k M) (T : End k P) (Y : ι → Submodule k P) :=
  ∃ f : M →ₗ[k] P, (∀ u, f (S u) = T (f u)) ∧ ∀ i, (X i).map f = Y i

def Identifies (e : M ≃ₗ[k] P) (S : End k M) (X : ι → Submodule k M)
    (T : End k P) (Y : ι → Submodule k P) :=
  (∀ u, e (S u) = T (e u)) ∧ ∀ i u, u ∈ X i ↔ e u ∈ Y i

section
variable {M' P' : Type*} [AddCommGroup M'] [Module k M'] [AddCommGroup P'] [Module k P']
  {S : End k M} {X : ι → Submodule k M} {T : End k P} {Y : ι → Submodule k P}
  {S' : End k M'} {X' : ι → Submodule k M'} {T' : End k P'} {Y' : ι → Submodule k P'}
  {e : M ≃ₗ[k] M'} {g : P ≃ₗ[k] P'}

theorem Identifies.reverse (he : Identifies e S X S' X') :
    Identifies e.symm S' X' S X := by
  constructor
  · intro u
    apply e.injective
    rw [he.1,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · intro i u
    rw [he.2,LinearEquiv.apply_symm_apply]

theorem Identifies.projects (he : Identifies e S X S' X') : Projects S X S' X' := by
  refine ⟨e.toLinearMap,he.1,?_⟩
  intro i
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map,← he.2]
  exact ⟨fun ⟨u,hu,h⟩ => e.injective h ▸ hu,fun h => ⟨x,h,rfl⟩⟩

theorem Projects.exchange (h : Projects S X T Y) (he : Identifies e S X S' X')
    (hg : Identifies g T Y T' Y') : Projects S' X' T' Y' := by
  obtain ⟨f,hf,hp⟩ := h
  let L := g.toLinearMap.comp (f.comp e.symm.toLinearMap)
  refine ⟨L,?_,?_⟩
  · intro v
    change g (f (e.symm (S' v))) = T' (g (f (e.symm v)))
    rw [he.reverse.1,hf,hg.1]
  · intro i
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      apply (hg.2 i _).mp
      rw [← hp]
      exact ⟨e.symm u,(he.reverse.2 i u).mp hu,rfl⟩
    · intro hy
      obtain ⟨u,rfl⟩ := g.surjective y
      have hu := (hg.2 i u).mpr hy
      rw [← hp] at hu
      obtain ⟨v,hv,rfl⟩ := hu
      exact ⟨e v,(he.2 i v).mp hv,congrArg (fun x => g (f x)) (e.symm_apply_apply v)⟩

theorem compare (he : Identifies e S X S' X') (hg : Identifies g T Y T' Y') :
    Projects S X T Y ↔ Projects S' X' T' Y' :=
  ⟨fun h => h.exchange he hg,fun h => h.exchange he.reverse hg.reverse⟩
end

variable [FiniteDimensional k M] [FiniteDimensional k P]
  [FiniteDimensional k B] {τ : A →ₐ[k] End k M} {σ : L →ₐ[k] End k P}
  {q : B →ₗ[k] M} {r : B →ₗ[k] P} {e : ι → B} {δ γ : B} {z : Dual k M}

theorem canonical (hq : Detects τ q δ) (h : Exposed A δ) (hz : z (q δ) = 1)
    (hm : finrank k M = finrank k A) (he : Supports π e) (x : A) :
    ∃ E : M ≃ₗ[k] Dual k A, Identifies E (τ x) (fun i => port q (e i))
      (LinearMap.mul k A x).dualMap (site π A) := by
  have hi := separates hq hz (h.full hq.absent) hm.le
  refine ⟨dual_record hi hm,?_,?_⟩
  · intro u
    ext a
    change record τ z (τ x u) a = record τ z u (x*a)
    rw [translate,mul_comm]
  · intro i u
    rw [← port_site hq h hz he]
    exact ⟨fun hu => ⟨u,hu,rfl⟩,fun ⟨v,hv,hvu⟩ => hi hvu ▸ hv⟩

theorem states (hs : Separates π) (hA : Full π A) (he : Supports π e)
    {x : A} {y : L} (hx : x.val = y.val) (hg : ∀ i, Generates k (π i x.val))
    (hq : Detects τ q δ) (hr : Detects σ r γ) (ha : Exposed A δ) (hl : Exposed L γ)
    (hm : finrank k M = finrank k A) (hn : finrank k P = finrank k L) :
    Projects (σ y) (fun i => port r (e i)) (τ x) (fun i => port q (e i)) ↔ A ≤ L := by
  obtain ⟨z,hz⟩ := output hq
  obtain ⟨w,hw⟩ := output hr
  obtain ⟨_,eq⟩ := canonical hq ha hz hm he x
  obtain ⟨_,er⟩ := canonical hr hl hw hn he y
  exact (compare er eq).trans (control_inclusion hs hA hx hg)

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
