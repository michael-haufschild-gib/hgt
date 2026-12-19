import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorSites

/-!
# The geometry with one common control

On the joint dual space remember a single operator and the subspaces
coming from the individual sites. When the control generates every
local algebra, an intertwiner preserving the subspaces is precisely
a relative multiplier. Mapping each subspace onto its counterpart
tests inclusion of the laws.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

/-- A cyclic generator, expressed without a choice of polynomial basis. -/
def Generates (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R] (x : R) : Prop :=
  ∀ P : Submodule k R, 1 ∈ P → (∀ y ∈ P, x*y ∈ P) → ∀ y, y ∈ P

theorem of_powers {R : Type*} [CommRing R] [Algebra k R] {x : R}
    (h : ∀ y, ∃ n : ℕ, ∃ c : ℕ → k, y = ∑ j ∈ Finset.range n, c j • x^j) :
    Generates k x := by
  intro P h1 hx y
  have hm (n : ℕ) : x^n ∈ P := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ' x];exact hx _ ih
  obtain ⟨n,c,rfl⟩ := h y
  exact P.sum_mem fun j _ => P.smul_mem (c j) (hm j)

def preserves (π : (i : ι) → B →ₐ[k] D i) (T : Dual k L →ₗ[k] Dual k A) :=
  ∀ i, (site π L i).map T ≤ site π A i

def commutes (x : A) (y : L) (T : Dual k L →ₗ[k] Dual k A) :=
  ∀ f, T (times y f) = times x (T f)

theorem times_view (a : A) (i : ι) (f : Dual k (D i)) :
    times a (view π A i f) = view π A i (times (π i a.val) f) := by
  ext b
  rw [times_apply,at_view,Subalgebra.coe_mul,map_mul,at_view,times_apply]

variable {T : Dual k L →ₗ[k] Dual k A} {x : A} {y : L}

theorem local_to_global (h : Respects π T) : preserves π T := by
  rintro i _ ⟨_,⟨f,rfl⟩,rfl⟩
  obtain ⟨g,hg⟩ := h i f
  have he := hg 1
  rw [times_one,times_one] at he
  exact ⟨g,he.symm⟩

theorem all_controls (h : x.val = y.val) (c : colon L A) : commutes x y (arrow c) := by
  intro f
  ext a
  rw [arrow_apply,times_apply,times_apply,arrow_apply]
  apply congrArg
  apply Subtype.ext
  change y.val * (c.val * a.val) = c.val * (x.val*a.val)
  rw [h,mul_left_comm]

theorem generate_site (h : x.val = y.val) (hc : commutes x y T) (i : ι)
    (hg : Generates k (π i x.val)) {f g : Dual k (D i)}
    (he : T (view π L i f) = view π A i g) :
    ∀ u, T (view π L i (times u f)) = view π A i (times u g) := by
  let P : Submodule k (D i) := {
    carrier := {u | T (view π L i (times u f)) = view π A i (times u g)}
    zero_mem' := by
      have hz (φ : Dual k (D i)) : times 0 φ = 0 := by
        ext t;rw [times_apply,zero_mul,map_zero,LinearMap.zero_apply]
      simp only [Set.mem_setOf_eq]
      rw [hz,hz,map_zero,map_zero,map_zero]
    add_mem' := by
      intro u v hu hv
      have ha (φ : Dual k (D i)) : times (u+v) φ = times u φ + times v φ := by
        ext t;rw [times_apply,add_mul,map_add,LinearMap.add_apply,times_apply,times_apply]
      simp only [Set.mem_setOf_eq] at hu hv ⊢
      rw [ha,ha,map_add,map_add,map_add,hu,hv]
    smul_mem' := by
      intro c u hu
      have hs (φ : Dual k (D i)) : times (c • u) φ = c • times u φ := by
        ext t;rw [times_apply,smul_mul_assoc,map_smul,LinearMap.smul_apply,times_apply]
      simp only [Set.mem_setOf_eq] at hu ⊢
      rw [hs,hs,map_smul,map_smul,map_smul,hu] }
  apply hg P
  · change T (view π L i (times 1 f)) = view π A i (times 1 g)
    rwa [times_one,times_one]
  · intro u hu
    have hm (φ : Dual k (D i)) : times (π i x.val * u) φ =
        times (π i x.val) (times u φ) := by
      ext t;rw [times_apply,times_apply,times_apply,mul_comm _ u,mul_assoc]
    change T (view π L i (times (π i x.val*u) f)) = view π A i (times (π i x.val*u) g)
    rw [hm,hm,← times_view x i (times u g)]
    rw [h,← times_view y,hc,hu]

variable [FiniteDimensional k L]

theorem control_iff (hs : Separates π) (he : x.val = y.val)
    (hg : ∀ i, Generates k (π i x.val)) :
    commutes x y T ∧ preserves π T ↔ Respects π T := by
  constructor
  · rintro ⟨hc,hp⟩ i f
    obtain ⟨g,hg'⟩ := hp i (show T (view π L i f) ∈ (site π L i).map T from
      ⟨_,⟨f,rfl⟩,rfl⟩)
    exact ⟨g,generate_site he hc i (hg i) hg'.symm⟩
  · intro h
    obtain ⟨c,rfl,_⟩ := (maps hs).mp h
    exact ⟨all_controls he c,local_to_global h⟩

theorem control_maps (hs : Separates π) (he : x.val = y.val)
    (hg : ∀ i, Generates k (π i x.val)) :
    commutes x y T ∧ preserves π T ↔ ∃! c : colon L A, T = arrow c :=
  (control_iff hs he hg).trans (maps hs)

theorem control_inclusion (hs : Separates π) (hA : Full π A) (he : x.val = y.val)
    (hg : ∀ i, Generates k (π i x.val)) :
    (∃ T : Dual k L →ₗ[k] Dual k A, commutes x y T ∧
      ∀ i, (site π L i).map T = site π A i) ↔ A ≤ L := by
  rw [← inclusion hs hA]
  apply exists_congr
  intro T
  rw [← control_iff hs he hg]
  exact ⟨fun ⟨hc,hp⟩ => ⟨⟨hc,fun i => (hp i).le⟩,fun i => (hp i).ge⟩,
    fun ⟨⟨hc,hp⟩,hq⟩ => ⟨hc,fun i => le_antisymm (hp i) (hq i)⟩⟩

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
