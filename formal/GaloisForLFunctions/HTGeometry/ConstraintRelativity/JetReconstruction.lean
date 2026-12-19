import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetTransport

/-!
# Reconstruction from two rows and their products

Suppose the leading coefficients at order r give a unital subspace
U in a coefficient algebra E. At order n ≥ r they exhaust E. If the
first row is scalar and the length exceeds n+r, a bare isomorphism
of the laws induces an isomorphism of the two algebras preserving
the distinguished subspaces, provided the first one generates.
Multiplication by generators can be read at order n+r. No information
about the other coefficients, or how the rows were lifted, is needed.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

variable {D' : Type*} [CommRing D'] [Algebra k D']
    {A : Subalgebra k (Jet D N)} {B : Subalgebra k (Jet D' N)}
    {e : A ≃ₐ[k] B} {c : k} {u v : D} {u' v' : D'}

variable {E E' : Type*} [CommRing E] [Algebra k E] [CommRing E'] [Algebra k E']
    {f : E →ₐ[k] D} {g : E' →ₐ[k] D'} {U : Submodule k E} {U' : Submodule k E'}
    {r n s : ℕ}

theorem from_generators (F : E ≃ₗ[k] E') (h1 : F 1 = 1)
    (hU : ∀ a ∈ U, ∀ b, F (a*b) = F a * F b)
    (hs : U^s = ⊤) (a b : E) : F (a*b) = F a * F b := by
  have h (j : ℕ) (x : E) (hx : x ∈ U^j) : F (x*b) = F x * F b := by
    induction j generalizing x with
    | zero =>
      rw [pow_zero,Submodule.one_eq_span] at hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [smul_mul_assoc,one_mul,map_smul,map_smul,h1,smul_mul_assoc,one_mul]
    | succ j ih =>
      rw [pow_succ' U] at hx
      refine Submodule.mul_induction_on hx (C := fun y => F (y*b) = F y * F b) ?_ ?_
      · intro u hu y hy
        rw [mul_assoc,hU _ hu,hU _ hu,ih y hy,mul_assoc]
      · intro y z hy hz
        rw [add_mul,map_add,map_add,add_mul,hy,hz]
  exact h s a (by rw [hs];exact Submodule.mem_top)

/-- An isomorphism on a row which contains the whole coefficient algebra. -/
theorem row_equivalence (hA : Centered A) (hB : Centered B) (hc : c ≠ 0)
    (hf : Function.Injective f) (hg : Function.Injective g) (hn : n < N)
    (hrow : ∀ x, Initial A n x ↔ ∃ u, f u = x)
    (hrow' : ∀ x, Initial B n x ↔ ∃ u, g u = x) (e : A ≃ₐ[k] B) :
    ∃ F : E ≃ₗ[k] E', ∀ a, Matches e c n (f a) (g (F a)) := by
  have h (a : E) : ∃ b, Matches e c n (f a) (g b) := by
    obtain ⟨v,hv⟩ := ((hrow (f a)).mpr ⟨a,rfl⟩).matching e hc
    obtain ⟨b,rfl⟩ := (hrow' v).mp (hv.reverse hA hB hc hn.le).initial
    exact ⟨b,hv⟩
  choose F hF using h
  have hu {a : E} {b : E'} (h : Matches e c n (f a) (g b)) : F a = b :=
    hg ((hF a).unique h hA hB hc hn)
  let L : E →ₗ[k] E' := {
    toFun := F
    map_add' := fun a b => hu (by rw [map_add,map_add];exact (hF a).add (hF b))
    map_smul' := fun r a => hu (by rw [RingHom.id_apply,map_smul,map_smul];exact (hF a).smul r) }
  have he : Function.Bijective L := by
    constructor
    · intro a b hab
      change F a = F b at hab
      have h₁ := (hF a).reverse hA hB hc hn.le
      rw [hab] at h₁
      exact hf (h₁.unique ((hF b).reverse hA hB hc hn.le) hB hA (inv_ne_zero hc) hn)
    · intro b
      obtain ⟨v,hv⟩ := ((hrow' (g b)).mpr ⟨b,rfl⟩).matching e.symm (inv_ne_zero hc)
      have he := hv.reverse hB hA (inv_ne_zero hc) hn.le
      rw [AlgEquiv.symm_symm,inv_inv] at he
      obtain ⟨a,rfl⟩ := (hrow v).mp he.initial
      exact ⟨a,hu he⟩
  exact ⟨LinearEquiv.ofBijective L he,hF⟩

theorem reads_subspace (hA : Centered A) (hB : Centered B) (hc : c ≠ 0)
    (hf : Function.Injective f) (hg : Function.Injective g) (hn : n < N)
    (hr : r ≤ n) (h1 : Matches e c 1 1 1)
    (hU : ∀ x, Initial A r x ↔ ∃ a ∈ U, f a = x)
    (hU' : ∀ x, Initial B r x ↔ ∃ a ∈ U', g a = x)
    {a : E} {b : E'} (h : Matches e c n (f a) (g b)) :
    (a ∈ U ↔ b ∈ U') ∧ (a ∈ U → Matches e c r (f a) (g b)) := by
  have hp (ha : a ∈ U) : Matches e c r (f a) (g b) := by
    obtain ⟨w,hw⟩ := ((hU (f a)).mpr ⟨a,ha,rfl⟩).matching e hc
    rwa [(hw.raise hA hB h1 hr hn).unique h hA hB hc hn] at hw
  refine ⟨⟨?_,?_⟩,hp⟩
  · intro ha
    obtain ⟨y,hy,he⟩ := (hU' (g b)).mp ((hp ha).reverse hA hB hc (hr.trans hn.le)).initial
    exact hg he ▸ hy
  · intro hb
    obtain ⟨v,hv⟩ := ((hU' (g b)).mpr ⟨b,hb,rfl⟩).matching e.symm (inv_ne_zero hc)
    have he := hv.reverse hB hA (inv_ne_zero hc) (hr.trans hn.le)
    rw [AlgEquiv.symm_symm,inv_inv] at he
    have hl := (he.raise hA hB h1 hr hn).reverse hA hB hc hn.le
    have ht := hl.unique (h.reverse hA hB hc hn.le) hB hA (inv_ne_zero hc) hn
    rw [ht] at he
    obtain ⟨x,hx,he'⟩ := (hU (f a)).mp he.initial
    exact hf he' ▸ hx

/-- A unique isomorphism of the source algebras for the normalized
leading coefficients of a given law isomorphism. -/
theorem reconstruct_rows (hA : Centered A) (hB : Centered B) (hc : c ≠ 0)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : r ≤ n) (hn : 0 < n) (ht : r+n < N) (h1 : Matches e c 1 1 1)
    (hU : ∀ x, Initial A r x ↔ ∃ a ∈ U, f a = x)
    (hU' : ∀ x, Initial B r x ↔ ∃ a ∈ U', g a = x)
    (hrow : ∀ x, Initial A n x ↔ ∃ u, f u = x)
    (hrow' : ∀ x, Initial B n x ↔ ∃ u, g u = x) (hs : U^s = ⊤) :
    ∃! F : E ≃ₐ[k] E', (∀ a, Matches e c n (f a) (g (F a))) ∧
      ∀ a, a ∈ U ↔ F a ∈ U' := by
  obtain ⟨F,hF⟩ := row_equivalence hA hB hc hf hg (by omega : n < N) hrow hrow' e
  have hsub (a : E) := reads_subspace hA hB hc hf hg (by omega) hr h1 hU hU' (hF a)
  have hunit : F 1 = 1 := by
    apply hg
    have he := hF 1
    rw [map_one f] at he
    rw [map_one g]
    exact he.unique (h1.raise hA hB h1 hn (by omega)) hA hB hc (by omega)
  have hm (a : E) (ha : a ∈ U) (b : E) : F (a*b) = F a * F b := by
    apply hg
    have he := (hF (a*b)).raise hA hB h1 (by omega) ht
    rw [map_mul f] at he
    rw [map_mul g]
    exact he.unique (((hsub a).2 ha).mul (hF b) hA hB ht) hA hB hc ht
  refine ⟨AlgEquiv.ofLinearEquiv F hunit (from_generators F hunit hm hs),
    ⟨hF,fun a => (hsub a).1⟩,?_⟩
  intro G hG
  exact AlgEquiv.ext fun a => hg ((hG.1 a).unique (hF a) hA hB hc (by omega))

section
variable {ℓ : Dual k D} {ℓ' : Dual k D'}

theorem unit_image (f : E →ₐ[k] D) (hU : 1 ∈ U) : (1 : D) ∈ U.map f.toLinearMap :=
  ⟨1,hU,map_one f⟩

theorem image_under (d : ℕ) (h : ∀ a, ℓ (f a) = 0) :
    (U.map f.toLinearMap)^d ≤ LinearMap.ker ℓ := by
  rw [← Submodule.map_pow]
  rintro _ ⟨a,_,rfl⟩
  exact h a

/-- The algebra built from embedded observations in the kernel of ℓ. -/
abbrev model (hd : 0 < d) (hU : 1 ∈ U) (h : ∀ a, ℓ (f a) = 0) :=
  law hd (unit_image f hU) (image_under d h)

theorem source (hd : 0 < d) (hU : 1 ∈ U) (h : ∀ a, ℓ (f a) = 0)
    (hs : U^s = ⊤) (ht : s < d) (x : D) :
    Initial (model hd hU h) (2*s) x ↔ ∃ u, f u = x := by
  rw [model,initial_low _ _ _ ht,← Submodule.map_pow,hs,Submodule.mem_map]
  exact ⟨fun ⟨u,_,hu⟩ => ⟨u,hu⟩,fun ⟨u,hu⟩ => ⟨u,Submodule.mem_top,hu⟩⟩

theorem observations (hd : 0 < d) (hU : 1 ∈ U) (h : ∀ a, ℓ (f a) = 0)
    (ht : 1 < d) (x : D) :
    Initial (model hd hU h) 2 x ↔ ∃ u ∈ U, f u = x := by
  rw [model,initial_low _ _ _ (i := 1) ht,pow_one]
  exact Iff.rfl

/-- Even an unmarked isomorphism recovers the original pair once the
powers span the two algebras and one more product row is available. -/
theorem reflects [Nontrivial D] (hd : 0 < d) (hU : 1 ∈ U) (hU' : 1 ∈ U')
    (h : ∀ a, ℓ (f a) = 0) (h' : ∀ a, ℓ' (g a) = 0)
    (hf : Function.Injective f) (hg : Function.Injective g) (hs : 0 < s) (ht : s < d)
    (hgen : U^s = ⊤) (hgen' : U'^s = ⊤)
    (e : model hd hU h ≃ₐ[k] model hd hU' h') :
    ∃ c : k, c ≠ 0 ∧ Matches e c 1 1 1 ∧
      ∃! F : E ≃ₐ[k] E', (∀ a, Matches e c (2*s) (f a) (g (F a))) ∧
        ∀ a, a ∈ U ↔ F a ∈ U' := by
  have hA := centered hd (unit_image f hU) (image_under d h)
  have hB := centered hd (unit_image g hU') (image_under d h')
  obtain ⟨c,hc,h1⟩ := first_scale hA hB (scalar_first hd _ _) (by omega) e
  exact ⟨c,hc,h1,reconstruct_rows hA hB hc hf hg (by omega : 2 ≤ 2*s) (by omega)
    (by omega) h1 (observations hd hU h (by omega)) (observations hd hU' h' (by omega))
    (source hd hU h hgen ht) (source hd hU' h' hgen' ht) hgen⟩
end

end
end HTGeometry.ConstraintRelativity.Detector.Jets
