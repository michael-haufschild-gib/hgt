import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetLifting

/-!
# Isomorphism classification at finite resolution

For two repeated filtrations at the same horizon, an algebra
isomorphism exists if and only if a linear equivalence identifies the
partial multiplication data. The forward direction forgets both
parameters. The last even row identifies the terminal hyperplanes,
and raising order identifies all lower rows inside them.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

variable {D' : Type*} [CommRing D'] [Algebra k D']
    {A : Subalgebra k (Jet D N)} {B : Subalgebra k (Jet D' N)}
    {e : A ≃ₐ[k] B} {c : k} {u v : D} {u' v' : D'}

variable {ℓ : Dual k D} {ℓ' : Dual k D'} {p : D} {p' : D'}
  {V : Submodule k D} {V' : Submodule k D'} {F : D ≃ₗ[k] D'}

section
variable {r : ℕ}

def Relate (e : A ≃ₐ[k] B) (c : k) (r : ℕ) (ℓ : Dual k D) (ℓ' : Dual k D')
    (p : D) (p' : D') (u : D) (v : D') :=
  ℓ' v = ℓ u ∧ Matches e c r (u-ℓ u • p) (v-ℓ' v • p')

theorem Relate.reverse (h : Relate e c r ℓ ℓ' p p' u u')
    (hA : Centered A) (hB : Centered B) (hc : c ≠ 0) (hr : r < N) :
    Relate e.symm c⁻¹ r ℓ' ℓ p' p u' u :=
  ⟨h.1.symm,h.2.reverse hA hB hc hr.le⟩

theorem Relate.unique (h : Relate e c r ℓ ℓ' p p' u u')
    (g : Relate e c r ℓ ℓ' p p' u v') (hA : Centered A) (hB : Centered B)
    (hc : c ≠ 0) (hr : r < N) : u' = v' := by
  have he := h.2.unique g.2 hA hB hc hr
  rw [h.1,g.1] at he
  have h := congrArg (· + ℓ u • p') he
  rwa [sub_add_cancel,sub_add_cancel] at h

theorem Relate.add (h : Relate e c r ℓ ℓ' p p' u u')
    (g : Relate e c r ℓ ℓ' p p' v v') :
    Relate e c r ℓ ℓ' p p' (u+v) (u'+v') := by
  have he := h.2.add g.2
  rw [sub_add_sub_comm,sub_add_sub_comm] at he
  unfold Relate
  rw [map_add,map_add,add_smul,add_smul]
  exact ⟨congrArg₂ (· + ·) h.1 g.1,he⟩

theorem Relate.smul (h : Relate e c r ℓ ℓ' p p' u u') (a : k) :
    Relate e c r ℓ ℓ' p p' (a • u) (a • u') := by
  unfold Relate
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul,← smul_sub,← smul_sub]
  exact ⟨congrArg (a * ·) h.1,h.2.smul a⟩

theorem relate_exists (hA : Centered A) (hB : Centered B) (hc : c ≠ 0)
    (hr : r < N) (hp : ℓ p = 1) (hp' : ℓ' p' = 1)
    (ht : ∀ y, Initial A r y ↔ ℓ y = 0) (ht' : ∀ y, Initial B r y ↔ ℓ' y = 0)
    (e : A ≃ₐ[k] B) (x : D) : ∃ y, Relate e c r ℓ ℓ' p p' x y := by
  obtain ⟨v,hv⟩ := ((ht _).mpr (remainder hp x)).matching e hc
  have h := (ht' _).mp (hv.reverse hA hB hc hr.le).initial
  have he : ℓ' (v + ℓ x • p') = ℓ x := by
    rw [map_add,h,map_smul,hp',smul_eq_mul,mul_one,zero_add]
  exact ⟨_,he,by rw [he,add_sub_cancel_right];exact hv⟩

theorem extend_last (hA : Centered A) (hB : Centered B) (hc : c ≠ 0)
    (hr : r < N) (hp : ℓ p = 1) (hp' : ℓ' p' = 1)
    (ht : ∀ y, Initial A r y ↔ ℓ y = 0) (ht' : ∀ y, Initial B r y ↔ ℓ' y = 0)
    (e : A ≃ₐ[k] B) :
    ∃ F : D ≃ₗ[k] D', (∀ x, ℓ' (F x) = ℓ x) ∧ ∀ x, ℓ x = 0 → Matches e c r x (F x) := by
  choose f hf using relate_exists hA hB hc hr hp hp' ht ht' e
  let L : D →ₗ[k] D' := {
    toFun := f
    map_add' := fun x y => (hf _).unique ((hf x).add (hf y)) hA hB hc hr
    map_smul' := fun a x => (hf _).unique ((hf x).smul a) hA hB hc hr }
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      change f a = f b at hab
      have he := (hf a).reverse hA hB hc hr
      rw [hab] at he
      exact he.unique ((hf b).reverse hA hB hc hr) hB hA (inv_ne_zero hc) hr
    · intro y
      obtain ⟨x,hx⟩ := relate_exists hB hA (inv_ne_zero hc) hr hp' hp ht' ht e.symm y
      have h := hx.reverse hB hA (inv_ne_zero hc) hr
      rw [AlgEquiv.symm_symm,inv_inv] at h
      exact ⟨x,(hf x).unique h hA hB hc hr⟩
  refine ⟨LinearEquiv.ofBijective L hL,fun x => (hf x).1,?_⟩
  intro x hx
  have h := (hf x).2
  rw [(hf x).1,hx,zero_smul,zero_smul,sub_zero,sub_zero] at h
  exact h
end

theorem Matches.lower (h : Matches e c j u u') (hA : Centered A) (hB : Centered B)
    (h1 : Matches e c 1 1 1) (hc : c ≠ 0) (hi : i ≤ j) (hj : j < N)
    (hu : Initial A i u) : Matches e c i u u' := by
  obtain ⟨v,hv⟩ := hu.matching e hc
  rwa [(hv.raise hA hB h1 hi hj).unique h hA hB hc hj] at hv

theorem Matches.earlier (h : Matches e c j u u') (hA : Centered A) (hB : Centered B)
    (h1 : Matches e c 1 1 1) (hc : c ≠ 0) (hi : i ≤ j) (hj : j < N) :
    Initial A i u ↔ Initial B i u' := by
  constructor
  · intro hu
    exact ((h.lower hA hB h1 hc hi hj hu).reverse hA hB hc (hi.trans hj.le)).initial
  · intro hv
    have g := (h.reverse hA hB hc hj.le).lower hB hA (h1.reverse hA hB hc hA.1)
      (inv_ne_zero hc) hi hj hv
    exact (g.reverse hB hA (inv_ne_zero hc) (hi.trans hj.le)).initial

theorem final_initial (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ)
    (x : D) : Initial (law hd hV hW) (2*d) x ↔ ℓ x = 0 := by
  rw [initial_flag hd hV hW (by omega),flag_top V ℓ le_rfl,LinearMap.mem_ker]

variable {hd : 0 < d} {hV : (1 : D) ∈ V} {hW : V^d ≤ LinearMap.ker ℓ}
  {hV' : (1 : D') ∈ V'} {hW' : V'^d ≤ LinearMap.ker ℓ'}

theorem read_products {φ : law hd hV hW ≃ₐ[k] law hd hV' hW'}
    (hc : c ≠ 0) (h1 : Matches φ c 1 1 1) (hF : ∀ u, ℓ' (F u) = ℓ u)
    (h : ∀ u, ℓ u = 0 → Matches φ c (2*d) u (F u)) :
    Partial V V' ℓ ℓ' d F := by
  have hA := centered hd hV hW
  have hB := centered hd hV' hW'
  have ht : 2*d < 2*d+2 := by omega
  have low_match (j : ℕ) (hj : j < d) (a : D) (ha : a ∈ V^j) :
      Matches φ c (2*j) a (F a) :=
    (h a (under hV hW hj.le ha)).lower hA hB h1 hc (by omega) ht
      ((initial_low hd hV hW hj).mpr ha)
  refine ⟨?_,hF,?_,?_⟩
  · exact (h 1 (under hV hW (by omega : 1 ≤ d) (by rwa [pow_one]))).unique
      (h1.raise hA hB h1 (by omega) ht) hA hB hc ht
  · intro i hi x
    by_cases hx : ℓ x = 0
    · rw [← initial_low hd hV hW hi,← initial_low hd hV' hW' hi]
      exact (h x hx).earlier hA hB h1 hc (by omega) ht
    · exact ⟨fun hu => (hx (under hV hW hi.le hu)).elim,
        fun hu => (hx ((hF x).symm.trans (under hV' hW' hi.le hu))).elim⟩
  · intro i j hi hj hij x hx y hy
    have hv : x*y ∈ V^(i+j) := by
      rw [pow_add V];exact Submodule.mul_mem_mul hx hy
    have hm := (low_match i hi x hx).mul (low_match j hj y hy) hA hB (by omega)
    exact (h (x*y) (under hV hW hij hv)).unique (hm.raise hA hB h1 (by omega) ht) hA hB hc ht

/-- Complete isomorphism test at a finite horizon. -/
theorem classification [Nontrivial D] (hd : 0 < d) (hV : (1 : D) ∈ V)
    (hW : V^d ≤ LinearMap.ker ℓ) (hV' : (1 : D') ∈ V') (hW' : V'^d ≤ LinearMap.ker ℓ')
    (hp : ℓ p = 1) (hp' : ℓ' p' = 1) :
    Nonempty (law hd hV hW ≃ₐ[k] law hd hV' hW') ↔
      ∃ F : D ≃ₗ[k] D', Partial V V' ℓ ℓ' d F := by
  constructor
  · rintro ⟨φ⟩
    have hA := centered hd hV hW
    have hB := centered hd hV' hW'
    obtain ⟨c,hc,h1⟩ := first_scale hA hB (scalar_first hd hV' hW') (by omega) φ
    obtain ⟨F,hF,he⟩ := extend_last hA hB hc (by omega : 2*d < 2*d+2) hp hp'
      (final_initial hd hV hW) (final_initial hd hV' hW') φ
    exact ⟨F,read_products hc h1 hF he⟩
  · rintro ⟨F,hF⟩
    exact ⟨lift hd hV hW hV' hW' hF⟩

end
end HTGeometry.ConstraintRelativity.Detector.Jets
