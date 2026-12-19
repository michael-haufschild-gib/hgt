import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetOrder

/-!
# Recovering a multiplicative filtration without a chosen parameter

An algebra isomorphism acts on leading coefficients of every order.
When the first row is scalar, divide in degree j by the j-th power
of the scalar at the first row. The resulting identifications agree
on overlaps, preserve multiplication, and commute with raising order.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

variable {D' : Type*} [CommRing D'] [Algebra k D']
    {A : Subalgebra k (Jet D N)} {B : Subalgebra k (Jet D' N)}
    {e : A ≃ₐ[k] B} {c : k} {u v : D} {u' v' : D'}

/-- The leading coefficients occurring in the algebra in degree i. -/
def Initial (A : Subalgebra k (Jet D N)) (i : ℕ) (u : D) : Prop :=
  ∃ a : A, Order k i a.val ∧ row k N i a.val = u

/-- Transport a leading coefficient, with the first-order scale divided out. -/
def Matches (e : A ≃ₐ[k] B) (c : k) (i : ℕ) (u : D) (v : D') : Prop :=
  ∃ a : A, Order k i a.val ∧ row k N i a.val = u ∧ row k N i (e a).val = c^i • v

theorem Matches.initial (h : Matches e c i u u') : Initial A i u := by
  obtain ⟨a,ha,he,_⟩ := h
  exact ⟨a,ha,he⟩

theorem Matches.reverse (h : Matches e c i u u') (hA : Centered A) (hB : Centered B)
    (hc : c ≠ 0) (hi : i ≤ N) : Matches e.symm c⁻¹ i u' u := by
  obtain ⟨a,ha,hx,hy⟩ := h
  refine ⟨c⁻¹^i • e a,(transport_order hA hB e ha hi).smul _,?_,?_⟩
  · rw [Subalgebra.coe_smul,map_smul,hy,inv_pow,inv_smul_smul₀ (pow_ne_zero _ hc)]
  · rw [map_smul,AlgEquiv.symm_apply_apply,Subalgebra.coe_smul,map_smul,hx]

theorem Matches.unique (h : Matches e c i u u') (g : Matches e c i u v')
    (hA : Centered A) (hB : Centered B) (hc : c ≠ 0) (hi : i < N) : u' = v' := by
  obtain ⟨a,ha,hx,hy⟩ := h
  obtain ⟨b,hb,hz,hw⟩ := g
  have ht : Order k (i+1) (a-b).val := by
    rw [Subalgebra.coe_sub]
    exact (ha.sub hb).succ (by rw [map_sub,hx,hz,sub_self])
  have he := transport_order hA hB e ht (by omega) i (by omega) hi
  rw [map_sub,Subalgebra.coe_sub,map_sub,hy,hw,sub_eq_zero] at he
  exact MulAction.injective₀ (pow_ne_zero i hc) he

theorem Matches.add (h : Matches e c i u u') (g : Matches e c i v v') :
    Matches e c i (u+v) (u'+v') := by
  obtain ⟨a,ha,hx,hy⟩ := h
  obtain ⟨b,hb,hz,hw⟩ := g
  refine ⟨a+b,ha.add hb,?_,?_⟩
  · rw [Subalgebra.coe_add,map_add,hx,hz]
  · rw [map_add,Subalgebra.coe_add,map_add,hy,hw,smul_add]

theorem Matches.smul (h : Matches e c i u u') (r : k) :
    Matches e c i (r • u) (r • u') := by
  obtain ⟨a,ha,hx,hy⟩ := h
  refine ⟨r • a,ha.smul _,?_,?_⟩
  · rw [Subalgebra.coe_smul,map_smul,hx]
  · rw [map_smul,Subalgebra.coe_smul,map_smul,hy,smul_comm r (c^i)]

theorem Matches.mul (h : Matches e c i u u') (g : Matches e c j v v')
    (hA : Centered A) (hB : Centered B) (hij : i+j < N) :
    Matches e c (i+j) (u*v) (u'*v') := by
  obtain ⟨a,ha,hx,hy⟩ := h
  obtain ⟨b,hb,hz,hw⟩ := g
  refine ⟨a*b,ha.mul hb,?_,?_⟩
  · rw [Subalgebra.coe_mul,ha.leading hb hij,hx,hz]
  · have ha' := transport_order hA hB e ha (by omega)
    have hb' := transport_order hA hB e hb (by omega)
    rw [map_mul,Subalgebra.coe_mul,ha'.leading hb' hij,hy,hw,smul_mul_smul_comm,pow_add c]

theorem Matches.raise (h : Matches e c i u u') (hA : Centered A) (hB : Centered B)
    (h1 : Matches e c 1 1 1) (hij : i ≤ j) (hj : j < N) : Matches e c j u u' := by
  induction j,hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    have he := (ih (by omega)).mul h1 hA hB hj
    rwa [mul_one,mul_one] at he

theorem Initial.matching (h : Initial A i u) (e : A ≃ₐ[k] B) (hc : c ≠ 0) :
    ∃ y, Matches e c i u y := by
  obtain ⟨a,ha,hx⟩ := h
  exact ⟨(c^i)⁻¹ • row k N i (e a).val,a,ha,hx,
    (smul_inv_smul₀ (pow_ne_zero i hc) _).symm⟩

theorem first_scale [Nontrivial D] (hA : Centered A) (hB : Centered B)
    (h1 : ScalarAt B 1) (hN : 1 < N) (e : A ≃ₐ[k] B) :
    ∃ c : k, c ≠ 0 ∧ Matches e c 1 1 1 := by
  let t : A := ⟨_,hA.2.1⟩
  have hx : row k N 1 t.val = 1 := by
    change row k N 1 (truncatedRoot D N) = 1
    rw [← mon_shift,row_mon k hN,if_pos rfl]
  have hh := h1 (e t)
  rw [Submodule.one_eq_span,Submodule.mem_span_singleton] at hh
  obtain ⟨c,hc⟩ := hh
  have ht : Order k 1 t.val := order_shift k N
  refine ⟨c,?_,t,ht,hx,by rw [pow_one,hc]⟩
  intro h
  rw [h,zero_smul] at hc
  have he := (transport_order hA hB e ht hN.le).succ hc.symm
  have hz := transport_order hB hA e.symm he (by omega) 1 (by decide) hN
  rw [AlgEquiv.symm_apply_apply,hx] at hz
  exact one_ne_zero hz

/-- In the repeated filtration every prescribed coefficient occurs. -/
theorem initial_flag {V : Submodule k D} {ℓ : Dual k D}
    (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hi : i < 2*d+2) :
    Initial (law hd hV hW) i u ↔ u ∈ flag V ℓ d i := by
  constructor
  · rintro ⟨a,_,rfl⟩
    exact member hd hV hW a i hi
  · intro h
    refine ⟨⟨_,mon_mem (F := flag V ℓ d) h (2*d+2)⟩,order_mon k _ _ _,?_⟩
    exact (row_mon k hi i u).trans (if_pos rfl)

theorem initial_low {V : Submodule k D} {ℓ : Dual k D}
    (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hi : i < d) :
    Initial (law hd hV hW) (2*i) u ↔ u ∈ V^i := by
  rw [initial_flag hd hV hW (by omega),flag_low V ℓ (by omega),show 2*i/2 = i by omega]

theorem centered {V : Submodule k D} {ℓ : Dual k D}
    (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) :
    Centered (law hd hV hW) :=
  ⟨by omega,(shift hd hV hW).property,fun a => by
    rw [← flag_zero V ℓ hd];exact member hd hV hW a _ (by omega)⟩

theorem scalar_first {V : Submodule k D} {ℓ : Dual k D}
    (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) :
    ScalarAt (law hd hV hW) 1 := by
  intro a
  rw [← flag_one V ℓ hd];exact member hd hV hW a _ (by omega)

end
end HTGeometry.ConstraintRelativity.Detector.Jets
