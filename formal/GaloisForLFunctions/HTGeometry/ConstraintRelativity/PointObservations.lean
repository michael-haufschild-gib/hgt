import GaloisForLFunctions.HTGeometry.SplitFiniteAlgebraDiscriminant
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.CoefficientEmbeddings

/-!
# Labelled points and the information lost in repetition

A unital space of functions on m distinct points which separates the
points spans all functions in at most m-1 products. An isomorphism of
the resulting function algebras is exactly a reindexing of the points.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Points
open GaloisForLFunctions.HTGeometry
variable {X Y : Type*} [Fintype X] [Fintype Y] {U : Submodule k (X → k)}
    {V : Submodule k (Y → k)} {s : ℕ}

def Separates (U : Submodule k (X → k)) := ∀ x y : X, x ≠ y → ∃ f ∈ U, f x ≠ f y

omit [Fintype X] in
theorem delta (hU : 1 ∈ U) (h : Separates U) (x y : X) (hne : x ≠ y) :
    ∃ f ∈ U, f x = 1 ∧ f y = 0 := by
  obtain ⟨f,hf,hne'⟩ := h x y hne
  let a := (f x - f y)⁻¹
  refine ⟨a • (f - f y • (1 : X → k)),U.smul_mem a (U.sub_mem hf (U.smul_mem _ hU)),?_,?_⟩
  · change (f x - f y)⁻¹ * (f x - f y * 1) = 1
    rw [mul_one,inv_mul_cancel₀ (sub_ne_zero.mpr hne')]
  · change a * (f y - f y * 1) = 0
    rw [mul_one,sub_self,mul_zero]

theorem interpolate (hU : 1 ∈ U) (h : Separates U) (hs : Fintype.card X ≤ s+1) :
    U^s = ⊤ := by
  classical
  have isolate (x : X) : Pi.single x (1 : k) ∈ U^s := by
    have hh (y : X) : ∃ f ∈ U, f x = 1 ∧ (x ≠ y → f y = 0) := by
      by_cases he : x = y
      · exact ⟨1,hU,rfl,fun hn => (hn he).elim⟩
      · obtain ⟨f,hf,hx,hy⟩ := delta hU h x y he
        exact ⟨f,hf,hx,fun _ => hy⟩
    choose f hf hx hy using hh
    have hm (S : Finset X) : ∏ y ∈ S, f y ∈ U^S.card := by
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty,Finset.card_empty,pow_zero]
        exact Submodule.one_le.mp le_rfl
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ' U]
        exact Submodule.mul_mem_mul (hf a) ih
    let S := Finset.univ.erase x
    have he : Pi.single x (1 : k) = ∏ y ∈ S, f y := by
      funext y
      rw [Finset.prod_apply]
      by_cases he : y = x
      · subst y
        rw [Pi.single_eq_same];exact (Finset.prod_eq_one fun j _ => hx j).symm
      · rw [Pi.single_eq_of_ne he]
        exact (Finset.prod_eq_zero (f := fun c => f c y)
          (Finset.mem_erase.mpr ⟨he,Finset.mem_univ y⟩)
          (hy y (Ne.symm he))).symm
    rw [he]
    have hs' : S.card ≤ s := by
      unfold S
      rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ]
      omega
    exact powers hU hs' (hm S)
  apply Submodule.eq_top_iff'.mpr
  intro a
  have ha : a = ∑ i, Pi.single i (a i) := by
    funext x
    rw [Finset.sum_apply,Finset.sum_pi_single,if_pos (Finset.mem_univ x)]
  rw [ha]
  apply Submodule.sum_mem
  intro i _
  have hm := (U^s).smul_mem (a i) (isolate i)
  rwa [← Pi.single_smul,smul_eq_mul,mul_one] at hm

def rename (k : Type*) [Field k] (e : Y ≃ X) : (X → k) ≃ₐ[k] (Y → k) where
  toFun a := a ∘ e
  invFun a := a ∘ e.symm
  left_inv a := funext fun i => congrArg a (e.apply_symm_apply i)
  right_inv a := funext fun i => congrArg a (e.symm_apply_apply i)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem coordinates_of_iso (e : (X → k) ≃ₐ[k] (Y → k)) :
    ∃ p : Y ≃ X, ∀ a, e a = a ∘ p := by
  classical
  choose f hf using fun i : Y =>
    exists_eval_of_algHom_pi ((Pi.evalAlgHom k (fun _ : Y => k) i).comp e.toAlgHom)
  choose g hg using fun i : X =>
    exists_eval_of_algHom_pi ((Pi.evalAlgHom k (fun _ : X => k) i).comp e.symm.toAlgHom)
  have h (a : X → k) (y : Y) : e a y = a (f y) := hf y a
  have h' (a : Y → k) (x : X) : e.symm a x = a (g x) := hg x a
  have l (y : Y) : g (f y) = y := by
    by_contra hn
    have he := h (e.symm (Pi.single y 1)) y
    rw [AlgEquiv.apply_symm_apply,h',Pi.single_eq_same,Pi.single_eq_of_ne hn] at he
    exact one_ne_zero he
  have r (x : X) : f (g x) = x := by
    by_contra hn
    have he := h' (e (Pi.single x 1)) x
    rw [AlgEquiv.symm_apply_apply,h,Pi.single_eq_same,Pi.single_eq_of_ne hn] at he
    exact one_ne_zero he
  exact ⟨⟨f,g,l,r⟩,fun a => funext (h a)⟩

theorem permutation :
    (∃ e : (X → k) ≃ₐ[k] (Y → k), ∀ a, a ∈ U ↔ e a ∈ V) ↔
      ∃ p : Y ≃ X, ∀ a, a ∈ U ↔ a ∘ p ∈ V := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨p,hp⟩ := coordinates_of_iso e
    exact ⟨p,fun a => by rw [← hp];exact he a⟩
  · rintro ⟨p,hp⟩
    exact ⟨rename k p,hp⟩

abbrev Twin (k ι : Type*) := (ι → k) × (ι → k)

def duplicate (k : Type*) [Field k] (p : ι → X) : (X → k) →ₐ[k] Twin k ι where
  toFun a := (a ∘ p,a ∘ p)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

omit [Fintype X] in
theorem embeds (k : Type*) [Field k] {p : ι → X} (hp : Function.Surjective p) :
    Function.Injective (duplicate k p) := by
  intro a b h
  funext x
  obtain ⟨i,rfl⟩ := hp x
  exact congrFun (congrArg Prod.fst h) i

variable [Fintype ι]

def difference (k ι : Type*) [Field k] [Fintype ι] : Dual k (Twin k ι) where
  toFun x := ∑ i, (x.1 i - x.2 i)
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_add_sub_comm (a.1 i) (a.2 i)
      (b.1 i) (b.2 i)).symm
  map_smul' c a := by
    rw [RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_sub c (a.1 i) (a.2 i)).symm

omit [Fintype X] in
theorem zero_difference (k : Type*) [Field k] (p : ι → X) (a : X → k) :
    difference k ι (duplicate k p a) = 0 := Finset.sum_eq_zero fun i _ => sub_self (a (p i))

theorem left_test [DecidableEq ι] (a : Twin k ι) (i : ι) :
    difference k ι (a * (Pi.single i 1,0)) = a.1 i := by
  change ∑ j, (a.1 j * (Pi.single i 1 : ι → k) j - a.2 j * 0) = a.1 i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Pi.single_eq_same,
    mul_one,mul_zero,sub_zero]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,mul_zero,mul_zero,sub_zero]

theorem right_test [DecidableEq ι] (a : Twin k ι) (i : ι) :
    difference k ι (a * (0,Pi.single i 1)) = -a.2 i := by
  change ∑ j, (a.1 j * 0 - a.2 j * (Pi.single i 1 : ι → k) j) = -a.2 i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),Pi.single_eq_same,
    mul_one,mul_zero,zero_sub]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,mul_zero,mul_zero,sub_zero]

theorem pairing (k ι : Type*) [Field k] [Fintype ι] : Pairs (difference k ι) := by
  classical
  intro a ha
  by_contra! h
  apply ha
  apply Prod.ext
  · funext i
    exact (left_test a i).symm.trans (h _)
  · funext i
    exact neg_eq_zero.mp ((right_test a i).symm.trans (h _))

theorem size (k ι : Type*) [Field k] [Fintype ι] :
    finrank k (Twin k ι) = 2 * Fintype.card ι := by
  rw [Module.finrank_prod,Module.finrank_pi,two_mul]

/-- Choose either copy at a single label as the discarded direction. -/
def spike (k : Type*) [Field k] [DecidableEq ι] (i : ι) : Twin k ι := (Pi.single i 1,0)

theorem reading (k : Type*) [Field k] [DecidableEq ι] (i : ι) :
    difference k ι (spike k i) = 1 := by
  have h := left_test (1 : Twin k ι) i
  rw [one_mul] at h
  exact h

abbrev system (hd : 0 < d) (hU : 1 ∈ U) (p : ι → X) := model hd hU (zero_difference k p)

variable {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem repeated (hd : 0 < d) (hU : 1 ∈ U) (hV : 1 ∈ V)
    (h : Separates U) (h' : Separates V) (h2 : 2 ≤ d)
    (hm : Fintype.card X ≤ d) (hn : Fintype.card Y ≤ d)
    {p : ι → X} {q : κ → Y} (hp : Function.Surjective p) (hq : Function.Surjective q)
    (i : ι) (j : κ) :
    Same (system hd hU p) (topMark d (spike k i)) (system hd hV q) (topMark d (spike k j)) ↔
      Fintype.card ι = Fintype.card κ ∧ ∃ e : Y ≃ X, ∀ a, a ∈ U ↔ a ∘ e ∈ V := by
  haveI : Nonempty ι := ⟨i⟩
  have he := completion hd hU hV (embeds k hp) (embeds k hq)
    (zero_difference k p) (zero_difference k q) (reading k i) (reading k j)
    (pairing k ι) (pairing k κ) (s := d-1) (by omega) (by omega)
    (interpolate hU h (by omega)) (interpolate hV h' (by omega))
  rw [size,size,permutation] at he
  exact he.trans (and_congr (by omega) Iff.rfl)

end Points

end
end HTGeometry.ConstraintRelativity.Detector.Jets
