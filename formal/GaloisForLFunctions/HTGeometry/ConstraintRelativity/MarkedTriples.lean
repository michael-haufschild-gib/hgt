import GaloisForLFunctions.HTGeometry.ConstraintRelativity.MixedOrders

/-!
# The marked configuration distinguishes the bending coefficient

The smallest realization has dimension six. All pure levels agree
for nonzero parameters. An identification of the shift and the three
subspaces, even up to arbitrary permutation, forces the parameter
to agree up to sign. With fixed labels it forces equality.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace ThreeSites
open Configuration Configuration.Pairs Filtration


variable {r s : ℚ} {b : Tuple} {a : Index → ℚ}


attribute [local instance] Filtration.finiteScalarJet

def shiftAt (r : ℚ) : modelQ r :=
  ⟨fun _ => t,(modelR r).algebraMap_mem t⟩

abbrev State (r : ℚ) := Dual ℚ (modelQ r)
def step (r : ℚ) := dualShift (shiftAt r)
def places (r : ℚ) := spaces (modelQ r)

theorem levels (hr : r ≠ 0) (hs : s ≠ 0) :
    level (step r) (places r) = level (step s) (places s) := by
  funext n
  ext a
  exact (reads (x := shiftAt r) rfl a n).trans ((independent_pure hr hs a n).trans
    (reads (x := shiftAt s) rfl a n).symm)

theorem dimension (r : ℚ) : finrank ℚ (State r) = 6 :=
  Subspace.dual_finrank_eq.trans (size r)

theorem joint (r : ℚ) (b : Tuple) :
    (∃ L, Prescribes (step r) (places r) b L) ↔ b ∈ modelQ r := by
  exact SetLike.ext_iff.mp (dual_recovers (N := 3) (x := shiftAt r) rfl) b

theorem reads_mark (s r : ℚ) :
    (∃ L, Prescribes (step s) (places s) (target r) L) ↔ r = s :=
  (joint s _).trans (identifies r s)

theorem permuted {σ : Index ≃ Index} {E : State r ≃ₗ[ℚ] State s}
    (he : Identifies E (step r) (places r ∘ σ) (step s) (places s)) :
    target r ∘ σ ∈ modelQ s := by
  obtain ⟨L,hL⟩ := (reads_mark r r).mpr rfl
  have ht (n : ℕ) (v : State r) : E ((step r ^ n) v) = (step s ^ n) (E v) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,End.one_apply,End.one_apply]
    | succ n ih =>
      rw [pow_succ' (step r) n,pow_succ' (step s) n,End.mul_apply,End.mul_apply,he.1,ih]
  apply (joint s _).mp
  refine ⟨E.toLinearMap.comp (L.comp E.symm.toLinearMap),?_⟩
  intro i v
  obtain ⟨v,rfl⟩ := E.surjective v
  intro hv
  change E (L (E.symm (E v))) = _
  rw [LinearEquiv.symm_apply_apply,hL _ _ ((he.2 i v).mpr hv),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,ht];rfl

theorem fixed {E : State r ≃ₗ[ℚ] State s}
    (he : Identifies E (step r) (places r) (step s) (places s)) : r = s :=
  (identifies r s).mp (permuted (σ := Equiv.refl _) he)

def slope : Index → ℚ := ![0,1,2]
def bend (r : ℚ) : Index → ℚ := ![0,0,r]

theorem second_third (r : ℚ) (i : Index) :
    row ℚ 4 2 (target r i) = slope i ∧ row ℚ 4 3 (target r i) = bend r i := by
  fin_cases i
  · exact ⟨map_zero _,map_zero _⟩
  · change row ℚ 4 2 (t^2) = 1 ∧ row ℚ 4 3 (t^2) = 0
    rw [t,variable_power,row_mon ℚ (by decide),row_mon ℚ (by decide),if_pos rfl,if_neg (by decide)]
    exact ⟨rfl,rfl⟩
  · change row ℚ 4 2 (rPoint r * t^2) = 2 ∧ row ℚ 4 3 (rPoint r * t^2) = r
    rw [formula,t,← pow_succ',variable_power 2,variable_power 3]
    simp only [map_add,map_smul,smul_eq_mul,row_mon ℚ (by decide : 2 < 4),
      row_mon ℚ (by decide : 3 < 4),if_neg (by decide : 2 ≠ 3),
      if_neg (by decide : 3 ≠ 2),mul_zero,add_zero,zero_add]
    norm_num

private theorem middle : ∀ i j k : Index, i ≠ k →
    slope k - slope i = (slope j - slope i) + (slope j - slope i) →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  intro i j k h he
  have hs : ∀ u : Index, slope u = (u.val : ℚ) := by
    intro u
    fin_cases u <;> norm_num [slope]
  rw [hs,hs,hs] at he
  have hh : (k.val : ℚ) + i.val = (j.val : ℚ) + j.val := by linarith
  have hx : k.val + i.val = j.val + j.val := by exact_mod_cast hh
  exact (show ∀ x y z : Index, x ≠ z → z.val + x.val = y.val + y.val →
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 2 ∧ y = 1 ∧ z = 0) by decide) i j k h hx

theorem sign {σ : Index ≃ Index} {E : State r ≃ₗ[ℚ] State s}
    (he : Identifies E (step r) (places r ∘ σ) (step s) (places s)) :
    r = s ∨ r = -s := by
  obtain ⟨_,_,_,_,h2,h3⟩ := belongs.mp (permuted he)
  simp only [diff,Function.comp_apply,map_sub,(second_third r _).1,(second_third r _).2] at h2 h3
  rcases middle _ _ _ (σ.injective.ne (by decide : (0 : Index) ≠ 2)) h2 with
    ⟨e0,e1,e2⟩|⟨e0,e1,e2⟩
  · left
    rw [e0,e1,e2] at h3
    change r - 0 = (0-0) + (0-0) + s*(1-0) at h3
    simpa using h3
  · right
    rw [e0,e1,e2] at h3
    change 0 - r = (0-r) + (0-r) + s*(1-2) at h3
    linarith

theorem separation :
    level (step 1) (places 1) = level (step 2) (places 2) ∧
    ¬ ∃ (σ : Index ≃ Index) (E : State 1 ≃ₗ[ℚ] State 2),
      Identifies E (step 1) (places 1 ∘ σ) (step 2) (places 2) := by
  refine ⟨levels one_ne_zero (by norm_num),?_⟩
  rintro ⟨σ,E,he⟩
  have h := sign he
  norm_num at h

/-- After forgetting any one site, even the individual local
questions on the two remaining sites can be matched. -/
theorem pair_model (r s : ℚ) {i j : Index} (hne : i ≠ j) :
    ∃ E : State r ≃ₗ[ℚ] State s, (∀ v, E (step r v) = step s (E v)) ∧
      (∀ f, E (basic (modelQ r) i f) = basic (modelQ s) i f) ∧
      (∀ f, E (basic (modelQ r) j f) = basic (modelQ s) j f) := by
  obtain ⟨e,he⟩ := same_abstract s r hne
  let G : modelQ s ≃ₗ[ℚ] modelQ r := e.toLinearEquiv.restrictScalars ℚ
  refine ⟨G.dualMap,?_,?_,?_⟩
  · intro v
    ext a
    change v (shiftAt r * G a) = v (G (shiftAt s * a))
    have ht : G (shiftAt s) = shiftAt r := e.commutes t
    rw [← ht]
    exact congrArg v (map_mul e (shiftAt s) a).symm
  · intro f
    ext a
    exact congrArg f (he a).1
  · intro f
    ext a
    exact congrArg f (he a).2

abbrev flip : Index ≃ Index := Equiv.swap 0 2

theorem reversed (hr : b ∈ modelQ r) (hs : r = -s) : b ∘ flip ∈ modelQ s := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := belongs.mp hr
  have h (j : ℕ) : diff (b ∘ flip) 1 j = diff b 1 j - diff b 2 j := by
    simp only [diff,Function.comp_apply,map_sub,show flip 1 = 1 by decide,
      show flip 0 = 2 by decide]
    abel
  have g (j : ℕ) : diff (b ∘ flip) 2 j = -diff b 2 j := by
    simp only [diff,Function.comp_apply,map_sub,show flip 2 = 0 by decide,
      show flip 0 = 2 by decide]
    abel
  rw [belongs,Conditions,h,h,g,g,g,h,g,h,h0,h1,h2,h3,h5,h4,hs]
  refine ⟨sub_zero _,sub_zero _,neg_zero,neg_zero,?_,?_⟩ <;> ring

def mirror (hs : r = -s) : modelQ s ≃ₗ[ℚ] modelQ r where
  toFun a := ⟨a.val ∘ flip,reversed a.property (by rw [hs,neg_neg])⟩
  invFun a := ⟨a.val ∘ flip,reversed a.property hs⟩
  left_inv a := Subtype.ext (funext fun i => congrArg a.val (show flip (flip i) = i from
    (show ∀ j : Index, flip (flip j) = j by decide) i))
  right_inv a := Subtype.ext (funext fun i => congrArg a.val (show flip (flip i) = i from
    (show ∀ j : Index, flip (flip j) = j by decide) i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unlabelled (r s : ℚ) :
    (∃ (σ : Index ≃ Index) (E : State r ≃ₗ[ℚ] State s),
      Identifies E (step r) (places r ∘ σ) (step s) (places s)) ↔ r = s ∨ r = -s := by
  constructor
  · rintro ⟨_,_,he⟩
    exact sign he
  · rintro (rfl|hs)
    · exact ⟨Equiv.refl _,LinearEquiv.refl _ _,fun _ => rfl,fun _ _ => Iff.rfl⟩
    let E := (mirror hs).dualMap
    have he (i : Index) (f : Dual ℚ R) :
        E (basic (modelQ r) (flip i) f) = basic (modelQ s) i f := by
      ext a
      exact congrArg (fun j => f (a.val j))
        ((show ∀ j : Index, flip (flip j) = j by decide) i)
    refine ⟨flip,E,fun v => ?_,fun i v => ?_⟩
    · ext a
      rfl
    · constructor
      · rintro ⟨f,rfl⟩
        exact ⟨f,(he i f).symm⟩
      · rintro ⟨f,hf⟩
        exact ⟨f,E.injective ((he i f).trans hf)⟩

end ThreeSites

end
end HTGeometry.ConstraintRelativity.Detector.Jets
