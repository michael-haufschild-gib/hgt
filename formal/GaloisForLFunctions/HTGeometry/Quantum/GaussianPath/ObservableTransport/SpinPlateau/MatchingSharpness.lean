import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.SpinPlateau.SignSeparation
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # Exact sign fibers for a spin flip on disjoint pairs -/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
noncomputable section
variable {J : Type} [DecidableEq J]

/-- Flip the Boolean spin at fixed environment label, with prescribed
sign for each matched pair. -/
def matchingReadout (p : J→Bool) : Matrix (Bool×J) (Bool×J) ℂ :=
  of fun i j => if i.2=j.2 ∧ i.1≠j.1 then (if p i.2 then -1 else 1) else 0

private def pairSigns (x : Bool×J→Bool) (j : J) := Bool.xor (x (false,j)) (x (true,j))

/-- Each signed matching is a Hermitian unitary with zero diagonal,
so it satisfies the strongest possible diagonal calibration. -/
theorem matching_readout_unitary [Fintype J] (p : J→Bool) :
    (matchingReadout p).IsHermitian ∧ matchingReadout p∈unitary _ ∧ ∀ i, matchingReadout p i i=0 := by
  classical
  let f (i : Bool×J) := (!i.1,i.2)
  let s (i : Bool×J) : ℂ := if p i.2 then -1 else 1
  have entry (i j : Bool×J) : matchingReadout p i j=if j=f i then s i else 0 := by
    rcases i with ⟨a,i⟩; rcases j with ⟨b,j⟩
    by_cases h : i=j
    · subst j; cases a <;> cases b <;> simp [matchingReadout,f,s]
    · cases a <;> cases b <;> simp [matchingReadout,f,s,h,Ne.symm h]
  have hh : (matchingReadout p).IsHermitian := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases h : i=j
    · subst j; cases a <;> cases b <;> cases he : p i <;> simp [matchingReadout,Matrix.conjTranspose_apply,he]
    · cases a <;> cases b <;> simp [matchingReadout,Matrix.conjTranspose_apply,h,Ne.symm h]
  have hsq : matchingReadout p*matchingReadout p=1 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (f i)]
    · have hff : f (f i)=i := by cases i; simp [f]
      rw [entry i (f i),if_pos rfl,entry (f i) j,hff]
      by_cases hj : i=j
      · subst j
        cases h : p i.2 <;> simp [f,s,h]
      · rw [if_neg (Ne.symm hj),mul_zero,Matrix.one_apply_ne hj]
    · intro b _ hb; rw [entry i b,if_neg hb,zero_mul]
    · simp
  have hs : star (matchingReadout p)=matchingReadout p := hh.eq
  exact ⟨hh,Unitary.mem_iff.mpr ⟨by rw [hs,hsq],by rw [hs,hsq]⟩,fun i => by simp [matchingReadout]⟩

private theorem matching_signs (x : Bool×J→Bool) :
    signConjugate (matchingReadout (fun _ : J => false)) x=matchingReadout (pairSigns x) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : i=j
  · subst j
    cases a <;> cases b <;> cases h₀ : x (false,i) <;> cases h₁ : x (true,i) <;>
      simp [matchingReadout,signConjugate,pairSigns,h₀,h₁]
  · simp [matchingReadout,signConjugate,h]

private theorem matching_injective : Function.Injective (matchingReadout (J:=J)) := by
  intro p q h
  funext i
  have hh := congrFun (congrFun h (false,i)) (true,i)
  cases hp : p i <;> cases hq : q i <;> first | rfl | norm_num [matchingReadout,hp,hq] at hh

private def matchingFiber (p : J→Bool) :
    {x : Bool×J→Bool // pairSigns x=p} ≃ (J→Bool) where
  toFun x i := x.val (false,i)
  invFun g := ⟨fun j => if j.1 then Bool.xor (g j.2) (p j.2) else g j.2,by
    funext i
    dsimp [pairSigns]
    cases g i <;> cases p i <;> rfl⟩
  left_inv := by
    rintro ⟨x,hx⟩
    apply Subtype.ext
    funext ⟨b,i⟩
    cases b with
    | false => rfl
    | true =>
      change Bool.xor (x (false,i)) (p i)=x (true,i)
      rw [←congrFun hx i]
      dsimp only [pairSigns]
      cases x (false,i) <;> cases x (true,i) <;> rfl
  right_inv := fun _ => rfl

/-- Every output of the spin-flip readout has exactly 2^|J| preimages
among 2^(2|J|) independent eigenline signs. Conjugation reveals only
the relative sign within each pair. -/
theorem matching_sign_fiber_card [Fintype J] (p : J→Bool) :
    Fintype.card {x : Bool×J→Bool //
      signConjugate (matchingReadout (fun _ : J => false)) x=matchingReadout p}=2^Fintype.card J := by
  classical
  have eqv (x : Bool×J→Bool) :
      signConjugate (matchingReadout (fun _ : J => false)) x=matchingReadout p ↔ pairSigns x=p := by
    rw [matching_signs,matching_injective.eq_iff]
  rw [Fintype.card_congr ((Equiv.subtypeEquivRight eqv).trans (matchingFiber p))]
  simp

/-- Fixing one sign as the projective anchor removes one free bit
from each fiber, without changing its fraction of all inputs. -/
theorem matching_anchored_fiber_card [Fintype J] (p : Option J→Bool) :
    Fintype.card {x : Bool×Option J→Bool //
      signConjugate (matchingReadout (fun _ : Option J => false)) x=matchingReadout p ∧ x (false,none)=false}=
        2^Fintype.card J := by
  classical
  let e := matchingFiber p
  let g (q : J→Bool) (i : Option J) := i.elim false q
  let L := {x : Bool×Option J→Bool //
    signConjugate (matchingReadout (fun _ : Option J => false)) x=matchingReadout p ∧ x (false,none)=false}
  let F : L ≃ (J→Bool) := {
    toFun := fun x i => x.val (false,some i)
    invFun := fun q => ⟨(e.symm (g q)).val,
      (matching_signs _).trans (congrArg matchingReadout (e.symm (g q)).2),rfl⟩
    left_inv := by
      intro x
      apply Subtype.ext
      let y : {u : Bool×Option J→Bool // pairSigns u=p} :=
        ⟨x.val,matching_injective ((matching_signs x.val).symm.trans x.2.1)⟩
      have hg : g (fun i => x.val (false,some i))=e y := by
        funext i
        cases i with
        | none => exact x.2.2.symm
        | some i => rfl
      change (e.symm (g (fun i => x.val (false,some i)))).val=x.val
      rw [hg,e.symm_apply_apply]
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr F]
  simp

/-- A centered operator tube of any radius below two selects exactly
one matching pattern, including the fixed positive readout radius. -/
theorem matching_tube_fiber_card [Fintype J] (p : Option J→Bool) (r : ℝ) (hr : r∈Set.Ico (0:ℝ) 2) :
    Fintype.card {x : Bool×Option J→Bool //
      ‖signConjugate (matchingReadout (fun _ : Option J => false)) x-matchingReadout p‖≤r ∧ x (false,none)=false}=
        2^Fintype.card J := by
  classical
  have ht (x : Bool×Option J→Bool) :
      ‖signConjugate (matchingReadout (fun _ : Option J => false)) x-matchingReadout p‖≤r ↔
      signConjugate (matchingReadout (fun _ : Option J => false)) x=matchingReadout p := by
    rw [matching_signs]
    constructor
    · intro h
      by_contra hn
      have hp : pairSigns x≠p := fun e => hn (congrArg matchingReadout e)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
      let M := matchingReadout (pairSigns x)-matchingReadout p
      have he : ‖M (false,j) (true,j)‖=2 := by
        cases ha : pairSigns x j <;> cases hb : p j <;>
          first | exact (hj (ha.trans hb.symm)).elim | norm_num [M,matchingReadout,ha,hb]
      exact hr.2.not_ge ((he.symm.le.trans (norm_entry_le_l2_opNorm M (false,j) (true,j))).trans h)
    · intro h
      simpa only [h,sub_self,norm_zero] using hr.1
  calc
    _ = _ := Fintype.card_congr (Equiv.subtypeEquivRight (fun x => and_congr (ht x) Iff.rfl))
    _ = _ := matching_anchored_fiber_card p

#print axioms matching_sign_fiber_card
#print axioms matching_readout_unitary
#print axioms matching_anchored_fiber_card
#print axioms matching_tube_fiber_card
end
end GaloisForLFunctions.HTGeometry.ObservableTransport.SpinPlateau
