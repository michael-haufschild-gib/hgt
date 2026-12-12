import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Subregister.Lift
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Choi
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SingleCut.CutPackets
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.WeakStrips
import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw
import GaloisForLFunctions.HTGeometry.SiteFactorQubitPauliWeightLaw

/-! # Testing a packet inside a larger chain -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
variable {k : ℕ} {S J M : Finset (Fin n)} {T : Finset (Fin k)}
open WeakBonds Subregister AccuracyScales.TenthPlateau

open private mul_mergeSplitConfig_of_supported from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.DeterminantalCircuitBarriers

private def viewPair (M : Finset (Fin n)) (x : Pair n) :
    (M → Bool) × (M → Bool) := (fun i => x.1 i.val,fun i => x.2 i.val)

private theorem merge (M : Finset (Fin n)) (x y : Bits n) :
    mergeSplitConfig M (fun i => x i.val) (fun j => y j.val)=pick M x y := by
  funext i
  by_cases h : i ∈ M <;> simp [mergeSplitConfig,pick,h]

private theorem rev_pick (M : Finset (Fin n)) (x y : Bits n) :
    pick M x y=pick Mᶜ y x := by
  funext i
  by_cases h : i ∈ M <;> simp [pick,h]

def amp (U : Reg n) (x : Pair n) := U x.1 x.2

theorem split_amplitude {A B : Reg n} (ha : IsSiteSupported M A) (hb : IsSiteSupported Mᶜ B)
    (x : Pair n) : amp (A*B) x = amp A (part M x) * amp B (part Mᶜ x) := by
  have he := mul_mergeSplitConfig_of_supported M ha hb (viewPair M x) (viewPair Mᶜ x)
  have h₀ (a : Bits n) : mergeSplitConfig M (fun i => a i.val) (fun _ => false)=
      pick M a (fun _ => false) := merge M a (fun _ => false)
  have h₁ (a : Bits n) : mergeSplitConfig M (fun _ => false) (fun i => a i.val)=
      pick Mᶜ a (fun _ => false) := (merge M (fun _ => false) a).trans (rev_pick ..)
  have h₂ (a : Bits n) : mergeSplitConfig M (fun i => a i.val) (fun i => a i.val) = a := by
    rw [merge]; funext i; simp [pick]
  simp only [viewPair,h₀,h₁,h₂] at he
  exact he

def den (n : ℕ) : ℂ := Real.sqrt (Fintype.card (Bits n):ℝ)

theorem den_ne (n : ℕ) : den n ≠ 0 := by
  unfold den
  exact_mod_cast (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Fintype.card_pos (α:=Bits n)))).ne'

private theorem tensor_of_product (r : ℕ) {A B : Reg n}
    (ha : IsSiteSupported M A) (hb : IsSiteSupported Mᶜ B) (x : Sample n r) :
    state r (A*B) x=∏ i, (amp A (part M (x i))/den n) * amp B (part Mᶜ (x i)) := by
  rw [state_apply]
  apply prod_congr rfl
  intro i _
  change amp (A*B) (x i)/den n=_
  rw [split_amplitude ha hb,div_mul_eq_mul_div]

theorem across (r : ℕ) {A B : Reg n}
    (ha : IsSiteSupported M A) (hb : IsSiteSupported Mᶜ B) :
    ProductAcross M (state r (A*B)) := by
  constructor
  · intro x y
    have hi (x y : Pair n) : part M (joint M x y)=part M x := by
      apply Prod.ext <;> funext i <;> by_cases h : i ∈ M <;> simp [part,joint,pick,h]
    simp only [tensor_of_product r ha hb,blend,hi,part_rearrange (show M ⊆ M from le_rfl),
      prod_mul_distrib]
    ring
  intro σ x
  rw [state_apply,state_apply]
  exact Equiv.prod_comp σ (fun i => matrixNormalizedChoi (A*B) (x i))

theorem discard_left (r : ℕ) {A B : Reg n}
    (ha : IsSiteSupported M A) (hb : IsSiteSupported Mᶜ B) (h : M ⊆ S) :
    reading r S (A*B)=reading r (S \ M) (A*B) :=
  congrArg Complex.re (discard h (fun x => amp A x / den n) (amp B) (tensor_of_product r ha hb))

private theorem placed (e : Fin k ≃ M) (V : Reg k) (x : Pair n) :
    amp (place e V) (part M x) = amp V (takePair e x) := by
  have he : restrictOutsideConfiguration M (part M x).1 =
      restrictOutsideConfiguration M (part M x).2 := by
    funext i
    simp [restrictOutsideConfiguration,part,joint,pick,i.2,emptyPair]
  unfold amp place liftLocalMatrix
  rw [if_pos he]
  change V (fun i => pick M x.1 (fun _ => false) (e i).val)
    (fun i => pick M x.2 (fun _ => false) (e i).val)=_
  simp [pick,takePair]

theorem read_inside (r : ℕ) (e : Fin k ≃ M)
    (hj : J ⊆ M) (ht : ∀ i, (e i).val ∈ J ↔ i ∈ T)
    {V : Reg k} {B : Reg n} (hv : V ∈ unitary _) (hb : IsSiteSupported Mᶜ B)
    (hu : place e V * B ∈ unitary _) :
    reading r J (place e V*B)=reading r T V := by
  have ha : IsSiteSupported M (place e V) := isSiteSupported_liftLocalMatrix M _
  let f (x : Sample n r) := ∏ i, (den k / den n) * amp B (part Mᶜ (x i))
  apply congrArg Complex.re
  apply inside e ht (unit_state r hu) (unit_state r hv) f
  · intro x
    rw [tensor_of_product r ha hb,state_apply]
    unfold f
    rw [←prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [placed]
    change _ = amp V (takePair e (x i)) / den k * _
    have := den_ne k
    field_simp
  · intro x y; simp only [f,insertSample,part_insert]
  intro σ x
  simp only [f,rearrange,part_rearrange hj]

/-- A weak intervening bond controls the covariance of two tests
on the true chain by its coupling norm, at every date. -/
theorem intervening (r : ℕ) (u : PathShell n) {a b e : Fin (n+1)}
    (ha : a ≤ e) (hb : e ≤ b) (t : ℝ) :
    let v := state r (unitaryEvolution (pathHamiltonian u) t)
    ‖inner ℂ (fluctuation (leftBlock a) v) (fluctuation (leftBlock b) v)‖ ≤
      16*(price r)^2 * (r * (|t| * ‖edgePart u e‖)) := by
  intro v
  let L := packet u (leftBlock e)
  let R := packet u (rightBlock e)
  have hl : IsSiteSupported (leftBlock e) L := packet_supported u _
  have hr : IsSiteSupported (leftBlock e)ᶜ R := by
    have he : (leftBlock e)ᶜ=rightBlock e := by
      ext i; simp [leftBlock,rightBlock]
    rw [he]; exact packet_supported u _
  have hd : Disjoint (leftBlock e) (leftBlock e)ᶜ :=
    Finset.subset_compl_iff_disjoint_left.mp le_rfl
  have hsa : IsSelfAdjoint (L+R) := (packet_selfAdjoint ..).add (packet_selfAdjoint ..)
  let W := unitaryEvolution (L+R) t
  have hw : W ∈ unitary _ := unitaryEvolution_mem_unitary hsa t
  have hp : ProductAcross (leftBlock e) (state r W) := by
    rw [show W=_ from unitaryEvolution_add_of_isSiteSupported_disjoint hd hl hr t]
    exact across _ (isSiteSupported_unitaryEvolution hl t) (isSiteSupported_unitaryEvolution hr t)
  letI : CStarAlgebra (Reg (n+2)) := {}
  have hu := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t
  have h := norm_unitaryEvolution_sub_le _ _ (isSelfAdjoint_pathHamiltonian u) hsa t
  have he : pathHamiltonian u-(L+R)=edgePart u e := by
    rw [show L+R=pathHamiltonianCut u e from (SingleCut.cut_eq_packets ..).symm,pathHamiltonianCut]
    abel
  rw [he] at h
  exact (covariance (unit_state _ hu) (unit_state _ hw) hp
    (Finset.Iic_subset_Iic.mpr (show _ ≤ _ from ha))
    (Finset.Iic_subset_Iic.mpr (show _ ≤ _ from hb))).trans
    (mul_le_mul_of_nonneg_left ((state_lipschitz r hu hw).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) (by positivity))

#print axioms read_inside
#print axioms intervening

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Placing a contiguous block and its two incident links

All the interior fields and both boundary interactions form one
fixed-size set of independent variables, regardless of position. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
variable {k : ℕ} {a b : Fin (n+1)}
open WeakBonds Subregister AccuracyScales.TenthPlateau
def sites (_h : a.val+(k+2)=b.val) : Fin (k+2) ≃ ↥(middleBlock a b) where
  toFun i := ⟨⟨a.val+1+i.val,by omega⟩,by
    simp only [middleBlock,Finset.mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_castSucc]
    omega⟩
  invFun i := ⟨i.val.val-(a.val+1),by
    have hi := i.property
    simp only [middleBlock,Finset.mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_castSucc] at hi
    omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Subtype.ext (Fin.ext (by
    have hi := i.property
    simp only [middleBlock,Finset.mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_castSucc] at hi
    dsimp; omega))

def link (_h : a.val+(k+2)=b.val) (i : Fin (k+1)) : Fin (n+1) := ⟨a.val+1+i.val,by omega⟩

variable (h : a.val+(k+2)=b.val)

theorem link_range (i : Fin (k+1)) : a < link h i ∧ link h i < b := by
  simp only [link,Fin.lt_def]; omega

def placeLabel : PathLabel k → PathLabel n
  | .inl (s,q) => .inl ((sites h s).val,q)
  | .inr (e,w) => .inr (link h e,w)

abbrev Fields (k : ℕ) := PathLabel k ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))

def slot : Fields k → PathLabel n
  | .inl l => placeLabel h l
  | .inr (.inl q) => .inr (a,q)
  | .inr (.inr q) => .inr (b,q)

theorem slot_injective : Function.Injective (slot h) := by
  have hb : a ≠ b := fun he => by have := congrArg Fin.val he; omega
  have hl (e) : link h e ≠ a := (link_range h e).1.ne'
  have hr (e) : link h e ≠ b := (link_range h e).2.ne
  have he : Function.Injective (link h) := by
    intro e f he
    have he' := congrArg Fin.val he
    simp only [link] at he'
    exact Fin.ext (by omega)
  have hs : Function.Injective (fun s => (sites h s).val) :=
    Subtype.val_injective.comp (sites h).injective
  rintro ((⟨i,q⟩|⟨e,q⟩)|(q|q)) ((⟨j,z⟩|⟨f,z⟩)|(z|z))
  all_goals simp only [slot,placeLabel,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
    he.eq_iff,hl,hr,hb,Ne.symm hb,fun i => (hl i).symm,fun i => (hr i).symm,
    false_and,imp_self,reduceCtorEq,true_and]
  intro h'
  exact ⟨hs h'.1,h'.2⟩

def labelMap (k : ℕ) := (Fintype.equivFin (Fields k)).symm

def slots : Fin (Fintype.card (Fields k)) ↪ PathLabel n :=
  ⟨slot h ∘ labelMap k,(slot_injective h).comp (labelMap k).injective⟩

theorem outside_zero (u : PathShell n) (hu : ∀ i, u (slots h i)=0) :
    pathHamiltonian u=packet u (leftBlock a)+packet u (rightBlock b) := by
  have hz (i : Fields k) : u (slot h i)=0 := by
    obtain ⟨j,rfl⟩ := (labelMap k).surjective i
    exact hu j
  have hc : a < b := by rw [Fin.lt_def]; omega
  have ha : edgePart u a=0 := by
    apply sum_eq_zero
    intro p _
    rw [show u (.inr (a,p))=0 from hz (.inr (.inl p)),Complex.ofReal_zero,zero_smul]
  have hb : edgePart u b=0 := by
    apply sum_eq_zero
    intro p _
    rw [show u (.inr (b,p))=0 from hz (.inr (.inr p)),Complex.ofReal_zero,zero_smul]
  have hm : packet u (middleBlock a b)=0 := by
    unfold packet
    suffices hs : (∑ s, if s∈middleBlock a b then onsiteAt u s else 0)=0 by
      rw [hs,zero_add]
      refine sum_eq_zero fun e _ => ?_
      split
      · next h' =>
          simp only [middleBlock,mem_Ioc,Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at h'
          let i : Fin (k+1) := ⟨e.val-(a.val+1),by omega⟩
          have he : link h i=e := Fin.ext (by dsimp only [link,i]; omega)
          rw [←he]
          refine sum_eq_zero fun p _ => ?_
          rw [show u (.inr (link h i,p))=0 from hz (.inl (.inr (i,p))),Complex.ofReal_zero,zero_smul]
      · rfl
    refine sum_eq_zero fun s _ => ?_
    split
    · next h' =>
        obtain ⟨j,hj⟩ := (sites h).surjective ⟨s,h'⟩
        rw [←show (sites h j).val=s from congrArg Subtype.val hj]
        refine sum_eq_zero fun q _ => ?_
        rw [show u (.inl ((sites h j).val,q))=0 from hz (.inl (.inl (j,q))),Complex.ofReal_zero,zero_smul]
    · rfl
  have hp := sub_three_packets u hc
  rw [ha,hb,hm,add_zero,add_zero] at hp
  exact sub_eq_zero.mp hp

private theorem reindex_letters {m : ℕ} {S : Finset (Fin n)} (e : Fin m ≃ S)
    (P : Fin m → Option (Fin 3)) :
    place e (finitePauliMatrix P)=finitePauliMatrix (extendPacketPauliLabel S (P ∘ e.symm)) := by
  unfold place
  rw [←liftLocalMatrix_finitePauliMatrix]
  congr 1
  ext x y
  change (∏ i, boolPauliOptionEntry (P i) (x (e i),y (e i))) =
      ∏ i, boolPauliOptionEntry (P (e.symm i)) (x i,y i)
  exact Fintype.prod_equiv e _ _ (fun i => by rw [Equiv.symm_apply_apply])

private theorem place_letters (l : PathLabel k) :
    place (sites h) (finitePauliMatrix (pathWord l))=finitePauliMatrix (pathWord (placeLabel h l)) := by
  rw [reindex_letters]
  congr 1
  funext s
  have he (e) : (link h e).castSucc = (sites h e.castSucc).val := rfl
  have hs (e) : (link h e).succ = (sites h e.succ).val := rfl
  by_cases hmem : s ∈ middleBlock a b
  · obtain ⟨i,hi⟩ := (sites h).surjective ⟨s,hmem⟩
    have hv : (sites h i).val = s := congrArg Subtype.val hi
    rw [←hv,extendPacketPauliLabel_mem _ _ (sites h i).property]
    rw [Function.comp_apply,show (sites h).symm ⟨(sites h i).val,(sites h i).property⟩=i
      from (sites h).symm_apply_apply i]
    have eq (j) : (sites h i).val=(sites h j).val ↔ i=j :=
      ⟨fun h' => (sites h).injective (Subtype.ext h'),by rintro rfl; rfl⟩
    rcases l with ⟨j,q⟩|⟨e,q⟩ <;>
      simp only [pathWord,placeLabel,onsiteWord,couplingWord,he,hs,eq]
  have hne (i) : s ≠ (sites h i).val := fun ho => hmem (ho.symm ▸ (sites h i).property)
  rw [extendPacketPauliLabel_notMem _ _ hmem]
  rcases l with ⟨j,q⟩|⟨e,q⟩ <;> simp [pathWord,placeLabel,onsiteWord,couplingWord,he,hs,hne]

private theorem place_sum {I : Type} [Fintype I] {S : Finset (Fin n)}
    (e : Fin k ≃ S) (f : I → Reg k) :
    place e (∑ i, f i)=∑ i, place e (f i) := by
  ext x y
  by_cases ho : restrictOutsideConfiguration S x=restrictOutsideConfiguration S y
    <;> simp [place,liftLocalMatrix,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,ho,Matrix.sum_apply]

def assignment (u : PathShell k) : Fields k → ℝ
  | .inl l => u l
  | .inr _ => 0

theorem insert_block (u : PathShell k) :
    (∑ i, (assignment u (labelMap k i):ℂ) • finitePauliMatrix (pathWord (slots h i))) =
      place (sites h) (pathHamiltonian u) := by
  let f (i : Fields k) := (assignment u i:ℂ) • finitePauliMatrix (pathWord (slot h i))
  change ∑ i, f (labelMap k i)=_
  rw [(labelMap k).sum_comp f,Fintype.sum_sum_type,pathHamiltonian_eq_sum,place_sum]
  simp only [f,assignment,slot,Complex.ofReal_zero,zero_smul,sum_const_zero,add_zero,
    place_smul,place_letters]

theorem place_evolution {S : Finset (Fin n)} (e : Fin k ≃ S) (A : Reg k) (t : ℝ) :
    unitaryEvolution (place e A) t=place e (unitaryEvolution A t) := by
  unfold place
  rw [unitaryEvolution_liftLocalMatrix,RHTower.unitaryEvolution_reindexAlgEquiv]

#print axioms outside_zero
#print axioms insert_block

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
