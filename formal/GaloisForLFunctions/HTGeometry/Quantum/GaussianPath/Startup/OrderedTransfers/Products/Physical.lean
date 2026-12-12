import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Products.Windows
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Lag
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Circuits
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.OneGate

/-! # Exponentially small overlap below twice the wire count

A positive density of receivers with no higher source would
give a positive density of increasing missing pairs at some
fixed offset. Apply this both to the full word and to the
components left by keeping only nonmerging calls. -/
open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open WeakBonds RepeatedGates RepeatedGates.Temporal SpanningDensity.FixedHorizon
open PhysicalLength.LocalWindow
open scoped Classical Topology
variable {n d R : ℕ} {b : Bool} {a t γ c : ℝ}

open RepeatedGates.Temporal.Feedback
open private near from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Nearby
variable {A T η : ℝ}

def Maximal (w : Calls (n+2)) (T : Finset (Fin (n+2))) :=
  ∃ f : Fin (n+2) → ℕ, Function.Injective f ∧ ∀ i ∈ T, ∀ j ∈ inputs w i, f j ≤ f i

theorem partition {D : ℕ} (hD : 0 < D) {w : Calls (n+2)} {T : Finset (Fin (n+2))}
    (ht : Maximal w T) :
    ∃ s : Fin D × Bool → Finset (Fin (n+1)),
      (∀ q, Ordered w q.1.val q.2 (s q)) ∧ T.card ≤ (n+1)/D+2+∑ q, (s q).card := by
  classical
  obtain ⟨f,hf,hr⟩ := ht
  let U := T.filter fun i => i.val < n+1
  let A := U.filter fun i => ∀ j ∈ U, j.val/D=i.val/D → f j≤f i
  have hA : A.card ≤ (n+1)/D+1 := by
    rw [←card_range ((n+1)/D+1)]
    apply card_le_card_of_injOn fun i => i.val/D
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ i.isLt)))
    intro i hi j hj he
    have h₁ := mem_filter.mp hi
    have h₂ := mem_filter.mp hj
    exact hf ((h₂.2 i h₁.1 he).antisymm (h₁.2 j h₂.1 he.symm))
  let x (q : Fin D × Bool) := source (n:=n) q.1.val q.2
  let s (q : Fin D × Bool) := univ.filter fun e =>
    x q e ∈ T ∧ f (x q e)<f e.castSucc
  have hl (q) : Ordered w q.1.val q.2 (s q) := by
    refine ⟨f,?_⟩
    intro i hi j _ hij h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact (h₂.trans_le hij).not_ge (hr _ h₁ _ h)
  let M (q : Fin D × Bool) := (s q).image (x q)
  have hT : T ⊆ insert (Fin.last (n+1)) A ∪ univ.biUnion M := by
    intro i hi
    by_cases ha : i.val < n+1
    · have hu : i ∈ U := mem_filter.mpr ⟨hi,ha⟩
      by_cases hb : i ∈ A
      · exact mem_union_left _ (mem_insert_of_mem hb)
      have hn : ¬∀ j ∈ U, j.val/D=i.val/D → f j≤f i :=
        fun he => hb (mem_filter.mpr ⟨hu,he⟩)
      push Not at hn
      obtain ⟨j,hj,he,hlt⟩ := hn
      obtain ⟨e,q,he',hs⟩ := near hD (mem_filter.mp hj).2 he
        (by rintro rfl; exact lt_irrefl _ hlt)
      have hx : x q e=i := hs
      apply mem_union_right _
      refine mem_biUnion.mpr ⟨q,mem_univ _,mem_image.mpr ⟨e,?_,hx⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,by rw [hx,he'];exact ⟨hi,hlt⟩⟩
    exact mem_union_left _ (mem_insert.mpr (Or.inl (Fin.ext (by
      rw [Fin.val_last];omega))))
  have hM : (univ.biUnion M).card ≤ ∑ q, (s q).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  refine ⟨s,hl,?_⟩
  have h₁ := (card_le_card hT).trans (card_union_le ..)
  have h₂ := card_insert_le (Fin.last (n+1)) A
  omega

private theorem major (w : Calls (n+2)) :
    ∃ T, Maximal w T ∧ (parts w).card ≤ T.card := by
  let T := univ.filter fun i => ∀ j, label w j=label w i → j.val ≤ i.val
  refine ⟨T,⟨Fin.val,fun _ _ h => Fin.ext h,fun i hi j hj =>
    (mem_filter.mp hi).2 j (label_of_input w hj)⟩,?_⟩
  have he : parts w ⊆ T.image (label w) := by
    intro i hi
    obtain ⟨j,_,h⟩ := mem_image.mp hi
    let A := univ.filter fun k => label w k=i
    obtain ⟨k,hk,hm⟩ := A.exists_max_image Fin.val ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hh := (mem_filter.mp hk).2
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,fun p hp => hm p
      (mem_filter.mpr ⟨mem_univ _,hp.trans hh⟩)⟩,hh⟩
  exact (card_le_card he).trans card_image_le

private theorem maximize (ha : 0 < A) (hT : A ≤ T) (hp : 0 < η) :
    ∃ β > 0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      ∀ (w : Calls (n+2)) U, Compatible w U → Real.exp (-β*(n+1:ℕ)) < score n t ω U →
        ∀ s, Maximal w s → (s.card:ℝ) < η*(n+2:ℕ) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (16/η)
  have hd : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let p := η/(4*D)
  have hp' : 0 < p := by unfold p; positivity
  choose β hβ h using fun q : Fin D × Bool => rate q.1.val q.2 ha hT hp'
  letI : NeZero D := ⟨(Nat.cast_pos.mp hd).ne'⟩
  obtain ⟨i,_,hi⟩ := (univ : Finset (Fin D × Bool)).exists_min_image β univ_nonempty
  refine ⟨β i,hβ i,?_⟩
  filter_upwards [ae_all_iff.mpr h] with ω hw
  filter_upwards [eventually_all.mpr hw,eventually_ge_atTop D] with n hn hsize
  intro t ht w U hu hh s hs
  obtain ⟨B,hB,hc⟩ := partition (Nat.cast_pos.mp hd) hs
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have ht' (q) : ((B q).card:ℝ) ≤ p*N := by
    have hle : Real.exp (-β q*N) ≤ Real.exp (-β i*N) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hi q (mem_univ _))) hN.le)
    exact (hn q t ht w U hu (hle.trans_lt hh) (B q) (hB q)).le
  have hall : (∑ q, ((B q).card:ℝ)) ≤ η/2*N := by
    apply (sum_le_sum (s:=univ) (fun q _ => ht' q)).trans_eq
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat]
    unfold p
    field_simp
    <;> ring
  have hN' : (D:ℝ) ≤ N := Nat.cast_le.mpr (by omega)
  have hlo := (div_lt_iff₀ hp).mp hD
  have hq : (((n+1)/D:ℕ):ℝ)*D ≤ N := by
    unfold N
    exact_mod_cast (Nat.div_mul_le_self (n+1) D)
  have hs' : (s.card:ℝ) ≤ (((n+1)/D:ℕ):ℝ)+2+∑ q, ((B q).card:ℝ) := by exact_mod_cast hc
  have hdiv : 4*(((n+1)/D:ℕ):ℝ) < η*N := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [mul_lt_mul_of_pos_right hlo hN,hq]
  rw [show ((n+2:ℕ):ℝ)=N+1 by unfold N;push_cast;ring]
  linarith only [hs',hdiv,hall,hlo,mul_le_mul_of_nonneg_right hN' hp.le,hp]

private theorem deficit_count {B : ℕ} (hb : 0 < (B:ℝ)) (hB : 8 < B*η)
    (hp : 0 < η) (w : Calls (n+2))
    (h : ∀ s, Maximal w s → (s.card:ℝ) < η/(4*(1+2^B))*(n+2:ℕ)) :
    (2-η)*(n+2:ℕ) < (w.length:ℝ) := by
  let N := ((n+2:ℕ):ℝ)
  let W : ℝ := 2^B
  have hW : 0 < W := by unfold W; positivity
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨s,hs,hc⟩ := major w
  obtain ⟨f,G,hf,hg,hw⟩ := ranked w B
  have h₁ : N+(redundant w:ℝ) ≤ w.length+(s.card:ℝ) := by
    have h' := (repeat_budget w).trans (Nat.add_le_add_left hc _)
    rw [Fintype.card_fin] at h'
    exact_mod_cast h'
  have h₂ : (B:ℝ)*N ≤ B*(redundant w:ℝ)+2*(w.length:ℝ)+B*W*(G.card:ℝ) := by
    unfold W N
    exact_mod_cast hw
  have h₃ : (s.card:ℝ)+W*(G.card:ℝ) ≤ η/4*N := by
    have hh : (G.card:ℝ) < η/(4*(1+W))*N := h G ⟨f,hf,hg⟩
    have hh' : (s.card:ℝ) < η/(4*(1+W))*N := h s hs
    apply (add_le_add hh'.le (mul_le_mul_of_nonneg_left hh.le hW.le)).trans_eq
    rw [←one_add_mul]
    field_simp
    <;> ring
  by_contra! he
  have hl : (w.length:ℝ) ≤ (2-η)*N := he
  have hs' : (w.length:ℝ) ≤ 2*N :=
    hl.trans (mul_le_mul_of_nonneg_right (sub_le_self _ hp.le) hN.le)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hb.le,mul_le_mul_of_nonneg_left h₃ hb.le,
    mul_le_mul_of_nonneg_left hl hb.le,hs',mul_lt_mul_of_pos_right hB hN,hN]

private theorem fixed (ha : 0 < A) (hT : A ≤ T) (hp : 0 < η) :
    ∃ β > 0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      ∀ (w : Calls (n+2)) U, Compatible w U → (w.length:ℝ) ≤ (2-η)*(n+2:ℕ) →
        score n t ω U ≤ Real.exp (-β*(n+2:ℕ)) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (8/η)
  have hb : 0 < (B:ℝ) := lt_trans (by positivity) hB
  obtain ⟨β,hβ,h⟩ := maximize ha hT (show 0 < η/(4*(1+(2:ℝ)^B)) by positivity)
  refine ⟨β/2,by positivity,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro t ht w U hu hl
  have h₀ : Real.exp (-β*(n+1:ℕ)) ≤ Real.exp (-(β/2)*(n+2:ℕ)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_nonneg hβ.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply le_trans _ h₀
  exact le_of_not_gt fun h' => hl.not_gt
    (deficit_count hb ((div_lt_iff₀ hp).mp hB) hp w (hn t ht w U hu h'))

/-- Every fixed positive deficit from two calls per site costs an
exponential factor in normalized trace overlap, uniformly in the
physical date. The hypothesis on a word uses only its missing X
transfers, so local changes of frame are free. -/
theorem gaussian_rate :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η : ℝ, 0 < A → 0 < η →
      ∃ β > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
        ∀ (w : Calls (n+2)) U, Compatible w U → (w.length:ℝ) ≤ (2-η)*(n+2:ℕ) →
          score n t ω U ≤ Real.exp (-β*(n+2:ℕ)) := by
  choose β hβ h using fun j : ℕ => fixed
    (show 0 < 1/((j:ℝ)+1) by positivity)
    (show 1/((j:ℝ)+1) ≤ (j:ℝ)+1 by
      rw [div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) j])
    (show 0 < 1/((j:ℝ)+1) by positivity)
  filter_upwards [ae_all_iff.mpr h] with ω hw
  intro A T η ha hp
  obtain ⟨j,hj⟩ := exists_nat_gt (max T (max (1/A) (1/η)))
  have hh := hj.le.trans (le_add_of_nonneg_right zero_le_one)
  simp only [max_le_iff] at hh
  have low (x : ℝ) (hx : 0 < x) (h : 1/x ≤ (j:ℝ)+1) : 1/((j:ℝ)+1) ≤ x := by
    rw [div_le_iff₀ (by positivity : 0 < (j:ℝ)+1),mul_comm]
    exact (div_le_iff₀ hx).mp h
  refine ⟨β j,hβ j,?_⟩
  filter_upwards [hw j] with n hn
  intro t ht w U hu hl
  exact hn t ⟨(low _ ha hh.2.1).trans ht.1,ht.2.trans hh.1⟩ w U hu
    (hl.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (low _ hp hh.2.2) _) (Nat.cast_nonneg _)))

theorem gaussian_circuits :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η : ℝ, 0 < A → 0 < η →
      ∃ β > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
        ∀ C : TwoQubitCircuit (n+2), (C.gateCount:ℝ) ≤ (2-η)*(n+2:ℕ) →
          ‖inner ℂ (choiVector (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t))
            (choiVector C.eval.val)‖ ≤ Real.exp (-β*(n+2:ℕ)) := by
  filter_upwards [gaussian_rate] with ω hw
  intro A T η ha hp
  obtain ⟨β,hβ,h⟩ := hw A T η ha hp
  refine ⟨β,hβ,?_⟩
  filter_upwards [h] with n hn
  intro t ht C hc
  exact hn t _ _ (compatible C) (by rwa [circuitWord_length])

#print axioms gaussian_rate
#print axioms gaussian_circuits

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products

/-! ## Coherent sums with free local frames

The dual form of the coefficient bound multiplies under
composition. It also applies to limits of such sums. -/
open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open WeakBonds RepeatedGates RepeatedGates.Temporal SpanningDensity.FixedHorizon
open PhysicalLength.LocalWindow
open scoped Classical Topology
open ProductFrames SpanningDensity.ProductInputs DiagonalSynthesis
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw
variable {n N s r : ℕ} {a b : ℝ}


/-- Every functional bounded by d on the free circuits takes
absolute value at most a times d on X. -/
def Mix (s : ℕ) (a : ℝ) (X : Register N) : Prop :=
  0 ≤ a ∧ ∀ (f : Register N →ₗ[ℂ] ℂ) (d : ℝ), 0 ≤ d →
    (∀ Y, Free s Y → ‖f Y‖ ≤ d) → ‖f X‖ ≤ a*d

variable {X Y : Register N}

theorem atom (h : Free s X) : Mix s 1 X :=
  ⟨zero_le_one,fun _ _ _ hf => (hf X h).trans_eq (one_mul _).symm⟩

theorem Mix.weaken (h : Mix s a X) (ha : a ≤ b) : Mix s b X :=
  ⟨h.1.trans ha,fun f d hd hf =>
    (h.2 f d hd hf).trans (mul_le_mul_of_nonneg_right ha hd)⟩

theorem Mix.add (hx : Mix s a X) (hy : Mix s b Y) : Mix s (a+b) (X+Y) := by
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  intro f d hd hf
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx.2 f d hd hf) (hy.2 f d hd hf))

theorem Mix.mul (hx : Mix s a X) (hy : Mix r b Y) : Mix (s+r) (a*b) (X*Y) := by
  refine ⟨mul_nonneg hx.1 hy.1,?_⟩
  intro f d hd hf
  let F : Register N →ₗ[ℂ] ℂ := { toFun := fun U => f (U*Y)
    map_add' := by intro U V; rw [add_mul,map_add]
    map_smul' := by intro c U; rw [smul_mul_assoc,map_smul]; rfl }
  rw [mul_assoc]
  apply hx.2 F (b*d) (mul_nonneg hy.1 hd)
  intro U hu
  let G : Register N →ₗ[ℂ] ℂ := { toFun := fun V => f (U*V)
    map_add' := by intro V W; rw [mul_add,map_add]
    map_smul' := by intro c V; rw [mul_smul_comm,map_smul]; rfl }
  exact hy.2 G d hd (fun V hv => hf _ (hu.mul hv))

theorem mix_sum {J : Type} (S : Finset J) (c : J → ℂ) (X : J → Register N)
    (h : ∀ j ∈ S, Free s (X j)) :
    Mix s (∑ j ∈ S, ‖c j‖) (∑ j ∈ S, c j • X j) := by
  refine ⟨sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro f d _ hf
  rw [map_sum,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j hj => ?_
  rw [map_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hf _ (h j hj)) (norm_nonneg _)

private theorem rotated (B : Fin (n+2) → Frame) (i : Fin (n+2)) :
    IsSiteSupported {i} (star (basisUnitary B).val * spinX i * (basisUnitary B).val) := by
  let L := fun j => (B j).val
  let M := fun j => (L j)ᴴ * boolPauliOption (onsiteWord i 0 j) * L j
  have h (j : Fin (n+2)) (hj : j ∉ ({i} : Finset _)) : M j=1 := by
    have hn : onsiteWord i 0 j = none := if_neg (fun he => hj (mem_singleton.mpr he))
    unfold M
    rw [hn,show boolPauliOption none = 1 from rfl,mul_one]
    exact (Unitary.mem_iff.mp (B j).2).1
  change IsSiteSupported {i} (star (finiteLocalMatrix L)*finitePauliMatrix _*finiteLocalMatrix L)
  rw [Matrix.star_eq_conjTranspose,finiteLocalMatrix_conjTranspose,
    finitePauliMatrix_eq_finiteLocalMatrix,finiteLocalMatrix_mul,finiteLocalMatrix_mul]
  change IsSiteSupported {i} (finiteLocalMatrix M)
  constructor
  · rintro x y ⟨j,hj,he⟩
    apply prod_eq_zero (mem_univ j)
    rw [h j hj,Matrix.one_apply_ne he]
  intro x y u v hx hy hu hv
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ ({i}:Finset _)
  · rw [hx j hj,hy j hj]
  rw [h j hj,hu j hj,hv j hj,Matrix.one_apply_eq,Matrix.one_apply_eq]

theorem compatible_frame (B : Fin (n+2) → Frame) (C : TwoQubitCircuit (n+2)) :
    Compatible (circuitWord C) ((basisUnitary B).val*C.eval.val) := by
  refine ⟨(unitary _).mul_mem (basisUnitary B).2 C.eval.2,?_⟩
  intro i j h
  have hc := (commute_of_absent C i j h _ _ (rotated B i)
    (spin_supported (mem_singleton_self _) 0)).symm
  rw [star_mul]
  simpa only [mul_assoc] using hc

private def probeMap (U : Register N) : Register N →ₗ[ℂ] ℂ where
  toFun V := inner ℂ (vector U) (vector V)
  map_add' := by intro X Y; rw [map_add,inner_add_right]
  map_smul' := by intro z X; rw [map_smul,inner_smul_right]; rfl

private theorem gap {U : Register N} (hu : U ∈ unitary _) (V : Register N) :
    1-‖U-V‖ ≤ ‖probeMap U V‖ := by
  have hv : ‖vector U‖=1 := norm_choiVector_eq_one Fintype.card_pos (Unitary.mem_iff.mp hu).1
  have he : probeMap U U=1 := by
    change inner ℂ (vector U) (vector U) = 1
    rw [inner_self_eq_norm_sq_to_K,hv]
    simp
  have h : ‖probeMap U (U-V)‖ ≤ ‖U-V‖ := by
    apply (norm_inner_le_norm (vector U) (vector (U-V))).trans
    rw [hv,one_mul]
    exact norm_choiVector_le_l2_opNorm _
  rw [map_sub,he] at h
  have hi := (norm_sub_norm_le (1:ℂ) (probeMap U V)).trans h
  rw [norm_one] at hi
  linarith only [hi]

/-- The normalized overlap of every coherent synthesis falls
exponentially below twice the number of wires. The exponent
also lower bounds its coefficient mass at fixed error below one. -/
theorem gaussian_mixtures :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η : ℝ, 0 < A → 0 < η →
      ∃ β > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
        ∀ s : ℕ, (s:ℝ) ≤ (2-η)*(n+2:ℕ) → ∀ a X, Mix s a X →
          let U := unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t
          score n t ω X ≤ a * Real.exp (-β*(n+2:ℕ)) ∧
          (1-‖U-X‖) * Real.exp (β*(n+2:ℕ)) ≤ a := by
  filter_upwards [gaussian_rate] with ω hw
  intro A T η ha hp
  obtain ⟨β,hβ,h⟩ := hw A T η ha hp
  refine ⟨β,hβ,?_⟩
  filter_upwards [h] with n hn
  intro t ht s hs a X hx U
  have hm : ‖probeMap U X‖ ≤ a*Real.exp (-β*(n+2:ℕ)) := by
    apply hx.2 _ _ (Real.exp_pos _).le
    rintro Y ⟨B,V,⟨z,hz,C,hc,rfl⟩,rfl⟩
    rw [mul_smul_comm,map_smul,norm_smul,hz,one_mul]
    exact hn t ht _ _ (compatible_frame B C) (by rw [circuitWord_length]; exact
      (Nat.cast_le.mpr hc).trans hs)
  refine ⟨hm,?_⟩
  have hu : U ∈ unitary _ := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv] at hm
  exact (le_div_iff₀ (Real.exp_pos _)).mp ((gap hu X).trans hm)

#print axioms gaussian_mixtures
#print axioms Mix.mul
#print axioms mix_sum

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products

/-! ## Residual cost with an arbitrary set of gates exempted

A Pauli word uses only free rotations. Expanding a pulse therefore
charges its unweighted coefficient mass in the logarithm of the
mixture bound. No constraint on interaction order is needed. -/
open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open WeakBonds RepeatedGates RepeatedGates.Temporal SpanningDensity.FixedHorizon
open PhysicalLength.LocalWindow
open scoped Classical Topology
open ProductFrames SpanningDensity.ProductInputs DiagonalSynthesis
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw
variable {n N s r : ℕ} {a b : ℝ}

open PauliAction
open private twoQubitLift_supported from GaloisForLFunctions.HTGeometry.Quantum.PhysicalCircuitDeletionBound
variable {X Y : Register N}


theorem Mix.phase (h : Mix s a X) {z : ℂ} (hz : ‖z‖=1) : Mix s a (z • X) := by
  refine ⟨h.1,?_⟩
  intro f d hd hf
  rw [map_smul,norm_smul,hz,one_mul]
  exact h.2 f d hd hf

private theorem word_free (P : Label N) : Free 0 (finitePauliMatrix P) := by
  have h (i) : boolPauliOption (P i) ∈ unitary (Matrix Bool Bool ℂ) := by
    cases P i with
    | none => exact one_mem _
    | some j => exact pauli_unitary j
  exact Free.product (fun i => ⟨_,h i⟩)

theorem mix_mass (X : Register N) : Mix 0 (mass 1 X) X := by
  have h := mix_sum univ (pauliCoeff X) finitePauliMatrix (fun P _ => word_free P)
  simpa only [sum_pauliCoeff_smul,mass,one_pow,mul_one] using h

private theorem exp_mass (X : Register N) :
    mass 1 (NormedSpace.exp X) ≤ Real.exp (mass 1 X) := by
  let f (i : ℕ) := ((i.factorial:ℂ)⁻¹) • X^i
  let g (i : ℕ) := ((i.factorial:ℝ)⁻¹) • mass 1 X^i
  have h₁ : Summable f := NormedSpace.expSeries_summable' (𝕂:=ℂ) X
  have h₂ : Summable g := NormedSpace.expSeries_summable' (𝕂:=ℝ) (mass 1 X)
  have h : ∀ i, mass 1 (f i) ≤ g i := by
    intro i
    unfold f g
    rw [mass_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mass_pow le_rfl X i) (by positivity)
  have he : NormedSpace.exp X=∑' i, f i := by rw [NormedSpace.exp_eq_tsum ℂ]
  have hg : Real.exp (mass 1 X)=∑' i, g i := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ]
  rw [he,hg]
  apply le_of_tendsto_of_tendsto' (((continuous_mass 1 N).tendsto _).comp
    h₁.hasSum.tendsto_sum_nat) h₂.hasSum.tendsto_sum_nat
  intro m
  exact (mass_sum le_rfl (range m) f).trans (sum_le_sum fun i _ => h i)

/-- Any number of switches between arbitrary many-body pulses. -/
theorem mix_drive (h : Drive 1 X a) : Mix 0 (Real.exp a) X := by
  induction h with
  | pulse H t =>
    rw [unitaryEvolution,←generator_mass]
    exact (mix_mass _).weaken (exp_mass _)
  | mul _ _ hx hy =>
    rw [Real.exp_add]
    exact hx.mul hy

/-- A gate can be paid for by its distance to any free product
on the same sites, even when its distance to the identity is large. -/
theorem mix_chord {i j : Fin N} (hij : i ≠ j) (G : specialUnitaryGroup (Bool × Bool) ℂ)
    (hy : Free 0 Y) (hs : IsSiteSupported {i,j} Y) :
    let U := (twoQubitLift i j hij G).val
    Mix 0 (Real.exp (16*‖U-Y‖)) U := by
  intro U
  let S : Finset (Fin N) := {i,j}
  have h : IsSiteSupported S (U-Y) := by
    rw [sub_eq_add_neg,←neg_one_smul ℂ Y]
    exact (twoQubitLift_supported i j hij G).add (hs.complex_smul _)
  have hb : mass 1 (U-Y) ≤ 16*‖U-Y‖ := by
    have hh := supported_mass (r:=1) le_rfl (U-Y) S (by
      intro v hv a
      have hp : IsSiteSupported {v} (UntouchedSites.spin v a) :=
        finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun w hw =>
          (show siteLabel v a w = none from if_neg (by simpa only [mem_singleton] using hw))
      exact (commute_of_isSiteSupported_disjoint (disjoint_singleton_left.mpr hv) hp h).symm)
    rw [show S.card=2 by simp [S,hij],one_pow,mul_one,show (4:ℝ)^2=16 by norm_num] at hh
    exact hh
  have hc := (mix_mass (U-Y)).add (atom hy)
  rw [sub_add_cancel] at hc
  exact hc.weaken ((add_le_add_left hb 1).trans (Real.add_one_le_exp _))

def slots (C : TwoQubitCircuit N) := (List.ofFn (id : Fin C.gateCount → Fin C.gateCount)).reverse

def cost (C : TwoQubitCircuit N) (S : Finset (Fin C.gateCount))
    (Y : Fin C.gateCount → Register N) :=
  ((slots C).map fun i => if i ∈ S then (0:ℝ)
    else ‖(C.architecture.gateLift i (C.gates i)).val-Y i‖).sum

def count (C : TwoQubitCircuit N) (S : Finset (Fin C.gateCount)) :=
  ((slots C).map fun i => if i ∈ S then (1:ℕ) else 0).sum

def Frames (C : TwoQubitCircuit N) (Y : Fin C.gateCount → Register N) :=
  ∀ i, Free 0 (Y i) ∧ IsSiteSupported {(C.architecture.sites i).1,(C.architecture.sites i).2} (Y i)

theorem mix_circuit (C : TwoQubitCircuit N) (S : Finset (Fin C.gateCount))
    (Y : Fin C.gateCount → Register N) (hy : Frames C Y) :
    Mix (count C S) (Real.exp (16*cost C S Y)) C.eval.val := by
  let G (i) := C.architecture.gateLift i (C.gates i)
  let p (i) := if i ∈ S then (1:ℕ) else 0
  let d (i) := if i ∈ S then (0:ℝ) else ‖(G i).val-Y i‖
  have pay (i) : Mix (p i) (Real.exp (16*d i)) (G i).val := by
    unfold p d
    by_cases hi : i ∈ S
    · rw [if_pos hi,if_pos hi,mul_zero,Real.exp_zero]
      apply atom
      apply Free.paid
      refine ⟨1,norm_one,TwoQubitCircuit.singleOn _ _ (C.architecture.distinct i) (C.gates i),
        le_rfl,?_⟩
      rw [one_smul,TwoQubitCircuit.singleOn_eval]
      rfl
    rw [if_neg hi,if_neg hi]
    exact mix_chord (C.architecture.distinct i) (C.gates i) (hy i).1 (hy i).2
  have go (l : List (Fin C.gateCount)) :
      Mix (l.map p).sum (Real.exp (16*(l.map d).sum)) (l.map G).prod.val := by
    induction l with
    | nil =>
      simp only [List.map_nil,List.sum_nil,List.prod_nil,Submonoid.coe_one,mul_zero,Real.exp_zero]
      exact atom (Free.paid (Realizes.one _))
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.prod_cons,Submonoid.coe_mul,mul_add,Real.exp_add]
      exact (pay i).mul ih
  have hm := go (slots C)
  have eq : ((slots C).map G).prod=C.eval := by
    rw [slots,List.map_reverse,List.map_ofFn,Function.comp_id]
    rfl
  rw [eq] at hm
  exact hm

private theorem charge {x y : ℝ} (h : 1/2 * Real.exp x ≤ Real.exp y) : x ≤ y+1 := by
  have h₂ : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add]
  exact (show Real.exp x ≤ Real.exp y * 2 by linarith only [h]).trans
    (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos y).le)

/-- Even after any (2−η)K gate calls have been exempted, a linear
total distance to free product gates remains. -/
theorem gaussian_exemptions :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η : ℝ, 0 < A → 0 < η →
      ∃ β > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ C : TwoQubitCircuit (n+2),
        ∀ z : ℂ, ‖z‖=1 → ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t -
          z • C.eval.val‖ ≤ 1/2 → ∀ S, (count C S:ℝ) ≤ (2-η)*(n+2:ℕ) →
          ∀ Y, Frames C Y → β*(n+2:ℕ) ≤ 16*cost C S Y + 1 := by
  filter_upwards [gaussian_mixtures] with ω hw
  intro A T η ha hp
  obtain ⟨β,hβ,h⟩ := hw A T η ha hp
  refine ⟨β,hβ,?_⟩
  filter_upwards [h] with n hn
  intro t ht C z hz he S hs Y hy
  apply charge
  apply le_trans _ (hn t ht _ hs _ _ ((mix_circuit C S Y hy).phase hz)).2
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le

/-- Closed reachable sets even for unweighted Pauli cost, with
no locality constraint on the control Hamiltonians. -/
theorem gaussian_unweighted :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T : ℝ, 0 < A →
      ∃ β > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ a : ℝ,
        Reaches 1 a (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) (1/4) →
          β*(n+2:ℕ) ≤ a+1 := by
  filter_upwards [gaussian_mixtures] with ω hw
  intro A T ha
  obtain ⟨β,hβ,h⟩ := hw A T 1 ha zero_lt_one
  refine ⟨β,hβ,?_⟩
  filter_upwards [h] with n hn
  intro t ht a hy
  obtain ⟨Y,b,z,hd,hb,hz,he⟩ := hy (1/4) (by norm_num)
  apply charge
  have hs : ((0:ℕ):ℝ) ≤ (2-1:ℝ)*(n+2:ℕ) := by simp
  apply le_trans _ ((hn t ht _ hs _ _ ((mix_drive hd).phase hz)).2.trans (Real.exp_le_exp.mpr hb))
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (Real.exp_pos _).le

#print axioms mix_drive
#print axioms mix_circuit
#print axioms gaussian_exemptions
#print axioms gaussian_unweighted

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
