import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Isolated
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PauliContextuality
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliNoncontextualCircuit

import GaloisForLFunctions.HTGeometry.PathShellPatchTransport

/-! # Longitudinal Gibbs responses in a finite open chain

Vary the onsite terms and the bonds whose left endpoint lies in
the first q sites. Turning off those bonds leaves q spins
whose thermal averages are independent of the exterior. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}

def origin : PathLabel n → ℕ
  | .inl (i,_) => i.val
  | .inr (e,_) => e.val

def axis (q : ℕ) : Coeff n
  | .inl (i,a) => if i.val < q ∧ a=2 then (q:ℝ)^3*i.val else 0
  | .inr _ => 0

def replace (q : ℕ) (x g : Coeff n) : Coeff n :=
  fun l => if origin l < q then g l else x l

def witness (q : ℕ) (x : Coeff n) := replace q x (axis q)

def site (hq : q ≤ n+2) (i : Fin q) : Fin (n+2) := ⟨i.val,i.isLt.trans_le hq⟩

def column (hq : q ≤ n+2) (i : Fin q) : Matrix (Index n) (Index n) ℂ :=
  if i.val=0 then 1 else 1 - finitePauliMatrix (onsiteWord (site hq i) 2)

theorem column_hermitian (hq : q ≤ n+2) (i : Fin q) :
    (column hq i).IsHermitian := by
  rw [column]
  split
  · exact Matrix.isHermitian_one
  · exact Matrix.isHermitian_one.sub (finitePauliMatrix_isHermitian _)

theorem column_norm (hq : q ≤ n+2) (i : Fin q) : ‖column hq i‖ ≤ 2 := by
  rw [column]
  split
  · rw [norm_one];norm_num
  exact (norm_sub_le ..).trans_eq (by rw [norm_one,norm_finitePauliMatrix];norm_num)

private theorem other_site (x : Coeff n) (hq : q ≤ n+2) (i : Fin q)
    (l : PathLabel n) (hl : l≠.inl (site hq i,2)) :
    pathWord l (site hq i)=none ∨ witness q x l=0 := by
  rcases l with ⟨j,a⟩|⟨e,ab⟩
  · by_cases h : site hq i=j
    · subst j
      have ha : a ≠ 2 := fun h => hl (by rw [h])
      exact Or.inr (by simp [witness,replace,origin,site,i.isLt,axis,ha])
    exact Or.inl (by simp [pathWord,onsiteWord,h])
  by_cases h : e.val < q
  · exact Or.inr (by simp [witness,replace,origin,h,axis])
  have h₁ : site hq i ≠ e.castSucc := by
    intro he
    have : i.val=e.val := congrArg Fin.val he
    omega
  have h₂ : site hq i ≠ e.succ := by
    intro he
    have : i.val=e.val+1 := congrArg Fin.val he
    omega
  exact Or.inl (by simp [pathWord,couplingWord,h₁,h₂])

theorem isolated_site (x : Coeff n) (hq : q ≤ n+2) (i : Fin q) :
    let A := (generator (witness q x)).val
    let X := finitePauliMatrix (onsiteWord (site hq i) 0)
    let Z := finitePauliMatrix (onsiteWord (site hq i) 2)
    ∃ W, A=W+strength i • Z ∧ Commute X W ∧ Commute W Z := by
  intro A X Z
  let j := site hq i
  let l : PathLabel n := .inl (j,2)
  let y := witness q x
  let T (l : PathLabel n) := (y l:ℂ) • finitePauliMatrix (pathWord l)
  let W := ∑ p ∈ univ.erase l, T p
  have hc (a : Fin 3) : Commute (finitePauliMatrix (onsiteWord j a)) W := by
    change finitePauliMatrix (onsiteWord j a)*W=W*finitePauliMatrix (onsiteWord j a)
    dsimp only [W]
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rcases other_site x hq i p (ne_of_mem_erase hp) with h|h
    · have hh : Commute (finitePauliMatrix (onsiteWord j a))
          (finitePauliMatrix (pathWord p)) := by
        rw [finitePauli_commute_iff_sign]
        change finitePauliConjugationSign (singlePauliAxisLabel j a) _=1
        rw [finitePauliConjugationSign_singlePauliAxisLabel,h]
        rfl
      exact (hh.smul_right (y p:ℂ)).eq
    have hy : y p=0 := h
    rw [show T p=0 by simp [T,hy],mul_zero,zero_mul]
  refine ⟨W,?_,hc 0,(hc 2).symm⟩
  have hl : y l=strength i := by
    simp [y,witness,replace,l,j,site,origin,i.isLt,axis,strength]
  change pathHamiltonian (WithLp.toLp 2 y)=_
  rw [pathHamiltonian_eq_sum]
  change ∑ p, T p=_
  rw [←sum_erase_add _ _ (mem_univ l)]
  have he : T l=strength i • Z := by
    rw [T,hl,Complex.coe_smul]
    rfl
  rw [he]

def profile (hq : q ≤ n+2) (B : ℝ) (x : Coeff n) :=
  averages (generator x).val (column hq) B

theorem calibration (x : Coeff n) (hq : q ≤ n+2) (hB : 1 ≤ B) (hb : B ≤ q) :
    Calibrated B (profile hq B (witness q x)) := by
  intro i j
  let β := temperature B i
  have h := temperature_bounds hB hb i
  have hβ : 0 ≤ β := zero_le_one.trans (hB.trans h.1)
  let A := generator (witness q x)
  change Real.exp (-cost B i j) ≤ inserted A.val (column hq j) β/denominator A.val β ∧
    inserted A.val (column hq j) β/denominator A.val β ≤ 2*Real.exp (-cost B i j)
  by_cases hj : j.val=0
  · have hz : cost B i j=0 := by simp [cost,strength,hj]
    have hd : inserted A.val (column hq j) β=denominator A.val β := by
      rw [column,if_pos hj,inserted,mul_one,denominator]
    rw [hd,hz,div_self (denominator_pos A.2.isHermitian β).ne']
    norm_num
  obtain ⟨W,he,hx,hz⟩ := isolated_site x hq j
  have ha := finitePauliMatrix_anticommute_of_not_commute _ _
    (show ¬Commute (finitePauliMatrix (onsiteWord (site hq j) 0))
        (finitePauliMatrix (onsiteWord (site hq j) 2)) by
      rw [commute_onsitePauli_iff]
      simp)
  rw [column,if_neg hj,isolated_weight A.2.isHermitian he
    (finitePauliMatrix_mul_self _) (finitePauliMatrix_mul_self _) hx hz ha]
  exact weight_bounds (x:=2*β*strength j)
    (mul_nonneg (mul_nonneg two_pos.le hβ) (strength_bounds j).1)

#print axioms calibration

open SpectralJets.MomentResponse.LinearSections.Disorder
open SpectralJets.MomentResponse.LinearSections.Growth

def active (n q : ℕ) : Finset (PathLabel n) :=
  univ.filter fun l => origin l < q

private def direction : PathLabel n → PathPauliDirections
  | .inl (_,a) => .inl a
  | .inr (_,ab) => .inr ab

private theorem distinct {x y : PathLabel n} (h : origin x=origin y)
    (hd : direction x=direction y) : x=y := by
  rcases x with ⟨i,a⟩|⟨i,a⟩ <;> rcases y with ⟨j,b⟩|⟨j,b⟩ <;>
    simp only [direction,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hd
  · rw [Fin.ext (show i.val=j.val from h),hd]
  · contradiction
  · contradiction
  rw [Fin.ext (show i.val=j.val from h),hd]

theorem active_count (n q : ℕ) : (active n q).card ≤ 12*q := by
  let T := range q ×ˢ (univ : Finset PathPauliDirections)
  have hh : T.card=12*q := by simp [T,PathPauliDirections,Nat.mul_comm]
  refine le_trans (card_le_card_of_injOn (t:=T) (fun l => (origin l,direction l)) ?_ ?_) hh.le
  · intro l hl
    exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hl).2,mem_univ _⟩
  intro a _ b _ h
  exact distinct (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem letters (n : ℕ) : Fintype.card (PathLabel n) ≤ 12*(n+2) := by
  simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem axis_bound (q : ℕ) (l : PathLabel n) : |axis q l| ≤ (q:ℝ)^4 := by
  rcases l with ⟨i,a⟩|e
  · rw [axis]
    split
    · next hi =>
      rw [abs_of_nonneg (by positivity),pow_succ]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.1.le) (by positivity)
    rw [abs_zero]; positivity
  rw [axis,abs_zero];positivity

private theorem axis_energy (h : 1024 ≤ q) (hk : q ≤ n+2) :
    energy (axis (n:=n) q) ≤ ((n+2:ℕ):ℝ)^21 := by
  let K : ℝ := (n+2:ℕ)
  have hl : 12 ≤ K := by exact_mod_cast (show 12 ≤ n+2 by omega)
  have hk' : (q:ℝ) ≤ K := by exact_mod_cast hk
  have hu (l : PathLabel n) : axis q l ^ 2 ≤ K^8 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ((axis_bound q l).trans
      (pow_le_pow_left₀ (by positivity) hk' 4)) 2).trans_eq (pow_mul K 4 2).symm
  have hn : (Fintype.card (PathLabel n):ℝ) ≤ 12*K := by exact_mod_cast letters n
  apply (sum_le_sum (s:=univ) (fun l _ => hu l)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_right hl
    (by unfold K;positivity))) (by unfold K;positivity : 0 ≤ K^8)).trans
  rw [←sq,←pow_add]
  exact pow_le_pow_right₀ (by linarith only [hl]) (by norm_num)

private theorem random_bound (ht : n+2 ≤ q^32) {g : Coeff n}
    (hg : energy g ≤ 64*((n+2:ℕ):ℝ)) (l : PathLabel n) : |g l| ≤ 8*(q:ℝ)^16 := by
  have h : g l^2 ≤ energy g := single_le_sum (f:=fun i => g i^2)
    (fun _ _ => sq_nonneg _) (mem_univ l)
  have he : ((n+2:ℕ):ℝ) ≤ (q:ℝ)^32 := by exact_mod_cast ht
  have hp := h.trans (hg.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
  exact le_of_sq_le_sq (by rw [sq_abs]; exact hp.trans_eq (by ring))
    (by positivity)

def shift (q : ℕ) (x g : Coeff n) :=
  (2:ℝ) • ((generator (replace q x g)).val-(generator (witness q x)).val)

/-- Only the changed Pauli letters enter the complex growth bound. -/
theorem shift_bound (h : 1024 ≤ q) (ht : n+2 ≤ q^32) (x g : Coeff n)
    (hg : energy g ≤ 64*((n+2:ℕ):ℝ)) : ‖shift q x g‖ ≤ 2*(q:ℝ)^19 := by
  let u := replace q x g
  let v := witness q x
  let P (l : PathLabel n) := ((u l:ℂ)-(v l:ℂ)) • finitePauliMatrix (pathWord l)
  have he : (generator u).val-(generator v).val=∑ l ∈ active n q, P l := by
    have hf : ∑ l ∈ active n q, P l=∑ l, P l := by
      apply sum_subset (subset_univ _)
      intro l _ hl
      have h' : ¬origin l < q := fun h'' => hl (mem_filter.mpr ⟨mem_univ _,h''⟩)
      simp [P,u,v,witness,replace,h']
    rw [hf,generator,generator,pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,←sum_sub_distrib]
    exact sum_congr rfl fun l _ => (sub_smul ..).symm
  have hq : 1024 ≤ (q:ℝ) := by exact_mod_cast h
  have hp : (q:ℝ)^4 ≤ (q:ℝ)^16 :=
    pow_le_pow_right₀ (by linarith only [hq]) (by norm_num)
  have hb (l : PathLabel n) (hl : l ∈ active n q) : ‖P l‖ ≤ 9*(q:ℝ)^16 := by
    have h' : origin l < q := (mem_filter.mp hl).2
    rw [P,norm_smul,norm_finitePauliMatrix,mul_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    simp only [u,v,witness,replace,if_pos h']
    apply (abs_sub ..).trans
    linarith only [random_bound ht hg l,axis_bound q l,hp]
  rw [shift,norm_smul,Real.norm_of_nonneg two_pos.le]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  change ‖(generator u).val-(generator v).val‖ ≤ _
  rw [he]
  apply ((norm_sum_le ..).trans (sum_le_sum hb)).trans
  rw [sum_const,nsmul_eq_mul]
  have hj : ((active n q).card:ℝ) ≤ 12*(q:ℝ) := by exact_mod_cast active_count n q
  apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 9*(q:ℝ)^16)).trans
  calc
    _ = 108*(q:ℝ)^17 := by ring
    _ ≤ (q:ℝ)*(q:ℝ)^17 := mul_le_mul_of_nonneg_right (by linarith only [hq]) (by positivity)
    _ = (q:ℝ)^18 := (pow_succ' ..).symm
    _ ≤ (q:ℝ)^19 := pow_le_pow_right₀ (by linarith only [hq]) (by norm_num)

private theorem linear (x g : Coeff n) (s : ℝ) :
    (generator x).val+s • ((generator g).val-(generator x).val)=
      (generator (x+s • (g-x))).val := by
  let L := pathHamiltonianLM n
  change L (WithLp.toLp 2 x)+s • (L (WithLp.toLp 2 g)-L (WithLp.toLp 2 x))=
    L (WithLp.toLp 2 (x+s • (g-x)))
  rw [←map_sub,←map_smul,←map_add]
  rfl

theorem node_eq (q : ℕ) (x g : Coeff n) (i : ℕ) :
    (generator (witness q x)).val + node (n+2) i • shift q x g =
      (generator (replace q x (step (mesh (n+2) i) (axis q) g))).val := by
  rw [shift,smul_smul,node,div_mul_cancel₀ _ two_ne_zero,linear]
  congr 2
  funext l
  by_cases hl : origin l < q
  · simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,replace,witness,
      step,if_pos hl,Pi.neg_apply]
    ring
  simp [replace,witness,hl]

theorem continuous_profile (hq : q ≤ n+2) (B : ℝ) :
    Continuous (profile hq B) := by
  letI : CStarAlgebra (MatPath n) := {}
  letI : NormedAlgebra ℚ (MatPath n) := .restrictScalars ℚ ℂ _
  apply continuous_matrix
  intro i j
  let β := temperature B i
  have he : Continuous fun x : Coeff n => NormedSpace.exp (β • (generator x).val) :=
    NormedSpace.exp_continuous.comp ((LevelCurves.field_continuous n).const_smul β)
  exact (Complex.continuous_re.comp (he.mul_const (column hq j)).matrix_trace).div
    (Complex.continuous_re.comp he.matrix_trace) (fun x =>
      (denominator_pos (generator x).2.isHermitian β).ne')

/-- The bad determinant event costs a summable price, with no
dependence on the dimension of the exterior quantum system. -/
theorem profile_price (hB : 1 ≤ B) (hb : B ≤ q)
    (h : 1024 ≤ q) (hl : q^31 ≤ n+2) (ht : n+2 ≤ q^32) (hq : q ≤ n+2) :
    (fieldLaw n).real {x | |(profile hq B x).det| ≤ tiny (q^29)} ≤
      Real.exp 2 * (2/((n+2:ℕ):ℝ)^2) := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine refresh (by omega) (letters n) hl ht h (axis q) (axis_energy h hq)
    (fun l => origin l < q) _
    (measurableSet_le (continuous_profile hq B).matrix_det.abs.measurable measurable_const) ?_
  intro x g hg
  let A := generator (witness q x)
  have hE := shift_bound h ht x g hg
  refine ⟨_,tested h A.2.isHermitian hE (column_hermitian hq)
    (column_norm hq) hB hb (calibration x hq hB hb),?_⟩
  intro j hj he
  have hn := node_mem (by omega : 1 ≤ n+2) hj
  have h₁ : |node (n+2) j| ≤ 3 := by rw [abs_of_nonneg hn.1];linarith only [hn.2]
  apply corrected h A.2.isHermitian hE (column_hermitian hq) hB hb h₁
  · rw [show A=generator (witness q x) from rfl,node_eq]
    exact (generator _).2.isHermitian
  rw [show A=generator (witness q x) from rfl,node_eq]
  exact he

def regular (x : Coeff n) (B : ℝ) :=
  ∀ hq : block (n+2) ≤ n+2,
    tiny ((block (n+2))^29) < |(profile hq B x).det|

theorem gaussian_profile (hB : 1 ≤ B) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, regular (draw (k+1) ω) B := by
  obtain ⟨d,hd⟩ := exists_nat_gt B
  have hg := tendsto_add_atTop_nat 3
  let F k := {x : Coeff (k+1) | ¬regular x B}
  have hn : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, draw (k+1) ω ∉ F k := by
    apply Retimed.prefix_exclusion F (Real.exp 2*2)
    filter_upwards [hg.eventually (block_large 1024),hg.eventually block_left,
      hg.eventually (block_large d)] with k h hl hh
    let q := block (k+3)
    have hq : q ≤ k+3 := (Nat.le_self_pow (by norm_num : 31 ≠ 0) _).trans hl
    have hp := profile_price (n:=k+1) hB (hd.le.trans (Nat.cast_le.mpr hh))
      h hl (block_right _) hq
    have hs : F k ⊆ {x | |(profile hq B x).det| ≤ tiny (q^29)} := by
      intro x hx
      exact le_of_not_gt (fun he => hx (fun _ => he))
    exact ((measureReal_mono hs).trans hp).trans_eq (by ring)
  filter_upwards [hn] with ω hw
  filter_upwards [hw] with k hk
  exact not_not.mp hk

#print axioms shift_bound
#print axioms profile_price
#print axioms gaussian_profile

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
