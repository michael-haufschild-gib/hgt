import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Antipodes.Gap

/-! # Programmable phases at the original visit scale

The first column corresponds to an arbitrary common phase. The
other columns use only longitudinal onsite fields. A single odd
continuous choice works throughout the phase cube. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda MomentVolume
open Antipodes hiding room band
variable {T R : ℝ} {x : Coeff n} {hq : q ≤ n+2}

private def component (hq : q ≤ n+2) (w : Inputs q) (i : Fin (n+2)) (j : Fin q) :=
  if j.val=0 then (0:ℝ) else if site hq j=i then -w j else 0

def transmit (hq : q ≤ n+2) (w : Inputs q) : Inputs (n+2) :=
  fun i => ∑ j, component hq w i j

theorem transmit_odd (hq : q ≤ n+2) (w : Inputs q) :
    transmit hq (-w)= -transmit hq w := by
  funext i
  rw [transmit,Pi.neg_apply,transmit,←sum_neg_distrib]
  exact sum_congr rfl fun j _ => by unfold component; split_ifs <;> simp

theorem transmit_continuous (hq : q ≤ n+2) : Continuous (transmit hq) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  unfold component
  split_ifs <;> fun_prop

theorem transmit_bound (hq : q ≤ n+2) (hc : ((n+2:ℕ):ℝ)*capacity q ≤ R*toll q)
    {w : Inputs q} (hw : ∀ j, |w j| ≤ capacity q/toll q) :
    transmit hq w ∈ box (n+2) R := by
  have hp : 0 ≤ capacity q := by unfold capacity;positivity
  have he := div_nonneg hp (toll_pos q).le
  intro i
  apply (abs_sum_le_sum_abs ..).trans
  have h (j : Fin q) : |component hq w i j| ≤ capacity q/toll q := by
    unfold component
    split_ifs <;> simp only [abs_neg,abs_zero] <;> first | exact he | exact hw _
  apply (sum_le_sum (s:=univ) (fun j _ => h j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (toll_pos _)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hp).trans hc

theorem transmit_eq (hq : q ≤ n+2) (x : Coeff n) (w : Inputs q) (i : Index n) :
    (∑ j, w j)+lineValue x (emit (transmit hq w)) i =
      ∑ j, response hq x i j*w j := by
  rw [reading]
  simp only [transmit,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (k : Fin (n+2)) (j : Fin q) =>
    component hq w k j*localValue x (.inl (k,2)) i),←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.val=0
  · simp [component,hj,response]
  rw [sum_eq_single (site hq j)]
  · simp only [component,hj,if_false,if_true,response]
    ring
  · intro k _ hne
    simp [component,hne.symm]
  exact fun h => (h (mem_univ _)).elim

def controllable (q : ℕ) (x : Coeff n) (R : ℝ) :=
  ∃ f : Fin q → Index n, ∃ u : Inputs q → Inputs (n+2),
    Continuous u ∧ (∀ v, u (-v)= -u v) ∧
    (∀ v ∈ box q 2, u v ∈ box (n+2) R ∧
      ∃ c : ℝ, ∀ j, c+lineValue x (emit (u v)) (f j)=v j) ∧
    ∀ T : ℝ, 2^(n+2) ≤ T*R → ∀ t : ℝ, |t| ≤ 2*T →
      ∀ y : Coeff n, mass y ≤ R^2/T → ∀ j,
        phaseError (generator x).2.isHermitian.eigenvectorUnitary
          (generator (x+y)) t (f j) ≤ 1/R

theorem programmable (hc : ((n+2:ℕ):ℝ)*capacity q ≤ R*toll q)
    (hs : Selected hq x R) : controllable q x R := by
  obtain ⟨f,hdet,he⟩ := hs
  let M := rows (response hq x) f
  have hn : M.det ≠ 0 := abs_pos.mp ((toll_pos q).trans hdet)
  refine ⟨f,fun v => transmit hq (inverseAction M v),
    (transmit_continuous hq).comp (action_continuous _),
    fun v => by rw [action_odd,transmit_odd],?_,he⟩
  intro v hv
  have h := action_bound (M:=M) (fun i j => response_bound hq x (f i) j) (toll_pos q) hdet.le hv
  refine ⟨transmit_bound hq hc h,∑ j, inverseAction M v j,fun i => ?_⟩
  rw [transmit_eq]
  exact congrFun (action hn v) i

open private wave from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
open _root_.RiemannGaussian.HermitianRankTrace

private theorem tilted (x : Coeff n) (u : Inputs (n+2)) (i : Index n) (T : ℝ) :
    diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary
      (generator (paint x T u)).val i = energies x i+T⁻¹*lineValue x (emit u) i := by
  have h : energies x i=∑ l, x l*localValue x l i :=
    FirstGate.energy_from_local_expectations (WithLp.toLp 2 x) i
  rw [diagonal_form,h,lineValue,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  simp only [paint_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

/-- The reference angle absorbs both the projective phase of the
fitting circuit and the constant column of the inverse. -/
private theorem phase_identity {a b c T t w : ℝ}
    (he : c+b=w) :
    turn c (t/T)*wave t (a+T⁻¹*b) = turn a t*turn w (t/T) := by
  rw [turn,wave,turn,turn,←Complex.exp_add,←Complex.exp_add,←he]
  congr 1
  push_cast
  ring

def measured (x y : Coeff n) (a : ℝ) (i : Index n) :=
  frame (generator x) (unitaryEvolution (generator y).val a) i i

def target (q : ℕ) (x : Coeff n) (R : ℝ) :=
  ∃ f : Fin q → Index n, ∃ u : Inputs q → Inputs (n+2),
    Continuous u ∧ (∀ v, u (-v)= -u v) ∧
    ∀ v ∈ box q 2, u v ∈ box (n+2) R ∧ ∀ T : ℝ, 2^(n+2) ≤ T*R →
      ∀ a : ℝ, |a| ≤ 2*T → ∃ z : ℂ, ‖z‖=1 ∧ ∀ j,
        ‖turn (energies x (f j)) a * turn (v j) (a/T) -
          z*measured x (paint x T (u v)) a (f j)‖ ≤ 1/R

theorem realize (hr : 2 ≤ R) (hk : ((n+2:ℕ):ℝ) ≤ R)
    (h : controllable q x R) : target q x R := by
  obtain ⟨f,u,hc,ho,hu,he⟩ := h
  refine ⟨f,u,hc,ho,?_⟩
  intro v hv
  obtain ⟨hb,c,hw⟩ := hu v hv
  refine ⟨hb,fun T hT a ha => ⟨turn c (a/T),unit_turn ..,?_⟩⟩
  have hR : 0 < R := by linarith only [hr]
  have ht : 0 < T := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hT) hR.le
  have hm : mass (T⁻¹ • emit (u v)) ≤ R^2/T := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr ht),←mul_sum]
    rw [inv_mul_eq_div,sq]
    exact div_le_div_of_nonneg_right ((emit_mass hb).trans
      (mul_le_mul_of_nonneg_right hk hR.le)) ht.le
  intro j
  have hj := he T hT a ha _ hm j
  rw [←paint_eq,phaseError,tilted] at hj
  rw [←phase_identity (b:=lineValue x (emit (u v)) (f j)) (hw j),←mul_sub,norm_mul,unit_turn,one_mul,norm_sub_rev]
  exact hj

#print axioms transmit_eq
#print axioms programmable
#print axioms realize

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## Reading the selected phases against a circuit net

Two fits at nearby dates give two circuit labels and one lag.
A trit at a stationary coordinate is determined by these labels
even though both absolute dates and both global phases are free. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda MomentVolume
open Antipodes hiding room band
variable {T R : ℝ} {x : Coeff n} {hq : q ≤ n+2}
open SharpOccupation
open private energy_bound turn_lipschitz remove_phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal
variable {K s : ℕ} {a b l : ℝ} {F : Finset ℂ}

abbrev Report (K s : ℕ) (F : Finset ℂ) :=
  (↥F) × ↥(atMostQuarterCircuitNet K s)

def compareAt (x : Coeff n) (p : Report (n+2) s F) (i : Index n) (a : ℝ) :=
  center x a p.1.val p.2.val i

private theorem adjust (x : Coeff n) (p : Report (n+2) s F)
    (i : Index n) (b l : ℝ) :
    turn (energies x i) b * compareAt x p i (b+l) = compareAt x p i l := by
  have hn : turn (energies x i) b ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_turn]; norm_num)
  unfold compareAt center
  rw [turn_add,mul_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- The scalar is chosen only after the displacement and time are
known. Normalize it before paying the scalar net. -/
private theorem net_fit {y : Coeff n} (hf : Fit y s a) (hF : hasNet F) {z : ℂ} (hz : ‖z‖=1) :
    ∃ p : Report (n+2) s F, ‖z • unitaryEvolution (generator y).val a-
      p.1.val • p.2.val.val‖ ≤ 29/80 := by
  obtain ⟨d,hd,C,hC,he⟩ := hf
  obtain ⟨W,hW,hn⟩ := atMostQuarterCircuitNet_cover C hC
  obtain ⟨c,hc,hclose⟩ := hF (z*d) (by rw [norm_mul,hz,hd,one_mul])
  let A := unitaryEvolution (generator y).val a
  have ha : ‖z • A-(z*d) • C.eval.val‖ ≤ 1/10 := by
    rw [←smul_smul,←smul_sub,norm_smul,hz,one_mul]
    exact he
  have hb : ‖(z*d) • C.eval.val-(z*d) • W.val‖ ≤ 1/4 := by
    rw [←smul_sub,norm_smul,norm_mul,hz,hd,one_mul,one_mul]
    simpa only [dist_eq_norm] using hn
  have hw : ‖(z*d) • W.val-c • W.val‖ ≤ 1/80 := by
    rw [←sub_smul,norm_smul,CStarRing.norm_of_mem_unitary W.2,mul_one]
    exact hclose
  refine ⟨(⟨c,hc⟩,⟨W,hW⟩),?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((z*d) • C.eval.val) _).trans
  apply le_trans (add_le_add ha ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hw)))
  norm_num

private theorem sample_row {y : Coeff n} {p : Report (n+2) s F} {z : ℂ}
    (h : ‖z • unitaryEvolution (generator y).val a-p.1.val • p.2.val.val‖ ≤ 29/80)
    (x : Coeff n) (i : Index n) :
    let V := (generator x).2.isHermitian.eigenvectorUnitary
    ‖z*measured x y a i-p.1.val*(V⁻¹*p.2.val*V).val i i‖ ≤ 29/80 := by
  intro V
  let U := unitaryEvolution (generator y).val a
  let W := p.2.val.val
  have hh : ‖V.valᴴ*(z • U-p.1.val • W)*V.val‖ ≤ 29/80 := by
    rw [CStarRing.norm_mul_mem_unitary _ V.2,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem V.2)]
    exact h
  have h' := (norm_entry_le_l2_opNorm _ i i).trans hh
  rw [mul_sub,Matrix.mul_smul,Matrix.mul_smul,sub_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply] at h'
  exact h'

private theorem observe_row {i : Index n} {a b l w : ℝ} (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (ht : 0 < T) (ha : Antipodes.band T a)
    (hl : |b+l-a| ≤ 1/(40*((n+2:ℕ):ℝ)^2)) (hw : |w| ≤ 2)
    {p : Report (n+2) s F}
    (h : let V := (generator x).2.isHermitian.eigenvectorUnitary
      ‖turn (energies x i) a*turn w (a/T)-p.1.val*(V⁻¹*p.2.val*V).val i i‖ ≤ 3/8) :
    ‖turn (energies x i) b * turn w 1-compareAt x p i l‖ ≤ 21/50 := by
  have he : ‖turn (energies x i) (b+l)-turn (energies x i) a‖ ≤ 1/40 := by
    apply (turn_lipschitz ..).trans
    apply (mul_le_mul hl ((energy_bound x i).trans hx) (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  have h' : ‖turn w (a/T)-compareAt x p i (b+l)‖ ≤ 2/5 :=
    remove_phase _ _ _ _ (unit_turn ..) (unit_turn ..) he h
  have hv : |1-a/T| ≤ 1/100 := by
    rw [abs_sub_comm,div_sub_one ht.ne',abs_div,abs_of_pos ht,div_le_iff₀ ht]
    exact (show |a-T| ≤ T/100 from ha).trans_eq (by ring)
  have hh := (turn_lipschitz w 1 (a/T)).trans (mul_le_mul hv hw (abs_nonneg _) (by norm_num))
  rw [←adjust x p i b l,←mul_sub,norm_mul,unit_turn,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh h').trans (by norm_num))

theorem snapshot (hF : hasNet F) (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hr : 80 ≤ R) (ht : 0 < T) (ha : Antipodes.band T a)
    (hl : |b+l-a| ≤ 1/(40*((n+2:ℕ):ℝ)^2))
    {y : Coeff n} (hf : Fit y s a) {v : Inputs q} (hv : v ∈ box q 2)
    {f : Fin q → Index n}
    (hm : ∃ z : ℂ, ‖z‖=1 ∧ ∀ j,
      ‖turn (energies x (f j)) a * turn (v j) (a/T) - z*measured x y a (f j)‖ ≤ 1/R) :
    ∃ p : Report (n+2) s F, ∀ j,
      ‖turn (energies x (f j)) b * turn (v j) 1-compareAt x p (f j) l‖ ≤ 21/50 := by
  obtain ⟨z,hz,h⟩ := hm
  obtain ⟨p,hp⟩ := net_fit hf hF hz
  refine ⟨p,fun j => observe_row hx ht ha hl (hv j) ?_⟩
  have hh := sample_row (p:=p) (z:=z) (y:=y) (a:=a) hp x (f j)
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h j) hh).trans _)
  have h' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 80) hr
  linarith only [h']

#print axioms snapshot

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs

/-! ## Excluding close dates at opposite points of an entire path

The grid only resolves the difference of the two dates. Its
polynomial prefactor fits into the trit count even when the
number of controlled levels is a small power of the register. -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
open Repulsion UniformResponse SpectralJets.MomentResponse.FiniteDates
open SpectralJets.MomentResponse.LinearSections
variable {n q : ℕ} {B : ℝ}
open Retimed PhaseMiranda MomentVolume
open Antipodes hiding room band
variable {T R : ℝ} {x : Coeff n} {hq : q ≤ n+2}
open SharpOccupation
variable {K s : ℕ} {a b : ℝ} {F : Finset ℂ}

def span (q : ℕ) : ℕ := 2^(q/2)
def delay (q : ℕ) := (span q:ℝ)/2
abbrev Bin (K q : ℕ) := Fin (Orbit.mesh K*span q+1)
def lag (p : Bin K q) := (p.val:ℝ)/Orbit.mesh K - delay q

private theorem grid (hp : 0 < K) (h : |a-b| ≤ delay q) :
    ∃ p : Bin K q, |b+lag p-a| ≤ 1/(40*(K:ℝ)^2) := by
  let m : ℝ := Orbit.mesh K
  have hm : 0 < m := by unfold m Orbit.mesh; positivity
  let z := a-b+delay q
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hz : 0 ≤ z := by unfold z;linarith only [h₁]
  have hl : z ≤ span q := by unfold z delay;unfold delay at h₂;linarith only [h₂]
  let y := m*z
  have hy := mul_nonneg hm.le hz
  have hh : y ≤ ((Orbit.mesh K*span q:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hl hm.le
  let r := ⌊y⌋₊
  have hr : r ≤ Orbit.mesh K*span q := by exact_mod_cast (Nat.floor_le hy).trans hh
  refine ⟨⟨r,Nat.lt_succ_of_le hr⟩,?_⟩
  change |b+((r:ℝ)/m-delay q)-a| ≤ _
  have hb : (r:ℝ)/m ≤ z := (div_le_iff₀' hm).mpr (Nat.floor_le hy)
  have he : z ≤ ((r:ℝ)+1)/m := (le_div_iff₀' hm).mpr (Nat.lt_floor_add_one y).le
  rw [add_div] at he
  have h' : m = 40*(K:ℝ)^2 := by simp only [m,Orbit.mesh,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  unfold z at hb he
  rw [←h',abs_of_nonpos (by linarith only [hb])]
  linarith only [he]

abbrev Pair (K q s : ℕ) (F : Finset ℂ) :=
  Bin K q × Report K s F × Report K s F

private theorem bin_bound (hk : 1 ≤ K) (ht : K ≤ q^32) :
    Fintype.card (Bin K q) ≤ 2^(7+(16+2*(q/256))*32+q/2) := by
  have hh : K^2 ≤ 2^((16+2*(q/256))*32) := by
    refine (Nat.pow_le_pow_left ht 2).trans ?_
    rw [←pow_mul,mul_comm 32 2,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (square_price q) _
  have hp : 0 < Orbit.mesh K*span q := by unfold Orbit.mesh span;positivity
  rw [Fintype.card_fin,pow_add,pow_add]
  have hx : Orbit.mesh K*span q+1 ≤ (128*K^2)*span q := by
    unfold Orbit.mesh at *
    rw [mul_assoc] at hp ⊢
    rw [mul_assoc]
    omega
  exact hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))

private theorem cardinal (h : 8192+128*F.card ≤ q) (hk : q ≤ K)
    (ht : K ≤ q^32) (hs : s ≤ allowance K q) :
    q*(3*Fintype.card (Pair K q s F)) < 3^Fintype.card (Kept (∅ : Finset (Fin q))) := by
  let a := 6+q/64+(1+q/32)
  have hn : (atMostQuarterCircuitNet K s).card ≤ 2^a := by
    have hh := (atMostQuarterCircuitNet_card_real_le K s).trans
      (net_size (by omega) hk hs)
    exact_mod_cast hh
  have hf : Fintype.card (Report K s F) ≤ 2^(F.card+a) := by
    simp only [Report,Fintype.card_prod,Fintype.card_coe,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le hn
  have h' := bin_bound (by omega : 1 ≤ K) ht
  rw [kept_size,card_empty,Nat.sub_zero]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) q)
  rw [Fintype.card_prod,Fintype.card_prod]
  apply lt_of_le_of_lt (Nat.mul_le_mul ((Nat.le_succ q).trans (binary_envelope q))
    (Nat.mul_le_mul (by norm_num : 3 ≤ (2:ℕ)^2) (Nat.mul_le_mul h' (Nat.mul_le_mul hf hf))))
  simp only [←pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by unfold a; omega)

def digitTest (x : Coeff n) (f : Fin q → Index n) (p : Pair (n+2) q s F)
    (j : Kept (∅ : Finset (Fin q))) :=
  reads (compareAt x p.2.1 (f j.val) (lag p.1)) (compareAt x p.2.2 (f j.val) 0)

def vector (w : Code (∅ : Finset (Fin q))) (i : Fin q) (t : ℝ) : Inputs q :=
  fun j => blend w i t ⟨j,notMem_empty _⟩

private theorem vector_bound (w : Code (∅ : Finset (Fin q))) (i : Fin q)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : vector w i t ∈ box q 2 :=
  fun _ => blend_bound w i ht _

theorem opposite_path {r : ℕ} (hF : hasNet F) (hx : mass x ≤ ((n+2:ℕ):ℝ)^2)
    (hr : 80 ≤ R) (ht : 0 < T) (hT : 2^(n+2) ≤ T*R)
    (h : 8192+128*F.card ≤ r+1) (hk : r+1 ≤ n+2) (hK : n+2 ≤ (r+1)^32)
    (hs : s ≤ allowance (n+2) (r+1)) (hc : target (r+1) x R) :
    ∃ u : Fin (r+1) → ℝ → Inputs (n+2),
      (∀ i, Continuous (u i)) ∧
      (∀ i a, a ∈ Set.Icc (0:ℝ) 1 → u i a ∈ box (n+2) R) ∧
      (∀ i j : Fin (r+1), i.val+1=j.val → u i 1=u j 0) ∧
      u (Fin.last r) 1= -u 0 0 ∧
      ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ a b, Antipodes.band T a → Antipodes.band T b →
        Fit (paint x T (u i t)) s a → Fit (paint x T (-u i t)) s b →
        delay (r+1) < |a-b| := by
  obtain ⟨f,g,hg,ho,hw⟩ := hc
  let P := digitTest (s:=s) (F:=F) x f
  obtain ⟨w,havoid⟩ := avoid P (fun _ _ => reads_unique ..) (cardinal h hk hK hs)
  let u (i : Fin (r+1)) (t : ℝ) := g (vector w i t)
  refine ⟨u,fun i => hg.comp (show Continuous (vector w i) from ?_),
    fun i a ha => (hw _ (vector_bound w i ha)).1,?_,?_,?_⟩
  · exact continuous_pi fun _ =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  · intro i j hij
    unfold u
    congr 1
    funext k
    simp [vector,blend,hij]
  · unfold u
    rw [←ho]
    congr 1
    funext j
    simp [vector,blend,stage_last,stage_zero,angle_flip]
  intro i t ht' a b ha hb h₁ h₂
  by_contra! he
  obtain ⟨p,hp⟩ := grid (by omega : 0 < n+2) he
  let v := vector w i t
  have hv : v ∈ box (r+1) 2 := vector_bound w i ht'
  have hv' : -v ∈ box (r+1) 2 := fun j => by rw [Pi.neg_apply,abs_neg];exact hv j
  have hbnd (z : ℝ) (hz : Antipodes.band T z) : |z| ≤ 2*T := by
    rw [abs_of_pos ((half_pos ht).trans_le (band_bounds hz).1)]
    exact (band_bounds hz).2
  have hf : Fit (paint x T (g (-v))) s b := by rw [ho];exact h₂
  obtain ⟨c,hc'⟩ := snapshot hF hx hr ht ha hp h₁ hv ((hw v hv).2 T hT a (hbnd _ ha))
  have hz : |b+0-b| ≤ 1/(40*((n+2:ℕ):ℝ)^2) := by rw [add_zero,sub_self,abs_zero]; positivity
  obtain ⟨d,hd⟩ := snapshot hF hx hr ht hb hz hf hv' ((hw (-v) hv').2 T hT b (hbnd _ hb))
  apply havoid i (p,c,d)
  intro j hj
  have hj' : v j.val=angle (stage w i.val j) := fixed_blend w i t j hj
  refine ⟨turn (energies x (f j.val)) b,unit_turn ..,?_,?_⟩
  · rw [←hj']; exact hc' j.val
  rw [←hj']; exact hd j.val

#print axioms opposite_path

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
