import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Words
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.HahnBanach
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Condition
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.PhaseMiranda.Interpolation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Windows

/-! # Antipodal paths with a missing digit

Turn each coordinate over in order. Away from the moving coordinate,
a record determines the starting word. If there are too few records,
some entire path avoids them. -/

open Finset Filter Topology MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates
variable {K : ℕ}
variable {S : Finset (Fin K)}

abbrev Digit := Option Bool
abbrev Code (S : Finset (Fin K)) := Kept S → Digit

def flipDigit (d : Digit) := d.map (!·)

theorem flip_twice (d : Digit) : flipDigit (flipDigit d) = d := by
  cases d <;> simp [flipDigit]

def stage (u : Code S) (r : ℕ) (j : Kept S) :=
  if j.val.val < r then flipDigit (u j) else u j

theorem stage_zero (u : Code S) (j : Kept S) : stage u 0 j = u j := by simp [stage]

theorem stage_last (u : Code S) (j : Kept S) : stage u K j = flipDigit (u j) :=
  if_pos j.val.isLt

theorem stage_same (u : Code S) (i : Fin K) (j : Kept S) (hne : j.val ≠ i) :
    stage u (i.val+1) j = stage u i.val j := by
  have h : j.val.val ≠ i.val := fun he => hne (Fin.ext he)
  simp only [stage,show j.val.val < i.val+1 ↔ j.val.val < i.val by omega]

private theorem decode {u v : Code S} (i : Fin K) (j : Kept S)
    (h : stage u i.val j = stage v i.val j) : u j = v j := by
  unfold stage at h
  split at h
  · simpa only [flip_twice] using congrArg flipDigit h
  exact h

/-- One record per edge would encode all starting words by appending
the index of the edge and one missing digit. -/
theorem avoid {P : Type} [Fintype P] (R : P → Kept S → Digit → Prop)
    (hu : ∀ p j d e, R p j d → R p j e → d=e)
    (hc : K*(3*Fintype.card P) < 3^Fintype.card (Kept S)) :
    ∃ u : Code S, ∀ i : Fin K, ∀ p, ¬∀ j : Kept S, j.val ≠ i → R p j (stage u i.val j) := by
  classical
  by_contra h
  have hex (u : Code S) : ∃ i : Fin K, ∃ p, ∀ j : Kept S, j.val ≠ i → R p j (stage u i.val j) := by
    by_contra hh
    exact h ⟨u,fun i p he => hh ⟨i,p,he⟩⟩
  choose i p hp using hex
  let extra (u : Code S) (k : Fin K) := if h : k ∉ S then u ⟨k,h⟩ else none
  let lab (u : Code S) := (i u,extra u (i u),p u)
  have hin : Function.Injective lab := by
    intro u v he
    obtain ⟨hi,h'⟩ := Prod.mk.inj he
    obtain ⟨hd,he'⟩ := Prod.mk.inj h'
    funext j
    by_cases hj : j.val = i u
    · rw [←hi,←hj] at hd
      simpa only [extra,dif_pos j.property,Subtype.coe_eta] using hd
    apply decode (i u) j
    apply hu (p u) j _ _ (hp u j hj)
    rw [hi,he']
    exact hp v j (hi ▸ hj)
  apply hc.not_ge
  simpa only [Code,Digit,Fintype.card_fun,Fintype.card_option,Fintype.card_bool,
    Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective lab hin

def angle : Digit → ℝ
  | none => 0
  | some true => Real.pi / 3
  | some false => -(Real.pi / 3)

theorem angle_flip (d : Digit) : angle (flipDigit d) = -angle d := by
  rcases d with _|(_|_) <;> simp [flipDigit,angle]

theorem angle_bound (d : Digit) : |angle d| ≤ 2 := by
  have h : |Real.pi / 3| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_lt_four]⟩
  rcases d with _|(_|_)
  · simp [angle]
  · exact (abs_neg _).le.trans h
  exact h

def blend (u : Code S) (i : Fin K) (a : ℝ) (j : Kept S) :=
  (1-a)*angle (stage u i.val j)+a*angle (stage u (i.val+1) j)

theorem fixed_blend (u : Code S) (i : Fin K) (a : ℝ) (j : Kept S) (hne : j.val ≠ i) :
    blend u i a j = angle (stage u i.val j) := by
  rw [blend,stage_same u i j hne]
  ring

theorem blend_bound (u : Code S) (i : Fin K) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (j : Kept S) :
    |blend u i a j| ≤ 2 := by
  have hp := sub_nonneg.mpr ha.2
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg ha.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (angle_bound _) hp)
    (mul_le_mul_of_nonneg_left (angle_bound _) ha.1)).trans_eq (by ring)

#print axioms avoid

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## Fields dual to selected level velocities

A lower bound on linear combinations of the selected response
columns gives a bounded readout of each coefficient. Extend this
readout to ambient field space and evaluate on the unit vectors. -/

open Finset Filter Topology MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates
variable {K : ℕ}
open Matrix
variable {S : Finset (Fin K)} {c : ℝ}

private theorem readout (L : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ)) (j : Fin K)
    (hc : 0 < c) (hn : ∀ v, c * ‖v j‖ ≤ ‖L v‖) :
    ∃ g : (Fin K → ℝ) →L[ℝ] ℝ, ‖g‖ ≤ c⁻¹ ∧ ∀ v, g (L v) = v j := by
  have eq (v w : Fin K → ℝ) (h : L v = L w) : v j = w j := by
    have h₁ := hn (v-w)
    rw [map_sub,h,sub_self,norm_zero,Pi.sub_apply] at h₁
    by_contra hne
    exact h₁.not_gt (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have lift (x : LinearMap.range L) : ∃ v, L v = x.val := x.property
  choose a ha using lift
  let f : LinearMap.range L →ₗ[ℝ] ℝ :=
    { toFun := fun x => a x j
      map_add' := by
        intro x y
        exact eq _ (a x+a y) (by rw [ha,map_add,ha,ha]; rfl)
      map_smul' := by
        intro r x
        change a (r • x) j = (r • a x) j
        exact eq _ _ (by rw [ha,map_smul,ha]; rfl) }
  have hb (x : LinearMap.range L) : ‖f x‖ ≤ c⁻¹ * ‖x‖ := by
    rw [le_inv_mul_iff₀ hc]
    change c * ‖a x j‖ ≤ ‖x.val‖
    exact (hn _).trans_eq (congrArg norm (ha x))
  obtain ⟨g,hg,hn'⟩ := exists_extension_norm_eq (LinearMap.range L) (f.mkContinuous c⁻¹ hb)
  refine ⟨g,hn'.le.trans (f.mkContinuous_norm_le (inv_nonneg.mpr hc.le) hb),fun v => ?_⟩
  let x : LinearMap.range L := ⟨L v, v, rfl⟩
  exact (hg x).trans (eq (a x) v (ha x))

private theorem expand (x : Fin K → ℝ) (g : (Fin K → ℝ) →L[ℝ] ℝ) :
    ∑ i, g (Pi.single i 1) * x i = g x := by
  have he : ∑ i, x i • (Pi.single i 1 : Fin K → ℝ) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [←he,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- The j-th dual field vanishes on all other retained columns. -/
theorem dual (M : Matrix (Fin K) (Fin K) ℝ) (hc : 0 < c)
    (h : Controls (M.map Complex.ofReal) S c) (j : Kept S) :
    ∃ w : Fin K → ℝ, (∀ i, |w i| ≤ c⁻¹) ∧
      ∀ k : Kept S, (∑ i, w i * M i k.val) = if j=k then 1 else 0 := by
  classical
  let A : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i a => if a ∈ S then 0 else M i a
  have hn (v : Fin K → ℝ) : c * ‖v j.val‖ ≤ ‖A.mulVecLin v‖ := by
    let u : Fin K → ℂ := fun a => if a ∈ S then 0 else (v a:ℂ)
    obtain ⟨i,hi⟩ := h u (fun a ha => if_pos ha) j.val
    have hw : ((M.map Complex.ofReal) *ᵥ u) i = ((A.mulVecLin v i : ℝ):ℂ) := by
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Complex.ofReal_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S <;> simp [u,A,ha]
    rw [hw,Complex.norm_real,show u j.val = (v j.val:ℂ) from if_neg j.property,
      Complex.norm_real] at hi
    exact hi.trans (norm_le_pi_norm _ i)
  obtain ⟨g,hg,he⟩ := readout A.mulVecLin j.val hc hn
  refine ⟨fun i => g (Pi.single i 1),fun i => ?_,fun k => ?_⟩
  · have h' := g.le_opNorm (Pi.single i 1)
    rw [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] at h'
    exact h'.trans hg
  have hv : (fun i => M i k.val) = A.mulVecLin (Pi.single k.val 1) := by
    funext i
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,A,k.property]
  exact (expand (fun i => M i k.val) g).trans (by
    rw [hv,he,Pi.single_apply,Subtype.val_inj])

#print axioms dual

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## Resolving a sign from two opposite observations

The unknown common phase cancels. The resulting three points
are at distance √3. This leaves room for four observation errors
of 21/50 each. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates

theorem unit_turn (x t : ℝ) : ‖turn x t‖ = 1 := by simp [turn,Complex.norm_exp]

theorem turn_add (x a b : ℝ) : turn x (a+b) = turn x a * turn x b := by
  rw [turn,turn,turn,←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem root_angle (d e : Digit) (h : d ≠ e) :
    Real.cos (2*(angle d-angle e)) = -(1/2) := by
  have h₁ : Real.cos (2*(Real.pi/3)) = -(1/2) := by
    rw [Real.cos_two_mul,Real.cos_pi_div_three]
    norm_num
  have h₂ : Real.cos (2*(2*(Real.pi/3))) = -(1/2) := by
    rw [Real.cos_two_mul,h₁]
    norm_num
  have hm₁ := (Real.cos_neg (2*(Real.pi/3))).trans h₁
  have hm₂ := (Real.cos_neg (2*(2*(Real.pi/3)))).trans h₂
  rcases d with _|(_|_) <;> rcases e with _|(_|_) <;> try exact (h rfl).elim
  all_goals
    simp only [angle]
    first
    | exact Eq.trans (congrArg Real.cos (by ring)) h₁
    | exact Eq.trans (congrArg Real.cos (by ring)) h₂
    | exact Eq.trans (congrArg Real.cos (by ring)) hm₁
    | exact Eq.trans (congrArg Real.cos (by ring)) hm₂

private theorem root_distance (d e : Digit) (h : d ≠ e) :
    ‖turn (angle d) 2-turn (angle e) 2‖^2 = 3 := by
  let x := 2*(angle d-angle e)
  let z := Complex.exp ((↑(-x):ℂ)*Complex.I)
  have he : turn (angle d) 2 = z * turn (angle e) 2 := by
    unfold z
    rw [turn,turn,←Complex.exp_add]
    congr 1
    unfold x
    push_cast
    ring
  rw [he,←sub_one_mul,norm_mul,unit_turn,mul_one]
  have h₁ := root_angle d e h
  change Real.cos x = _ at h₁
  have hc : Real.cos (-x) = -(1/2) := (Real.cos_neg x).trans h₁
  have hs := Real.sin_sq_add_cos_sq (-x)
  rw [hc] at hs
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero]
  unfold z
  rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,hc]
  linarith only [hs]

/-- Reading two phases after allowing an arbitrary rotation
common to the two samples. -/
def reads (u v : ℂ) (d : Digit) :=
  ∃ b : ℂ, ‖b‖ = 1 ∧ ‖b*turn (angle d) 1-u‖ ≤ 21/50 ∧
    ‖b*turn (-angle d) 1-v‖ ≤ 21/50

private theorem divide_sign (b : ℂ) (d : Digit) :
    b*turn (angle d) 1 = (b*turn (-angle d) 1)*turn (angle d) 2 := by
  rw [mul_assoc,turn,turn,turn,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem reads_unique (u v : ℂ) (d e : Digit) (hd : reads u v d) (he : reads u v e) : d=e := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := hd
  obtain ⟨b,_,hb₁,hb₂⟩ := he
  let p := a*turn (-angle d) 1
  let q := b*turn (-angle e) 1
  let r := turn (angle d) 2
  let s := turn (angle e) 2
  rw [divide_sign a d] at ha₁
  rw [divide_sign b e] at hb₁
  have h₁ : ‖p*r-q*s‖ ≤ 21/50+21/50 :=
    (norm_sub_le_norm_sub_add_norm_sub _ u _).trans
      (add_le_add ha₁ ((norm_sub_rev ..).le.trans hb₁))
  have h₂ : ‖q*s-p*s‖ ≤ 21/50+21/50 := by
    unfold s
    rw [←sub_mul,norm_mul,unit_turn,mul_one]
    exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
      (add_le_add hb₂ ((norm_sub_rev ..).le.trans ha₂))
  have h := (norm_sub_le_norm_sub_add_norm_sub _ (q*s) _).trans (add_le_add h₁ h₂)
  rw [←mul_sub,norm_mul,show ‖p‖ = 1 by unfold p; rw [norm_mul,ha,unit_turn,mul_one],one_mul] at h
  by_contra hne
  have hz := pow_le_pow_left₀ (norm_nonneg _) h 2
  exact (show ¬ (3:ℝ) ≤ (21/50+21/50+(21/50+21/50))^2 by norm_num)
    ((root_distance d e hne).symm.le.trans hz)

#print axioms reads_unique

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## Realizing independent trits on the physical path

Use the dual fields on the retained levels to synthesize an arbitrary
point of the sign cube. The same field map works on all its edges. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}

def full (n : ℕ) := Function.Embedding.refl (Fin (n+2))

def emit (u : Inputs (n+2)) : Coeff n :=
  fun l => ∑ i, if l=axisIndex (full n) i then u i else 0

def paint (x : Coeff n) (T : ℝ) (u : Inputs (n+2)) :=
  displaced (full n) x (T⁻¹ • u)

theorem emit_smul (u : Inputs (n+2)) (r : ℝ) :
    emit (r • u) = r • emit u := by
  funext l
  simp only [emit,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem paint_eq (x : Coeff n) (T : ℝ) (u : Inputs (n+2)) :
    paint x T u = x+T⁻¹ • emit u := by
  change x+emit (T⁻¹ • u) = _
  rw [emit_smul]

theorem emit_mass {u : Inputs (n+2)} {A : ℝ} (hu : u ∈ box (n+2) A) :
    mass (emit u) ≤ (n+2:ℕ)*A := by
  have hh (l : PathLabel n) : |emit u l| ≤ ∑ i, |if l=axisIndex (full n) i then u i else 0| :=
    abs_sum_le_sum_abs ..
  apply (sum_le_sum (fun l _ => hh l)).trans
  rw [sum_comm]
  have he (i) : (∑ l, |if l=axisIndex (full n) i then u i else 0|) = |u i| := by
    simp [apply_ite abs]
  simp_rw [he]
  exact (sum_le_sum (fun i _ => hu i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem reading (x : Coeff n) (u : Inputs (n+2)) (i : Index n) :
    lineValue x (emit u) i = ∑ j, u j*localValue x (.inl (j,2)) i := by
  simp only [lineValue,emit,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (axisIndex (full n) j),if_pos rfl]
  · rfl
  · intro k _ hk
    rw [if_neg hk,zero_mul]
  exact fun h => (h (mem_univ _)).elim

def write (g : Kept S → Inputs K) (w : Kept S → ℝ) : Inputs K :=
  fun i => ∑ j, w j * g j i

theorem write_neg (g : Kept S → Inputs K) (w : Kept S → ℝ) :
    write g (-w) = -write g w := by
  funext i
  simp [write]

theorem continuous_write (g : Kept S → Inputs K) : Continuous (write g) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply j).mul continuous_const

theorem write_cost (h : 1 ≤ K) : (K:ℝ)*(2*(Orbit.r K^8)⁻¹) ≤ Orbit.horizon K := by
  have h₀ := Orbit.r_pos K
  have hK : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
  apply (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ 2*(Orbit.r K^8)⁻¹)).trans
  rw [Orbit.horizon,Orbit.r,div_pow,one_pow,one_div,inv_inv,←pow_mul,←pow_succ',←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold Orbit.rate; omega)

theorem fields {x : Coeff n} {f : Labels n} {S : Finset (Fin (n+2))}
    (h : Controls (sites (WithLp.toLp 2 x) f) S (Orbit.r (n+2)^8)) :
    ∃ g : Kept S → Inputs (n+2), ∀ w : Kept S → ℝ,
      (∀ j, |w j| ≤ 2) →
      write g w ∈ box (n+2) (Orbit.horizon (n+2)) ∧
      ∀ j : Kept S, lineValue x (emit (write g w)) (f j.val) = w j := by
  let K := n+2
  let M : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun i j => localValue x (.inl (i,2)) (f j)
  let c := Orbit.r K^8
  have hc : 0 < c := pow_pos (Orbit.r_pos K) 8
  choose g hg hr using dual M hc h
  refine ⟨g,fun w hw => ⟨fun i => ?_,fun j => ?_⟩⟩
  · apply (abs_sum_le_sum_abs ..).trans
    have hb (j : Kept S) : |w j*g j i| ≤ 2*c⁻¹ := by
      rw [abs_mul]
      exact mul_le_mul (hw j) (hg j i) (abs_nonneg _) two_pos.le
    apply (sum_le_sum (fun j _ => hb j)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,kept_size]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)).trans
      (write_cost (by omega))
  rw [reading]
  change ∑ i, write g w i * M i j.val = _
  simp_rw [write,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,hr]
  simp

#print axioms fields

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## A common phase reference for the two observations

Sample the first circuit at a discretized lag from the second.
In the frame of the central Hamiltonian, each sampled diagonal
gives the corresponding trit up to the unknown phase of the
second observation. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
open private turn_lipschitz from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Retimed.Signal

def late (K : ℕ) : ℝ := 2^(780040*K)
def band (T a : ℝ) := |a-T| ≤ T/100
def room (K : ℕ) := box K (Orbit.horizon K)
def half (K : ℕ) : ℝ := (Orbit.width K:ℝ)/2

def Fit (x : Coeff n) (s : ℕ) (a : ℝ) :=
  HasProjectiveCircuitApproximation (n+2) (1/10) s (unitaryEvolution (generator x).val a)

theorem late_pos {T : ℝ} (h : late K ≤ T) : 0 < T :=
  (show 0 < late K by unfold late; positivity).trans_le h

theorem band_bounds {T a : ℝ} (h : band T a) : T/2 ≤ a ∧ a ≤ 2*T := by
  have h₀ := abs_nonneg (a-T)
  unfold band at h
  have h₁ := abs_le.mp h
  constructor <;> linarith only [h₀,h₁.1,h₁.2]

theorem band_price {T a : ℝ} (hk : 1 ≤ K) (hT : late K ≤ T) (h : band T a) :
    ((2:ℝ)^K)^20*(1*(2*Orbit.horizon K)^2) ≤ a := by
  apply le_trans _ (band_bounds h).1
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans _ hT
  rw [Orbit.horizon,one_mul,←pow_succ',←pow_mul,←pow_mul,←pow_add,←pow_succ,late]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem opposite {u : Inputs K} (hu : u ∈ room K) : -u ∈ room K := by
  intro j
  rw [Pi.neg_apply,abs_neg]
  exact hu j

abbrev Datum (K : ℕ) (F : Finset ℂ) :=
  (↥F) × (↥(atMostQuarterCircuitNet K (budget K)))

def value (x : Coeff n) {F : Finset ℂ} (a : ℝ) (p : Datum (n+2) F) (i : Index n) :=
  center x a p.1.val p.2.val i

private theorem refocus (x : Coeff n) {F : Finset ℂ} (p : Datum (n+2) F)
    (i : Index n) (b l : ℝ) :
    turn (energies x i) b * value x (b+l) p i = value x l p i := by
  have hn : turn (energies x i) b ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [unit_turn]; norm_num)
  unfold value center
  rw [turn_add,mul_inv,←mul_assoc,←mul_assoc,mul_inv_cancel₀ hn,one_mul]

private theorem phase_scale (x : Coeff n) (f : Labels n) (u : Inputs (n+2))
    (j : Fin (n+2)) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    turn (predicted x (r⁻¹ • emit u) 0 1 f j) (z*r) =
      turn (lineValue x (emit u) (f j)) z := by
  have he : predicted x (r⁻¹ • emit u) 0 1 f j =
      r⁻¹ * lineValue x (emit u) (f j) := by
    rw [predicted,zero_mul,zero_add,one_mul,lineValue,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Pi.smul_apply,smul_eq_mul,mul_assoc];rfl
  rw [he,turn,turn]
  congr 3
  push_cast
  field_simp

theorem record {x : Coeff n} {F : Finset ℂ} (f : Labels n) (hF : hasNet F)
    (hr : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) {T a b l : ℝ}
    (hT : late (n+2) ≤ T) (ha : band T a)
    (hv : |b+l-a| ≤ 1/(40*((n+2:ℕ):ℝ)^2))
    {u : Inputs (n+2)} (hu : u ∈ room (n+2))
    (hf : Fit (paint x T u) (budget (n+2)) a) :
    ∃ p : Datum (n+2) F, ∀ j, ∀ w : ℝ, |w| ≤ 2 → lineValue x (emit u) (f j) = w →
      ‖turn (energies x (f j)) b * turn w 1-value x l p (f j)‖ ≤ 21/50 := by
  let K := n+2
  let r := Orbit.horizon K
  let y : Coeff n := r⁻¹ • emit u
  let z := a/T*r
  have hp : 0 < r := Orbit.horizon_pos K
  have hp' := late_pos hT
  have h₁ : 0 < a := (half_pos hp').trans_le (band_bounds ha).1
  have h₂ : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hy : mass y ≤ ((2:ℝ)^K)^2 := by
    have hK : (K:ℝ) ≤ 2^K := by exact_mod_cast Nat.lt_two_pow_self.le
    have h := emit_mass hu
    simp only [y,mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),←mul_sum]
    apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr hp).le).trans
    rw [mul_comm (_:ℝ) (Orbit.horizon _),inv_mul_cancel_left₀ hp.ne']
    exact hK.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num))
  have hz : z ∈ Set.Icc (0:ℝ) (2*r) :=
    ⟨mul_nonneg (div_nonneg h₁.le hp'.le) hp.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hp').mpr (band_bounds ha).2) hp.le⟩
  have he : shiftField x y a z = paint x T u := by
    unfold y
    rw [shiftField,paint_eq,smul_smul]
    congr 2
    unfold z
    field_simp
  let v := b+l-a
  have ha' := approximation x y hr hy (le_refl (1:ℝ)) (by linarith only [h₂] : 1 ≤ 2*r)
    (band_price (by omega) hT ha) hz (by norm_num : |(0:ℝ)|+|0| ≤ 1)
  have hfit : a+0*z+0 ∈ visitSet (generator (shiftField x y a z)) (budget K) (1/10) := by
    rw [zero_mul,add_zero,add_zero,he]
    exact hf
  obtain ⟨c,W,h⟩ := sample x y f hx (by rwa [sub_zero] : |v-0| ≤ _) ha' hfit F hF
  let p : Datum K F := (c,W)
  refine ⟨p,fun j w hw hval => ?_⟩
  let i := f j
  have h' : ‖turn (predicted x y 0 1 f j) z-value x (a+v) p i‖ ≤ 2/5 := h j
  unfold z y at h'
  rw [show a+v=b+l by unfold v; ring,phase_scale x f u j hp (a/T),hval] at h'
  have hv' : |1-a/T| ≤ 1/100 := by
    rw [abs_sub_comm,div_sub_one hp'.ne',abs_div,abs_of_pos hp',div_le_iff₀ hp']
    exact (show |a-T| ≤ T/100 from ha).trans_eq (by ring)
  have hl := (turn_lipschitz w 1 (a/T)).trans (mul_le_mul hv' hw (abs_nonneg _) (by norm_num))
  rw [←refocus x p i b l,←mul_sub,norm_mul,unit_turn,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hl h').trans (by norm_num))

#print axioms record

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes

/-! ## An entire path with no short opposite lag

The trit lost while crossing an edge is paid for explicitly.
One common lag label and two circuit labels suffice for every
other trit. -/

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
noncomputable section
open FiniteDates Dephasing.PairedFields
variable {K n : ℕ}
open Repulsion UniformResponse Retimed SharpOccupation
open MomentVolume PhaseMiranda
variable {S : Finset (Fin K)}
open private probe_count near_probe sample_time from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Windows

abbrev Ticket (K : ℕ) (F : Finset ℂ) :=
  Orbit.probes K × Datum K F × Datum K F

theorem tickets {F : Finset ℂ} (hk : 4096+128*F.card ≤ K)
    (hs : S.card ≤ K/8) :
    K*(3*Fintype.card (Ticket K F)) < 3^Fintype.card (Kept S) := by
  let a := 6+K/64+(1+K/32)
  let d := Fintype.card (Kept S)
  have hd : d = K-S.card := kept_size S
  have hc : (2:ℕ)^(3*(d/2)) ≤ 3^d := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by norm_num : (2:ℕ)^3 ≤ 3^2) _).trans
      (by rw [←pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn : (atMostQuarterCircuitNet K (budget K)).card ≤ 2^a := by
    have hh := (atMostQuarterCircuitNet_card_real_le K (budget K)).trans
      (net_size (by omega) le_rfl (le_refl (budget K)))
    exact_mod_cast hh
  have hf : Fintype.card (Datum K F) ≤ 2^(F.card+a) := by
    simp only [Datum,Fintype.card_prod,Fintype.card_coe,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le hn
  have hT : Fintype.card (Ticket K F) ≤ 2^(K+K/16)*(2^(F.card+a)*2^(F.card+a)) := by
    unfold Ticket
    rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul (probe_count (by omega)) (Nat.mul_le_mul hf hf)
  apply lt_of_lt_of_le _ hc
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ K |>.trans (binary_envelope K))
    (Nat.mul_le_mul (by norm_num : 3 ≤ (2:ℕ)^2) hT))
  simp only [←pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by unfold a; omega)

def lagBin (p : Orbit.probes K) :=
  sample_time (fun _ => Orbit.cutoff K) p - Orbit.cutoff K-half K

theorem bin (hk : 0 < K) {a b : ℝ} (h : |a-b| ≤ half K) :
    ∃ p : Orbit.probes K, |b+lagBin p-a| ≤ 1/(40*(K:ℝ)^2) := by
  let d := fun _ : Fin (Orbit.count K) => Orbit.cutoff K
  let j : Fin (Orbit.count K) := ⟨0,by unfold Orbit.count; positivity⟩
  let z := Orbit.cutoff K+(a-b+half K)
  have hz : z ∈ Set.Icc (max (Orbit.cutoff K) (d j)) (max (Orbit.cutoff K) (d j)+Orbit.width K) := by
    rw [show d j = Orbit.cutoff K from rfl,max_self]
    obtain ⟨hl,hu⟩ := abs_le.mp h
    unfold z half
    unfold half at hl hu
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  obtain ⟨p,_,hp⟩ := near_probe hk d j hz
  refine ⟨p,?_⟩
  rw [show b+lagBin p-a=sample_time d p-z by unfold lagBin z d;ring]
  exact hp

private theorem paired_reads {x : Coeff n} {F : Finset ℂ} (f : Labels n) (hF : hasNet F)
    (hr : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) {T a b : ℝ}
    (hT : late (n+2) ≤ T) (ha : band T a) (hb : band T b)
    {u : Inputs (n+2)} (hu : u ∈ room (n+2))
    (h₁ : Fit (paint x T u) (budget (n+2)) a)
    (h₂ : Fit (paint x T (-u)) (budget (n+2)) b)
    (h : |a-b| ≤ half (n+2)) :
    ∃ p : Ticket (n+2) F, ∀ j d, lineValue x (emit u) (f j) = angle d →
      reads (value x (lagBin p.1) p.2.1 (f j)) (value x 0 p.2.2 (f j)) d := by
  obtain ⟨q,hq⟩ := bin (by omega) h
  obtain ⟨c,hc⟩ := record f hF hr hx hT ha hq hu h₁
  have hz : |b+0-b| ≤ 1/(40*((n+2:ℕ):ℝ)^2) := by rw [add_zero,sub_self,abs_zero]; positivity
  obtain ⟨e,he⟩ := record f hF hr hx hT hb hz (opposite hu) h₂
  refine ⟨(q,c,e),fun j d hj => ⟨turn (energies x (f j)) b,unit_turn ..,
    hc j _ (angle_bound d) hj,he j _ (by rw [abs_neg]; exact angle_bound d) ?_⟩⟩
  rw [←hj,reading,reading]
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem path {x : Coeff n} {F : Finset ℂ} (hF : hasNet F)
    (hk : 4096+128*F.card ≤ n+2)
    (hr : ∀ v : Coeff n, rise variation x v ≤ rate n*mass v^2)
    (hx : mass x ≤ ((n+2:ℕ):ℝ)^2) (hp : Orbit.prepared n x)
    {T : ℝ} (hT : late (n+2) ≤ T) :
    ∃ u : Fin (n+2) → ℝ → Inputs (n+2),
      (∀ i, Continuous (u i)) ∧
      (∀ i a, a ∈ Set.Icc (0:ℝ) 1 → u i a ∈ room (n+2)) ∧
      (∀ i j : Fin (n+2), i.val+1=j.val → u i 1=u j 0) ∧
      u (Fin.last (n+1)) 1= -u 0 0 ∧
      ∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ a b, band T a → band T b →
        Fit (paint x T (u i t)) (budget (n+2)) a →
        Fit (paint x T (-u i t)) (budget (n+2)) b →
        half (n+2) < |a-b| := by
  obtain ⟨f,_,S,hs,hc⟩ := Orbit.select x hp
  obtain ⟨g,hg⟩ := fields hc
  let R (p : Ticket (n+2) F) (j : Kept S) :=
    reads (value x (lagBin p.1) p.2.1 (f j.val)) (value x 0 p.2.2 (f j.val))
  obtain ⟨w,hw⟩ := avoid R (fun _ _ => reads_unique ..) (tickets hk hs)
  let u (i : Fin (n+2)) (t : ℝ) := write g (blend w i t)
  have h (i : Fin (n+2)) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    hg (blend w i a) (blend_bound w i ha)
  refine ⟨u,fun i => (continuous_write g).comp (show Continuous (blend w i) from ?_),
    fun i a ha => (h i a ha).1,?_,?_,?_⟩
  · exact continuous_pi fun _ =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  · intro i j hij
    unfold u
    congr 1
    funext k
    simp [blend,hij]
  · unfold u
    rw [←write_neg]
    congr 1
    funext j
    simp [blend,stage_last,stage_zero,angle_flip]
  intro i t ht a b ha hb h₁ h₂
  by_contra! he
  obtain ⟨p,hp⟩ := paired_reads f hF hr hx hT ha hb (h i t ht).1 h₁ h₂ he
  apply hw i p
  intro j hj
  exact hp _ _ (((h i t ht).2 j).trans (fixed_blend w i t j hj))

#print axioms path

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Antipodes
