import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Nearby
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.SelectedOverlap
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.Orthogonality
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.WindowSignal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Calibration
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Windows

/-! # Two-site probes at arbitrary separation

A flip of the source reverses its input probe. When this flip
cannot reach either monitored output, the circuit test vectors
belong to orthogonal eigenspaces. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals

def spinX (i : Fin (n+2)) := finitePauliMatrix (onsiteWord i 0)
def spinZ (i : Fin (n+2)) := finitePauliMatrix (onsiteWord i 2)
def parity (i j : Fin (n+2)) := spinZ i * spinZ j
def probe (i j : Fin (n+2)) := Complex.I • (parity i j * spinX i)

theorem norm_probe (i j : Fin (n+2)) : ‖probe i j‖ ≤ 1 := by
  rw [probe,norm_smul,Complex.norm_I,one_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [spinX,norm_finitePauliMatrix,mul_one]
  exact (norm_mul_le _ _).trans_eq (by rw [spinZ,spinZ,norm_finitePauliMatrix,
    norm_finitePauliMatrix,one_mul])

theorem spin_supported {S : Finset (Fin (n+2))} {i : Fin (n+2)} (hi : i ∈ S) (a : Fin 3) :
    IsSiteSupported (A:=fun _ : Fin (n+2) => Bool) S (finitePauliMatrix (onsiteWord i a)) := by
  apply finitePauliMatrix_isSiteSupported_of_eq_none
  intro v hv
  exact if_neg (show v ≠ i from fun h => hv (h ▸ hi))

theorem probe_supported {S : Finset (Fin (n+2))} {i j : Fin (n+2)} (hi : i ∈ S) (hj : j ∈ S) :
    IsSiteSupported (A:=fun _ : Fin (n+2) => Bool) S (probe i j) :=
  ((spin_supported hi 2).matrix_mul (spin_supported hj 2) |>.matrix_mul
    (spin_supported hi 0)).complex_smul _

theorem spin_flip (i : Fin (n+2)) : spinX i * spinZ i=-(spinZ i * spinX i) := by
  apply finitePauliMatrix_anticommute_of_not_commute
  intro h
  have hx := ((commute_onsitePauli_iff i i 0 2).mp h).resolve_left (not_not.mpr rfl)
  exact (show (0 : Fin 3) ≠ 2 by intro hh; have := congrArg Fin.val hh; simp at this) hx

theorem spin_comm {i j : Fin (n+2)} (h : i ≠ j) : Commute (spinX i) (spinZ j) :=
  (commute_onsitePauli_iff ..).mpr (Or.inl h)

theorem z_comm (i j : Fin (n+2)) : Commute (spinZ i) (spinZ j) :=
  (commute_onsitePauli_iff ..).mpr (Or.inr rfl)

theorem parity_flip {i j : Fin (n+2)} (h : i ≠ j) :
    parity i j * spinX i=-(spinX i * parity i j) := by
  rw [parity,mul_assoc,←(spin_comm h).eq,←mul_assoc,←mul_assoc,spin_flip,neg_mul,neg_neg]

theorem probe_hermitian {i j : Fin (n+2)} (h : i ≠ j) : (probe i j).IsHermitian := by
  have hx : (spinX i)ᴴ=spinX i := (finitePauliMatrix_isHermitian _).eq
  have hp : (parity i j)ᴴ=parity i j := by
    rw [parity,Matrix.conjTranspose_mul,spinZ,spinZ,(finitePauliMatrix_isHermitian _).eq,
      (finitePauliMatrix_isHermitian _).eq]
    exact (z_comm j i).eq
  have ha : spinX i * parity i j=-(parity i j * spinX i) := by rw [parity_flip h,neg_neg]
  change (Complex.I • (parity i j * spinX i))ᴴ=_
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hx,hp,ha,Complex.star_def,
    Complex.conj_I,neg_smul,smul_neg,neg_neg]
  rfl

theorem source_flip {i j : Fin (n+2)} (h : i ≠ j) :
    spinX j * probe i j=-(probe i j * spinX j) := by
  have hx : Commute (spinX j) (spinX i) := (commute_onsitePauli_iff ..).mpr (Or.inr rfl)
  rw [probe,mul_smul_comm,smul_mul_assoc,parity,←mul_assoc,←mul_assoc,
    (spin_comm h.symm).eq,mul_assoc _ (spinX j) _,spin_flip,mul_neg,neg_mul,
    ←mul_assoc (spinZ i),mul_assoc _ (spinX j),hx.eq]
  simp only [mul_assoc,smul_neg]

theorem other {i j k : Fin (n+2)} (hi : k ≠ i) (hj : k ≠ j) :
    Commute (spinX k) (probe i j) :=
  (((spin_comm hi).mul_right (spin_comm hj)).mul_right
    (show Commute (spinX k) (spinX i) from
      (commute_onsitePauli_iff ..).mpr (Or.inr rfl))).smul_right _

theorem orthogonal (C : TwoQubitCircuit (n+2)) (i j k l : Fin (n+2))
    (hi : i ∉ inputs (circuitWord C) j) (hk : k ∉ inputs (circuitWord C) j)
    (h : i ≠ j) (h₁ : j ≠ k) (h₂ : j ≠ l) :
    inner ℂ (choiVector (spinX i*C.eval.val*probe i j))
      (choiVector (spinX k*C.eval.val*probe k l))=0 := by
  apply orthogonal_of_missing_input C i k j hi hk _ _ _ _ (spinX j)
    (finitePauliMatrix_isHermitian _) (spin_supported (mem_singleton_self _) _)
    (spin_supported (mem_singleton_self _) _) (spin_supported (mem_singleton_self _) _)
    (finitePauliMatrix_mul_self _)
  rw [(probe_hermitian h).eq,←mul_assoc,(other h₁ h₂).eq,mul_assoc,source_flip h,
    mul_neg,mul_assoc]

#print axioms orthogonal

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers

/-! ## Joint tests of transfers in separated intervals

Only the output requires dynamical localization. The input
can lie beyond either weak guard. Include it in the static
support to use the disjoint-packet trace identity. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals
variable {m d R : ℕ} {b : Bool}

def response (d : ℕ) (b : Bool) (u : PathShell n) (e : Fin (n+1)) (t : ℝ) :=
  signal (pathHamiltonian u) (spinX e.castSucc) (probe e.castSucc (source d b e)) t

def zone (e : Fin (n+1)) (R : ℕ) :=
  univ.filter fun i : Fin (n+2) => e.val ≤ i.val+R ∧ i.val ≤ e.val+R

theorem inside (e : Fin (n+1)) (R : ℕ) : e.castSucc ∈ zone e R :=
  mem_filter.mpr ⟨mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem source_inside (e : Fin (n+1)) (hd : d < R) : source d b e ∈ zone e R := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  cases b <;> simp only [source,if_true,Bool.false_eq_true,if_false] <;> omega

theorem different (e : Fin (n+1)) (hd : d < e.val) :
    e.castSucc ≠ source d b e := by
  intro h
  have he := congrArg Fin.val h
  cases b <;> simp only [source,if_true,Bool.false_eq_true,if_false,Fin.val_castSucc] at he <;> omega

private theorem centered {l h e : Fin (n+1)} (hl : l < e) (hh : e < h) :
    e.castSucc ∈ middleBlock l h :=
  mem_Ioc.mpr ⟨hl,hh.le⟩

theorem packet_error (u : PathShell n) {l h e : Fin (n+1)}
    (hl : l < e) (hh : e < h) (j : Fin (n+2)) (t : ℝ) :
    let U := unitaryEvolution (pathHamiltonian u) t
    let W := unitaryEvolution (packet u (middleBlock l h)) t
    let Y := spinX e.castSucc
    let B := probe e.castSucc j
    ‖Uᴴ*Y*U*B-Wᴴ*Y*W*B‖ ≤ 2*|t| *(‖edgePart u l‖+‖edgePart u h‖) := by
  intro U W Y B
  have h' := weak_boundary_reporter u (hl.trans hh) Y (spin_supported (centered hl hh) 0) t
  change ‖Uᴴ*Y*U-Wᴴ*Y*W‖ ≤ _*‖Y‖ at h'
  rw [show ‖Y‖=1 from norm_finitePauliMatrix _,mul_one] at h'
  rw [←sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_probe _ _) (norm_nonneg _)).trans
    ((mul_one _).le.trans h'))

theorem packet_signal (d : ℕ) (b : Bool) (u : PathShell n) {l h e : Fin (n+1)}
    (hl : l < e) (hh : e < h) (t : ℝ) :
    |response d b u e t-signal (packet u (middleBlock l h)) (spinX e.castSucc)
      (probe e.castSucc (source d b e)) t| ≤ 2*|t| *(‖edgePart u l‖+‖edgePart u h‖) := by
  have hu : unitaryEvolution (pathHamiltonian u) (-t)=star (unitaryEvolution (pathHamiltonian u) t) :=
    EigenlineSignals.adjoint_evolution ⟨_,isSelfAdjoint_pathHamiltonian u⟩ t
  let K := packet u (middleBlock l h)
  have hw : unitaryEvolution K (-t)=star (unitaryEvolution K t) :=
    EigenlineSignals.adjoint_evolution ⟨_,packet_selfAdjoint u _⟩ t
  rw [response,signal,signal,hu,hw,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ((_root_.RHTower.norm_normalizedTrace_sub_le_l2OpNorm _ _).trans
    (packet_error u hl hh _ t))

/-- A common signed offset with triangular missing transfers costs
overlap as the inverse square root of the number of separated tests. -/
theorem separated (hm : 0 < m) (u : PathShell n) (t : ℝ)
    (C : TwoQubitCircuit (n+2)) (e l h : Fin m → Fin (n+1)) (hR : d < R)
    (hc : ∀ i, R ≤ (e i).val)
    (he : ∀ i, l i < e i ∧ e i < h i)
    (hp : ∀ i, middleBlock (l i) (h i) ⊆ zone (e i) R)
    (hd : ∀ i j, i ≠ j → Disjoint (zone (e i) R) (zone (e j) R))
    (hi : ∀ i j, (e j).castSucc ∉ inputs (circuitWord C) (source d b (e i)) ∨
      (e i).castSucc ∉ inputs (circuitWord C) (source d b (e j)))
    {c δ : ℝ} (hpos : δ < c) (hsig : ∀ i, c ≤ |response d b u (e i) t|)
    (hweak : ∀ i, 2*|t| *(‖edgePart u (l i)‖+‖edgePart u (h i)‖) ≤ δ) :
    (m:ℝ)*(c-δ)*‖inner ℂ (choiVector (unitaryEvolution (pathHamiltonian u) t))
      (choiVector C.eval.val)‖ ≤ 2*Real.sqrt m+m*δ := by
  let U := unitaryEvolution (pathHamiltonian u) t
  let M i := middleBlock (l i) (h i)
  let W i := unitaryEvolution (packet u (M i)) t
  let Y i := spinX (e i).castSucc
  let f i := source d b (e i)
  let B i := probe (e i).castSucc (f i)
  let F i := Uᴴ*Y i*U*B i
  let K i := (W i)ᴴ*Y i*W i*B i
  let D : ℂ := Fintype.card (Fin (n+2) → Bool)
  have hW (i) := unitaryEvolution_mem_unitary (packet_selfAdjoint u (M i)) t
  have hneq (i) : (e i).castSucc ≠ f i := different _ (hR.trans_le (hc i))
  have hf (i) : f i ∈ zone (e i) R := source_inside _ hR
  have hn (i) : ‖Y i‖=1 := norm_finitePauliMatrix _
  have hbn (i) : ‖B i‖ ≤ 1 := norm_probe _ _
  have hK (i) : IsSiteSupported (A:=fun _ : Fin (n+2) => Bool) (zone (e i) R) (K i) := by
    have hw := IsSiteSupported.mono (hp i) (isSiteSupported_unitaryEvolution (packet_supported u (M i)) t)
    exact ((hw.conjTranspose.matrix_mul (spin_supported (inside _ _) 0)).matrix_mul hw).matrix_mul
      (probe_supported (inside _ _) (hf i))
  have hk (i) : ‖K i‖ ≤ 1 := by
    have h' : ‖star (W i)*Y i*W i‖=1 := by
      rw [CStarRing.norm_mul_mem_unitary _ (hW i),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hW i)),hn]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hbn i) (norm_nonneg _)).trans
      ((mul_one _).le.trans h'.le))
  have herr (i) : ‖F i-K i‖ ≤ δ := (packet_error u (he i).1 (he i).2 _ t).trans (hweak i)
  have hmean (i) : c-δ ≤ ‖(K i).trace/D‖ := by
    have hevol : unitaryEvolution (pathHamiltonian u) (-t)=star U :=
      EigenlineSignals.adjoint_evolution ⟨_,isSelfAdjoint_pathHamiltonian u⟩ t
    have hh := hsig i
    change c ≤ |(D⁻¹*(unitaryEvolution (pathHamiltonian u) (-t)*Y i*U*B i).trace).re| at hh
    rw [hevol] at hh
    have h₁ : c ≤ ‖D⁻¹*(F i).trace‖ := hh.trans (Complex.abs_re_le_norm _)
    have h₂ := (_root_.RHTower.norm_normalizedTrace_sub_le_l2OpNorm (F i) (K i)).trans (herr i)
    have h₃ := norm_sub_norm_le (D⁻¹*(F i).trace) (D⁻¹*(K i).trace)
    change ‖D⁻¹*(F i).trace-D⁻¹*(K i).trace‖ ≤ δ at h₂
    rw [div_eq_mul_inv,mul_comm (K i).trace]
    exact sub_le_iff_le_add.mpr (by linarith only [h₁,h₂,h₃])
  have ho (i j) (hij : i ≠ j)
      (hm' : (e j).castSucc ∉ inputs (circuitWord C) (f i)) :
      inner ℂ (choiVector (Y i*C.eval.val*B i)) (choiVector (Y j*C.eval.val*B j))=0 := by
    have hdis := disjoint_left.mp (hd i j hij) (hf i)
    exact orthogonal C _ _ _ _ (or_self_iff.mp (hi i i)) hm' (hneq i)
      (fun h' => hdis (h'.symm ▸ inside (e j) R)) (fun h' => hdis (h'.symm ▸ hf j))
  apply packet_overlap hm U C.eval.val (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t)
    C.eval.property Y B K (fun i => zone (e i) R) (fun i => finitePauliMatrix_isHermitian _)
    (fun i => probe_hermitian (hneq i)) (fun i => (hn i).le) hbn hk hK hd
    (sub_pos.mpr hpos) hmean herr
  intro i j hij
  rcases hi i j with hh|hh
  · exact ho i j hij hh
  rw [←inner_conj_symm,ho j i hij.symm hh,map_zero]

#print axioms separated

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers

/-! ## A nonzero signal at every finite separation

Squaring the sum of two onsite fields produces an interaction
between their sites. A quarter turn gives signal one. Spectral
interpolation recovers a nonzero ordinary path response. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals
open PhysicalLength (Bits Reg)
open Subregister
variable {k : ℕ}

private def test (i j : Fin (n+2)) (U : Reg (n+2)) :=
  ((Fintype.card (Bits (n+2)):ℂ)⁻¹ * (star U*spinX i*U*probe i j).trace).re

private theorem test_evolution (i j : Fin (n+2)) {H : Reg (n+2)}
    (hh : IsSelfAdjoint H) (t : ℝ) :
    test i j (unitaryEvolution H t) = signal H (spinX i) (probe i j) t := by
  have h : unitaryEvolution H (-t)=star (unitaryEvolution H t) :=
    EigenlineSignals.adjoint_evolution ⟨_,hh⟩ t
  rw [test,signal,h]

private theorem continuous_test (i j : Fin (n+2)) : Continuous (test i j) := by
  let L := (Matrix.traceLinearMap (Bits (n+2)) ℂ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.comp (continuous_const.mul (L.continuous.comp
    ((((continuous_id.star).mul continuous_const).mul continuous_id).mul continuous_const)))

private theorem test_phase (i j : Fin (n+2)) (U : Reg (n+2)) (z : ℂ) (hz : ‖z‖=1) :
    test i j (z • U)=test i j U := by
  have he : star z*z=1 := by
    rw [Complex.star_def,Complex.conj_mul',hz,Complex.ofReal_one,one_pow]
  rw [test,test,star_smul,smul_mul_assoc,smul_mul_smul_comm,he,one_smul]

private def axis (i : Fin (n+2)) : PathShell n :=
  WithLp.toLp 2 fun l => if l=Sum.inl (i,2) then 1 else 0

private theorem at_axis (i : Fin (n+2)) : pathHamiltonian (axis i)=spinZ i := by
  rw [pathHamiltonian_eq_sum]
  simp only [axis,WithLp.ofLp_toLp,apply_ite Complex.ofReal,Complex.ofReal_one,
    Complex.ofReal_zero,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq']
  rfl

private theorem parity_sq (i j : Fin (n+2)) : parity i j * parity i j=1 := by
  have hs (k : Fin (n+2)) : spinZ k*spinZ k=1 := finitePauliMatrix_mul_self _
  rw [parity,←mul_assoc,mul_assoc (spinZ i), (z_comm j i).eq,←mul_assoc,hs,
    one_mul,hs]

private theorem square (i j : Fin (n+2)) :
    pathHamiltonian (axis i+axis j)*pathHamiltonian (axis i+axis j) =
      (1+1)+(2:ℂ) • parity i j := by
  have hs (k : Fin (n+2)) : spinZ k*spinZ k=1 := finitePauliMatrix_mul_self _
  have h : pathHamiltonian (axis i+axis j)=spinZ i+spinZ j := by
    change pathHamiltonianLM n (axis i+axis j)=_
    rw [map_add];exact congrArg₂ (·+·) (at_axis i) (at_axis j)
  rw [h,mul_add,add_mul,add_mul,hs,hs,(z_comm j i).eq,parity,two_smul]
  abel

theorem witness (hn : 0 < n) {i j : Fin (n+2)} (h : i ≠ j) :
    ∃ v : PathShell n, ∃ s : ℝ, 0 < |signal (pathHamiltonian v) (spinX i) (probe i j) s| := by
  let u := axis i+axis j
  let H := pathHamiltonian u
  let t := Real.pi/8
  let E : selfAdjoint (Reg (n+2)) := ⟨1+1,by change star _=_;rw [star_add,star_one]⟩
  have hp : Commute E.val (parity i j) := (Commute.one_left _).add_left (Commute.one_left _)
  have hy : Commute E.val (spinX i) := (Commute.one_left _).add_left (Commute.one_left _)
  have ht : t ≠ 0 := (show 0 < t by unfold t; positivity).ne'
  have hcal := calibrated_fieldTrace E _ _ hp hy (parity_sq _ _) (finitePauliMatrix_mul_self _)
    (parity_flip h) t ht
  have hf : Real.pi/(4*t)=2 := by
    unfold t
    field_simp [Real.pi_ne_zero]
    ring
  rw [hf,Complex.ofReal_ofNat] at hcal
  have hh : IsSelfAdjoint (H*H) := by
    change star (H*H)=_
    rw [star_mul,(show star H=H from (isSelfAdjoint_pathHamiltonian u).star_eq)]
  have hit : test i j (unitaryEvolution (H*H) t)=1 := by
    rw [test_evolution _ _ hh,show H*H=_ from square i j]
    exact congrArg Complex.re hcal
  obtain ⟨v,s,hv⟩ := PhysicalLength.detected_of_square hn (test i j) (continuous_test i j)
    (test_phase i j) u t (show 0 ≠ test i j (unitaryEvolution (H*H) t) by rw [hit]; exact zero_ne_one)
  rw [test_evolution _ _ (isSelfAdjoint_pathHamiltonian _)] at hv
  exact ⟨v,s,abs_pos.mpr hv.symm⟩

#print axioms witness

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers

/-! ## Inserting a measured block into a longer chain

The normalized trace cancels all idle wires and the exterior
evolution cancels from the transported observable. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals
open PhysicalLength (Bits Reg)
open Subregister
variable {k : ℕ}
open PhysicalLength (sites)
open private place_letters from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Positions

private theorem placed_trace {S : Finset (Fin n)} (e : Fin k ≃ S) (A : Reg k) :
    (Fintype.card (Bits n):ℂ)⁻¹ * (place e A).trace =
      (Fintype.card (Bits k):ℂ)⁻¹ * A.trace := by
  let O := OutsideConfiguration (fun _ : Fin n => Bool) S
  let g := Equiv.arrowCongr e (Equiv.refl Bool)
  let f : Bits n ≃ Bits k × O := (configurationSplitEquiv (fun _ : Fin n => Bool) S).trans
    (Equiv.prodCongr g.symm (Equiv.refl _))
  have hd (x : Bits n) : place e A x x=A (f x).1 (f x).1 := by
    rw [place,liftLocalMatrix,if_pos rfl]
    rfl
  have he : (place e A).trace=(Fintype.card O:ℂ)*A.trace := by
    change (∑ x : Bits n, place e A x x)=_*(∑ i : Bits k, A i i)
    simp only [hd]
    rw [f.sum_comp (fun p => A p.1 p.1),Fintype.sum_prod_type,Finset.mul_sum]
    simp only [sum_const,card_univ,nsmul_eq_mul]
  have hn : (Fintype.card O:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [he,Fintype.card_congr f,Fintype.card_prod,Nat.cast_mul,_root_.mul_inv_rev,←mul_assoc]
  field_simp

private theorem placed_signal {S : Finset (Fin n)} (e : Fin k ≃ S)
    (A Y B : Reg k) (t : ℝ) :
    signal (place e A) (place e Y) (place e B) t=signal A Y B t := by
  have h (X Z : Reg k) : place e (X*Z) = place e X*place e Z := map_mul (placeHom e) _ _
  rw [signal,signal,PhysicalLength.place_evolution,PhysicalLength.place_evolution,
    ←h,←h,←h,placed_trace]

private theorem cancel (a b : Fin (n+1)) (v : PathShell n) (e : Fin k ≃ ↥(middleBlock a b))
    (A Y B : Reg k) (t : ℝ) :
    signal (place e A+(packet v (leftBlock a)+packet v (rightBlock b)))
      (place e Y) (place e B) t = signal A Y B t := by
  let M := middleBlock a b
  let O := packet v (leftBlock a)+packet v (rightBlock b)
  have hM : IsSiteSupported M (place e A) := isSiteSupported_liftLocalMatrix M _
  have hY : IsSiteSupported M (place e Y) := isSiteSupported_liftLocalMatrix M _
  have hl : leftBlock a ⊆ Mᶜ := fun _ h =>
    mem_compl.mpr fun h' => (mem_Ioc.mp h').1.not_ge (mem_Iic.mp h)
  have hr : rightBlock b ⊆ Mᶜ := fun _ h =>
    mem_compl.mpr fun h' => (mem_Ioi.mp h).not_ge (mem_Ioc.mp h').2
  have ho : IsSiteSupported Mᶜ O :=
    (IsSiteSupported.mono hl (packet_supported ..)).add (IsSiteSupported.mono hr (packet_supported ..))
  have hd : Disjoint M Mᶜ := Finset.subset_compl_iff_disjoint_left.mp le_rfl
  have hc := commute_of_isSiteSupported_disjoint hd hY (isSiteSupported_unitaryEvolution ho t)
  have hs : IsSelfAdjoint O := (packet_selfAdjoint ..).add (packet_selfAdjoint ..)
  have he : unitaryEvolution O (-t)*unitaryEvolution O t=1 := by
    rw [show unitaryEvolution O (-t)=star (unitaryEvolution O t) from
      EigenlineSignals.adjoint_evolution ⟨_,hs⟩ t]
    exact (Unitary.mem_iff.mp (unitaryEvolution_mem_unitary hs t)).1
  have hleft : unitaryEvolution (place e A+O) (-t) =
      unitaryEvolution (place e A) (-t)*unitaryEvolution O (-t) :=
    unitaryEvolution_add_of_isSiteSupported_disjoint hd hM ho _
  have hright : unitaryEvolution (place e A+O) t=unitaryEvolution O t*unitaryEvolution (place e A) t := by
    rw [add_comm (place e A),unitaryEvolution_add_of_isSiteSupported_disjoint hd.symm ho hM]
  rw [←placed_signal e,signal,signal,hleft,hright]
  have hc' : unitaryEvolution O (-t)*place e Y*unitaryEvolution O t=place e Y := by
    rw [mul_assoc,hc.eq,←mul_assoc,he,one_mul]
  have chain (L R : Reg (n+2)) :
      L*unitaryEvolution O (-t)*place e Y*(unitaryEvolution O t*R)=L*place e Y*R := by
    calc
      _ = L*(unitaryEvolution O (-t)*place e Y*unitaryEvolution O t)*R := by simp only [mul_assoc]
      _ = _ := by rw [hc']
  rw [chain]

/-- Signal of a block between two zero edges in any surrounding field. -/
theorem inserted {a b : Fin (n+1)} (h : a.val+(k+2)=b.val) (v : PathShell n)
    (A : Reg (k+2)) (i j : Fin (k+2)) (t : ℝ) :
    signal (place (sites h) A+(packet v (leftBlock a)+packet v (rightBlock b)))
      (spinX (sites h i).val) (probe (sites h i).val (sites h j).val) t =
      signal A (spinX i) (probe i j) t := by
  have hx : place (sites h) (spinX i)=spinX (sites h i).val := place_letters h (.inl (i,0))
  have hz (l) : place (sites h) (spinZ l)=spinZ (sites h l).val := place_letters h (.inl (l,2))
  have hm (X Z : Reg (k+2)) :
      place (sites h) (X*Z)=place (sites h) X * place (sites h) Z :=
    map_mul (placeHom (sites h)) _ _
  have hp : place (sites h) (probe i j)=probe (sites h i).val (sites h j).val := by
    rw [probe,place_smul,hm,parity,hm,hx,hz,hz]; rfl
  rw [←hx,←hp,cancel]

#print axioms inserted

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers

/-! ## Typical local transfers through a fixed interval of the chain

The calibrated block uses d+1 sites on both sides of its center.
Rescaling all its couplings gives a uniform small-ball estimate for
every date in a compact positive interval. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers
noncomputable section

variable {n r : ℕ}
open WeakBonds RepeatedGates RepeatedGates.Temporal
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon RepeatedGates.PhysicalBlocks.CollectiveSignals
open PhysicalLength (Bits Reg)
open Subregister
variable {k : ℕ}
open PhysicalLength (slots Fields assignment labelMap amplitude insert_block outside_zero sites)
open PhysicalLength.LocalWindow MeasureTheory Filter
open scoped Classical Topology

open private prefix_measure from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.BondProbability
open private retime affordable from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Gaussian
open private edge_congr packet_congr from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.WindowSignal

def center (r : ℕ) : Fin (2*r+2) := ⟨r,by omega⟩
def endpoint (r : ℕ) (b : Bool) : Fin (2*r+2) := if b then ⟨2*r,by omega⟩ else 0

def readout (d : ℕ) (b : Bool) : Readout := fun {_} u e t => |response d b u e t|

private theorem cont (d : ℕ) (b : Bool) (e : Fin (n+1)) (t : ℝ) :
    Continuous fun x : PathLabel n → ℝ => response d b (WithLp.toLp 2 x) e t :=
  (continuous_signal _ _ _).comp
    ((pathHamiltonianLM n).continuous_of_finiteDimensional.comp (PiLp.continuous_toLp 2 _))

theorem measurable_readout (d : ℕ) (b : Bool) (e : Fin (n+1)) (t : ℝ) :
    Measurable fun ω => readout d b (pathPauliDisorderShell ω n) e t :=
  (cont d b e t).measurable.abs.comp (prefix_measure n).measurable

theorem gaussian_signal (d : ℕ) (b : Bool) {A T η : ℝ} (ha : 0 < A) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (e : Fin (n+1)) (t : ℝ), t ∈ Set.Icc A T →
      d+1+1 ≤ e.val → e.val+(d+1+1) ≤ n →
      pathPauliDisorderLaw {ω | |readout d b (pathPauliDisorderShell ω n) e t| ≤ c} ≤ ENNReal.ofReal η := by
  let r := d+1
  let i := center r
  let j := endpoint r b
  have hi : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    cases b <;> simp only [i,j,center,endpoint,r,Bool.false_eq_true,if_true,if_false,
      Fin.val_zero] at this <;> omega
  obtain ⟨u,s,hs⟩ := witness (by unfold r; omega : 0 < 2*r) hi
  obtain ⟨c,hc,hg⟩ := affine_gaussian_signal (a:=amplitude u s A) (T:=T)
    (Fintype.card (Fields (2*r))) hs hη
  refine ⟨c,hc,?_⟩
  intro n e t ht hl hu
  have ht' := ha.trans_le ht.1
  let a : Fin (n+1) := ⟨e.val-(r+1),by omega⟩
  let z : Fin (n+1) := ⟨e.val+(r+1),by omega⟩
  have he : a.val+(2*r+2)=z.val := by dsimp only [a,z];omega
  have hx : (sites he i).val=e.castSucc := Fin.ext (by
    change e.val-(d+1+1)+1+(d+1)=e.val;omega)
  have hy : (sites he j).val=source d b e := by
    apply Fin.ext
    cases b
    · change e.val-(d+1+1)+1+0=e.val-(d+1)
      omega
    change e.val-(d+1+1)+1+2*(d+1)=min (e.val+(d+1)) (n+1)
    omega
  have hne : e.castSucc ≠ source d b e := different _ (by omega)
  simp only [readout,abs_abs]
  apply PhysicalLength.sections (slots he)
    (fun H => signal H (spinX e.castSucc) (probe e.castSucc (source d b e)) t) (cont d b e t)
  intro v hv
  apply hg _ _ _ _ _ (isSelfAdjoint_pathHamiltonian v)
    (finitePauliMatrix_isHermitian _) (probe_hermitian hne)
    (norm_finitePauliMatrix _).le (norm_probe ..)
    (fun _ => (finitePauliMatrix_isHermitian _).isSelfAdjoint) (fun _ => (norm_finitePauliMatrix _).le)
    t (by rw [abs_of_pos ht']; exact ht.2) (fun l => assignment ((s/t) • u) (labelMap _ l))
    (fun _ => affordable u s ha (by rw [abs_of_pos ht']; exact ht.1) _)
  have ha' : unitaryEvolution (pathHamiltonian ((s/t) • u)) (-t)=
      unitaryEvolution (pathHamiltonian u) (-s) := by
    rw [show unitaryEvolution (pathHamiltonian ((s/t) • u)) (-t)=
      star (unitaryEvolution (pathHamiltonian ((s/t) • u)) t) from
        EigenlineSignals.adjoint_evolution ⟨_,isSelfAdjoint_pathHamiltonian _⟩ t,
      retime _ _ ht']
    exact (EigenlineSignals.adjoint_evolution ⟨_,isSelfAdjoint_pathHamiltonian _⟩ s).symm
  unfold affineHamiltonian
  rw [insert_block he,outside_zero he v hv,add_comm (packet v (leftBlock a)+packet v (rightBlock z)),←hx,←hy]
  change _ ≤ |signal _ (spinX (sites he i).val) _ t|
  rw [inserted he,signal,signal,
    ha',retime _ _ ht']

/-- Changing fields beyond the guards only affects this measurement
through the propagated single-site reporter. -/
theorem localized (d : ℕ) (b : Bool) : Localized (readout d b) 72 := by
  intro n R ω e t γ hl hr hs j L ω'
  have hmiss : e ∉ missedBonds n R γ ω := fun h => hs (mem_filter.mp h).2
  obtain ⟨a,z,ha,hz,hleft,hright,hna,hnz⟩ := brackets_of_not_missed ω hl hr hmiss
  have hrows (i : ℕ) (hi : a.val ≤ i) (hi' : i ≤ z.val) (q : PathPauliDirections) :
      ω (i,q)=ω' (i,q) := (recover_window ω (by dsimp only [j];omega)
        (by dsimp only [j,L];omega) q).symm
  let u := pathPauliDisorderShell ω n
  let v := pathPauliDisorderShell ω' n
  have haz : a.val ≤ z.val := (ha.trans hz).le
  have hu := packet_signal d b u ha hz t
  have hv := packet_signal d b (pathPauliDisorderShell ω' n) ha hz t
  rw [←packet_congr ω ω' a z hrows,←edge_congr ω ω' a (hrows _ le_rfl haz),
    ←edge_congr ω ω' z (hrows _ haz le_rfl)] at hv
  rw [abs_sub_comm]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have hd := abs_sub_le (response d b u e t)
    (signal (packet u (middleBlock a z)) (spinX e.castSucc) (probe e.castSucc (source d b e)) t)
    (response d b v e t)
  rw [abs_sub_comm] at hv
  have hh := mul_le_mul_of_nonneg_left (add_le_add hna hnz) (show 0 ≤ 2*|t| by positivity)
  exact hd.trans ((add_le_add (hu.trans hh) (hv.trans hh)).trans_eq (by ring))

#print axioms gaussian_signal
#print axioms localized

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers
