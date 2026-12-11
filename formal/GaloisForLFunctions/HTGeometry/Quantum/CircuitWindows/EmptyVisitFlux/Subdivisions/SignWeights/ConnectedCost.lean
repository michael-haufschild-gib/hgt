import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.SignWeights.Observable
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.OddBranch

/-! # A basis-independent connected-circuit floor on half the scalar-entry current -/
open Matrix Finset Filter MeasureTheory Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation ReturnExcursions.OriginalWait
noncomputable section

/-- Complementing every free sign interchanges the two parity classes
when the anchor leaves an odd number of free signs. -/
theorem odd_sign_card {d : ℕ} (hd : Odd d) :
    2*(univ.filter (fun x : Fin d → Bool => Odd (negativeSignCount x))).card=2^d := by
  classical
  let O := univ.filter (fun x : Fin d → Bool => Odd (negativeSignCount x))
  let f (x : Fin d → Bool) := fun i => !(x i)
  have hf (x : Fin d → Bool) : f (f x)=x := by funext i; simp [f]
  have hinj : Function.Injective f := fun x y he => (hf x).symm.trans ((congrArg f he).trans (hf y))
  have hw (x) : negativeSignCount x+negativeSignCount (f x)=d := by
    have he : (univ.filter fun i => f x i=true)=(univ.filter fun i => ¬x i=true) := by
      ext i
      cases h : x i <;> simp [f,h]
    simpa only [negativeSignCount,he,card_univ,Fintype.card_fin] using
      (card_filter_add_card_filter_not (s:=(univ : Finset (Fin d))) (fun i => x i=true))
  have hop (x) : Odd (negativeSignCount (f x)) ↔ ¬ Odd (negativeSignCount x) := by
    have he := hw x
    have he' := Nat.odd_iff.mp hd
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  have hm (x) : x∈O ↔ Odd (negativeSignCount x) := by simp [O]
  have him : O.image f=Oᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_compl.mpr fun h => ((hop y).mp ((hm _).mp h)) ((hm _).mp hy)
    · intro hx
      exact mem_image.mpr ⟨f x,(hm _).mpr ((hop x).mpr fun h => (mem_compl.mp hx) ((hm _).mpr h)),hf x⟩
  have hc := congrArg Finset.card him
  rw [card_image_of_injective _ hinj,card_compl] at hc
  have htotal : Fintype.card (Fin d → Bool)=2^d := by simp
  have hle := card_le_univ O
  change 2*O.card=2^d
  omega

/-- Fraction of scalar-entry half-dates at which every fitting circuit
crosses each nontrivial cut and uses at least K−1 gates in every basis. -/
def connectedMidpointShare {K : ℕ} (H : selfAdjoint (Register K)) (F : Finset ℝ) : ℝ :=
  ((F.filter fun t => ∀ (W : unitaryGroup (Fin K → Bool) ℂ) (C : TwoQubitCircuit K) (c : ℂ),
    ‖c‖=1 → ‖W.val*unitaryEvolution H.val (t/2)*star W.val-c • C.eval.val‖ ≤ 1/10 →
    K ≤ C.gateCount+1 ∧ ∀ S : Finset (Fin K), S.Nonempty → Sᶜ.Nonempty →
      ¬(∀ i, (C.architecture.sites i).1∈S ↔ (C.architecture.sites i).2∈S)).card:ℝ)/F.card

/-- On every Gaussian prefix of at least three qubits, exactly half of
all true scalar entries have odd midpoint branch weight. At least half
in lower limiting share require a connected-size circuit in every basis. -/
theorem gaussian_scalar_entry_connected_current :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let d := 2^K-1
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      let F := entryDates E (physicalArc (1/10))
      ∀ e : (Fin K → Bool) ≃ Fin (d+1),
        Tendsto (fun T => midpointSignShare H e (univ.filter fun x => Odd (negativeSignCount x)) (F T))
          atTop (𝓝 (1/2:ℝ)) ∧ 1/2 ≤ liminf (fun T => connectedMidpointShare H (F T)) atTop := by
  classical
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hspec k
  intro K d H E F e
  let O := univ.filter (fun x : Fin d → Bool => Odd (negativeSignCount x))
  have hD : 2 ∣ 2^K := dvd_pow_self 2 (by dsimp only [K]; omega)
  have hd : Odd d := by
    obtain ⟨l,hl⟩ := hD
    have hpos : 0<2^K := pow_pos (by decide) _
    rw [Nat.odd_iff]
    dsimp only [d]
    omega
  have hmass : (O.card:ℝ)/(2:ℝ)^d=1/2 := by
    have hcard : (2:ℝ)*(O.card:ℝ)=(2:ℝ)^d := by exact_mod_cast odd_sign_card hd
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith only [hcard]
  have hlim := midpoint_sign_share H (hspec k) e O
  rw [hmass] at hlim
  refine ⟨hlim,hlim.liminf_eq.symm.le.trans ?_⟩
  have hsub (T : ℝ) : midpointSignShare H e O (F T) ≤ connectedMidpointShare H (F T) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr (card_le_card _)
    intro t ht
    obtain ⟨ht,x,hx,hshadow⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht,fun W C c hc hf => ?_⟩
    have ho := (mem_filter.mp hx).2
    have hconn (S : Finset (Fin K)) (hS : S.Nonempty) (hB : Sᶜ.Nonempty)
        (hcut : ∀ i, (C.architecture.sites i).1∈S ↔ (C.architecture.sites i).2∈S) : False :=
      (Nat.not_even_iff_odd.mpr ho) (midpoint_even_of_unbridged_cut e _ W x _ C S hS hB hcut hshadow c hc hf)
    refine ⟨?_,hconn⟩
    by_contra! hsmall
    obtain ⟨S,hS,hB,hcut⟩ := DisconnectedSpectra.circuit_cut C hsmall
    exact hconn S hS hB hcut
  refine liminf_le_liminf (Eventually.of_forall hsub) ?_ ?_
  · apply isBoundedUnder_of_eventually_ge (a:=(0:ℝ))
    apply Eventually.of_forall
    intro T
    change 0 ≤ midpointSignShare H e O (F T)
    unfold midpointSignShare
    positivity
  · apply isCoboundedUnder_ge_of_le atTop (x:=(1:ℝ))
    intro T
    unfold connectedMidpointShare
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (Nat.cast_nonneg _)).trans (div_self_le_one _)

#print axioms gaussian_scalar_entry_connected_current
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
