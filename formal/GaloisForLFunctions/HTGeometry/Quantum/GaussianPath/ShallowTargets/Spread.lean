import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SparseWords.SqrtTwoRotation
import GaloisForLFunctions.HTGeometry.Quantum.LocalPacketComparison
import GaloisForLFunctions.HTGeometry.NearestNeighborPathSpectrumRealRelationEscape

/-!
# Shallow circuits near the orbit almost conserve the energy

A unitary V on the chain has spread R when conjugation by V enlarges the set
of sites on which an operator acts by at most R on either side. One layer of
gates on pairwise disjoint blocks of diameter r has spread r, and spreads
add under products, so a circuit of d such layers has spread d r.

For such V the conjugated chain V H V* is a sum of terms each commuting with
all but 42(2R+1) terms of H. Hence ‖[H, V H V*]‖ ≤ 1008 β (2R+1) K, with β
the largest squared coupling and K the number of sites, and the energy
rotation law gives, at every date at which the evolution is at squared
distance 2(1-δ) from V up to a phase,

  δ ‖H V - V H‖² ≤ 252 π² β (2R+1) K.

On Gaussian disorder the energy change of a shallow circuit met by the orbit
is therefore of order (K log K)^(1/2), against K for a typical circuit of
the same depth.
-/

open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open SparseWords
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

section Spread
variable {K : ℕ}

/-- Sites within distance R of the site s. -/
def ball (R : ℕ) (s : Fin K) : Finset (Fin K) :=
  univ.filter fun v => (v:ℕ) ≤ s+R ∧ (s:ℕ) ≤ v+R

/-- Sites within distance R of the set S. -/
def thicken (R : ℕ) (S : Finset (Fin K)) : Finset (Fin K) := S.biUnion (ball R)

theorem mem_thicken {R : ℕ} {S : Finset (Fin K)} {v : Fin K} :
    v ∈ thicken R S ↔ ∃ s ∈ S, (v:ℕ) ≤ s+R ∧ (s:ℕ) ≤ v+R := by
  simp only [thicken,ball,mem_biUnion,mem_filter,mem_univ,true_and]

theorem subset_thicken (R : ℕ) (S : Finset (Fin K)) : S ⊆ thicken R S :=
  fun s hs => mem_thicken.mpr ⟨s,hs,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem thicken_thicken (R₁ R₂ : ℕ) (S : Finset (Fin K)) :
    thicken R₁ (thicken R₂ S) ⊆ thicken (R₁+R₂) S := by
  intro v hv
  obtain ⟨w,hw,h1,h2⟩ := mem_thicken.mp hv
  obtain ⟨s,hs,h3,h4⟩ := mem_thicken.mp hw
  exact mem_thicken.mpr ⟨s,hs,by omega,by omega⟩

theorem card_ball_le (R : ℕ) (s : Fin K) : (ball R s).card ≤ 2*R+1 := by
  have h : (ball R s).card ≤ (Finset.Icc ((s:ℕ)-R) ((s:ℕ)+R)).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin K => (v:ℕ))
    · intro v hv
      have hv' := (mem_filter.mp hv).2
      have h1 : (s:ℕ)-R ≤ (v:ℕ) := by omega
      exact Finset.mem_Icc.mpr ⟨h1,hv'.1⟩
    · intro v _ w _ hvw
      exact Fin.ext hvw
  apply h.trans
  rw [Nat.card_Icc]
  omega

theorem card_thicken_le (R : ℕ) (S : Finset (Fin K)) :
    (thicken R S).card ≤ (2*R+1)*S.card := calc
  _ ≤ ∑ s ∈ S, (ball R s).card := card_biUnion_le
  _ ≤ ∑ _s ∈ S, (2*R+1) := sum_le_sum fun s _ => card_ball_le R s
  _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

/-- Conjugation by V enlarges site supports by at most R. -/
def HasSpread (R : ℕ) (V : Reg K) : Prop :=
  ∀ (S : Finset (Fin K)) (Y : Reg K), IsSiteSupported S Y →
    IsSiteSupported (thicken R S) (V*Y*star V)

/-- Spreads add under products. -/
theorem HasSpread.mul {R₁ R₂ : ℕ} {V₁ V₂ : Reg K} (h₁ : HasSpread R₁ V₁)
    (h₂ : HasSpread R₂ V₂) : HasSpread (R₁+R₂) (V₁*V₂) := by
  intro S Y hY
  have e : V₁*V₂*Y*star (V₁*V₂)=V₁*(V₂*Y*star V₂)*star V₁ := by
    rw [star_mul]
    noncomm_ring
  rw [e]
  exact (h₁ _ _ (h₂ S Y hY)).mono (thicken_thicken R₁ R₂ S)

/-- A layer of gates: a product of unitaries supported on pairwise disjoint
blocks of diameter at most r. The set records the union of the blocks. -/
inductive IsLayer (r : ℕ) : Finset (Fin K) → Reg K → Prop
  | one : IsLayer r ∅ 1
  | cons {T b : Finset (Fin K)} {V g : Reg K} (hV : IsLayer r T V) (hg : IsSiteSupported b g)
      (hu : g ∈ unitary (Reg K)) (hb : ∀ v ∈ b, ∀ w ∈ b, (v:ℕ) ≤ w+r) (hd : Disjoint b T) :
      IsLayer r (T ∪ b) (g*V)

theorem IsLayer.unitary {r : ℕ} {T : Finset (Fin K)} {V : Reg K} (h : IsLayer r T V) :
    V ∈ unitary (Reg K) := by
  induction h with
  | one => exact one_mem _
  | cons _ _ hu _ _ ih => exact mul_mem hu ih

/-- Conjugating by a layer adds to a support S only the blocks that meet S. -/
private theorem layer_support {r : ℕ} {T : Finset (Fin K)} {V : Reg K} (h : IsLayer r T V)
    (S : Finset (Fin K)) (Y : Reg K) (hY : IsSiteSupported S Y) :
    ∃ S' : Finset (Fin K), S ⊆ S' ∧ S' ⊆ thicken r S ∧ S' ⊆ S ∪ T ∧
      IsSiteSupported S' (V*Y*star V) := by
  induction h with
  | one =>
    refine ⟨S,Subset.rfl,subset_thicken r S,subset_union_left,?_⟩
    rwa [one_mul,star_one,mul_one]
  | @cons T b V g hV hg hu hb hd ih =>
    obtain ⟨S',h1,h2,h3,h4⟩ := ih
    have e : g*V*Y*star (g*V)=g*(V*Y*star V)*star g := by
      rw [star_mul]
      noncomm_ring
    rw [e]
    by_cases hdis : Disjoint b S'
    · have hc := commute_of_isSiteSupported_disjoint hdis hg h4
      refine ⟨S',h1,h2,h3.trans (union_subset_union_right subset_union_left),?_⟩
      rw [hc.eq,mul_assoc (V*Y*star V) g (star g),Unitary.mul_star_self_of_mem hu,mul_one]
      exact h4
    · obtain ⟨v,hvb,hvS'⟩ := not_disjoint_iff.mp hdis
      have hvS : v ∈ S := by
        rcases mem_union.mp (h3 hvS') with h|h
        · exact h
        · exact absurd h (disjoint_left.mp hd hvb)
      have hbt : b ⊆ thicken r S := fun w hw =>
        mem_thicken.mpr ⟨v,hvS,hb w hw v hvb,hb v hvb w hw⟩
      refine ⟨S' ∪ b,h1.trans subset_union_left,union_subset h2 hbt,?_,?_⟩
      · intro w hw
        rcases mem_union.mp hw with h|h
        · rcases mem_union.mp (h3 h) with h'|h'
          · exact mem_union_left _ h'
          · exact mem_union_right _ (mem_union_left _ h')
        · exact mem_union_right _ (mem_union_right _ h)
      · have hg' : IsSiteSupported (S' ∪ b) g := hg.mono subset_union_right
        have hs' : IsSiteSupported (S' ∪ b) (star g) := by
          rw [Matrix.star_eq_conjTranspose]
          exact hg'.conjTranspose
        exact (hg'.matrix_mul (h4.mono subset_union_left)).matrix_mul hs'

/-- A layer of gates on blocks of diameter r has spread r. -/
theorem IsLayer.hasSpread {r : ℕ} {T : Finset (Fin K)} {V : Reg K} (h : IsLayer r T V) :
    HasSpread r V := by
  intro S Y hY
  obtain ⟨S',_,h2,_,h4⟩ := layer_support h S Y hY
  exact h4.mono h2

/-- A product of d layers of gates on blocks of diameter at most r. -/
inductive IsCircuit (r : ℕ) : ℕ → Reg K → Prop
  | one : IsCircuit r 0 1
  | cons {d : ℕ} {T : Finset (Fin K)} {V W : Reg K} (hW : IsCircuit r d W)
      (hV : IsLayer r T V) : IsCircuit r (d+1) (V*W)

theorem IsCircuit.unitary {r d : ℕ} {V : Reg K} (h : IsCircuit r d V) :
    V ∈ unitary (Reg K) := by
  induction h with
  | one => exact one_mem _
  | cons _ hV ih => exact mul_mem hV.unitary ih

/-- A circuit of d layers has spread d r. -/
theorem IsCircuit.hasSpread {r d : ℕ} {V : Reg K} (h : IsCircuit r d V) :
    HasSpread (d*r) V := by
  induction h with
  | one =>
    intro S Y hY
    rw [one_mul,star_one,mul_one]
    exact hY.mono (subset_thicken _ S)
  | cons _ hV ih =>
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact hV.hasSpread.mul ih

/-- For a unitary, the energy change is the norm of the commutator with H. -/
theorem norm_sub_conj_eq (H : Reg K) {V : Reg K} (hV : V ∈ unitary (Reg K)) :
    ‖H-V*H*star V‖=‖H*V-V*H‖ := by
  have e : H*V-V*H=(H-V*H*star V)*V := by
    rw [sub_mul,mul_assoc (V*H),Unitary.star_mul_self_of_mem hV,mul_one]
  rw [e,CStarRing.norm_mul_mem_unitary _ hV]

end Spread

variable {n : ℕ}

private theorem mem_incident {v : Fin (n+2)} {l : PathLabel n} (h : pathIncident v l) :
    l ∈ pathIncidentLabels v := by
  classical
  unfold pathIncidentLabels
  exact mem_filter.mpr ⟨mem_univ _,h⟩

/-- The chain conjugated by a unitary of spread R commutes with the chain up
to a term linear in the number of sites. -/
theorem norm_commutator_le_of_spread (u : PathShell n) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2))) {R : ℕ} (hs : HasSpread R V) {β : ℝ}
    (hβ : ∀ l, (u l)^2 ≤ β) :
    ‖pathHamiltonian u*(V*pathHamiltonian u*star V)-
        V*pathHamiltonian u*star V*pathHamiltonian u‖ ≤ 1008*β*(2*R+1)*((n+2:ℕ):ℝ) := by
  classical
  let X (l : PathLabel n) : Reg (n+2) := ((u l:ℝ):ℂ) • finitePauliMatrix (pathWord l)
  let Y (l : PathLabel n) : Reg (n+2) :=
    ((u l:ℝ):ℂ) • (V*finitePauliMatrix (pathWord l)*star V)
  have hX (l : PathLabel n) : ‖X l‖=|u l| := by
    simp only [X,norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hconj (l : PathLabel n) : ‖V*finitePauliMatrix (pathWord l)*star V‖=1 := by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
      CStarRing.norm_mem_unitary_mul _ hV,norm_finitePauliMatrix]
  have hY (l : PathLabel n) : ‖Y l‖=|u l| := by
    simp only [Y,norm_smul,hconj,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hu : pathHamiltonian u=∑ l, X l := pathHamiltonian_eq_sum u
  have hB : V*pathHamiltonian u*star V=∑ l, Y l := by
    rw [hu,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [X,Y,Matrix.mul_smul,Matrix.smul_mul]
  rw [hB,hu]
  apply (LocalErrors.norm_commutator_sums univ univ X Y).trans
  rw [sum_comm]
  let N (q : PathLabel n) : Finset (PathLabel n) :=
    (thicken R (labelSupport (pathWord q))).biUnion pathIncidentLabels
  have hβ0 : 0 ≤ β := (sq_nonneg _).trans (hβ (.inl (0,0)))
  have hpair (l q : PathLabel n) : |u l| * |u q| ≤ β := by
    nlinarith only [hβ l,hβ q,sq_nonneg (|u l|-|u q|),sq_abs (u l),sq_abs (u q)]
  have hsupp (l : PathLabel n) :
      IsSiteSupported (labelSupport (pathWord l)) (finitePauliMatrix (pathWord l)) :=
    finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun v hv => by
      by_contra hne
      exact hv (mem_labelSupport.mpr hne)
  have hterm (q l : PathLabel n) : ‖X l*Y q-Y q*X l‖ ≤ if l ∈ N q then 2*β else 0 := by
    split_ifs with hl
    · have hn := (norm_sub_le (X l*Y q) (Y q*X l)).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      rw [hX,hY] at hn
      linarith only [hn,hpair l q]
    · have hd : Disjoint (labelSupport (pathWord l))
          (thicken R (labelSupport (pathWord q))) := by
        rw [Finset.disjoint_left]
        intro v hv hvt
        apply hl
        refine mem_biUnion.mpr ⟨v,hvt,mem_incident ?_⟩
        by_contra hno
        exact (mem_labelSupport.mp hv) (pathWord_none_of_not_incidentSite v l hno)
      have hc := commute_of_isSiteSupported_disjoint hd (hsupp l) (hs _ _ (hsupp q))
      have h := (hc.smul_left ((u l:ℝ):ℂ)).smul_right ((u q:ℝ):ℂ)
      rw [show X l*Y q=Y q*X l from h.eq,sub_self,norm_zero]
  apply (sum_le_sum fun q _ => sum_le_sum fun l _ => hterm q l).trans
  have hN (q : PathLabel n) : ((N q).card:ℝ) ≤ 42*(2*R+1) := by
    have h4 : (N q).card ≤ 42*(2*R+1) := calc
      (N q).card ≤ 21*(thicken R (labelSupport (pathWord q))).card :=
        pathIncident_union_card _
      _ ≤ 21*((2*R+1)*(labelSupport (pathWord q)).card) :=
        Nat.mul_le_mul_left _ (card_thicken_le R _)
      _ ≤ 21*((2*R+1)*2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pathWord_support_card_le_two q))
      _ = 42*(2*R+1) := by ring
    exact_mod_cast h4
  have hcardL : (Fintype.card (PathLabel n):ℝ) ≤ 12*((n+2:ℕ):ℝ) := by
    have h : Fintype.card (PathLabel n) ≤ 12*(n+2) := by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      omega
    exact_mod_cast h
  have hR0 : (0:ℝ) ≤ 42*(2*R+1)*(2*β) := mul_nonneg (by positivity) (by linarith only [hβ0])
  calc ∑ q, ∑ l, (if l ∈ N q then 2*β else 0)
      = ∑ q, ((N q).card:ℝ)*(2*β) := by
        refine sum_congr rfl fun q _ => ?_
        rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ _q : PathLabel n, 42*(2*(R:ℝ)+1)*(2*β) :=
        sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hN q) (by linarith only [hβ0])
    _ = (Fintype.card (PathLabel n):ℝ)*(42*(2*R+1)*(2*β)) := by
        rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ 12*((n+2:ℕ):ℝ)*(42*(2*R+1)*(2*β)) := mul_le_mul_of_nonneg_right hcardL hR0
    _ = 1008*β*(2*R+1)*((n+2:ℕ):ℝ) := by ring

/-- A unitary of spread R at squared distance 2(1-δ) from the evolution at
some date, up to a phase, changes the energy by at most of order
(β(2R+1)K/δ)^(1/2). -/
theorem energy_change_of_spread (u : PathShell n) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2))) {R : ℕ} (hs : HasSpread R V) (t : ℝ) (z : ℂ) (hz : ‖z‖=1)
    {δ : ℝ} (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ)) {β : ℝ}
    (hβ : ∀ l, (u l)^2 ≤ β) :
    δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖^2 ≤ 252*π^2*β*(2*R+1)*((n+2:ℕ):ℝ) := by
  have hrot : 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2/2)*
      ‖pathHamiltonian u-V*pathHamiltonian u*star V‖^2 ≤
      π^2*‖pathHamiltonian u*(V*pathHamiltonian u*star V)-
        V*pathHamiltonian u*star V*pathHamiltonian u‖ :=
    energy_rotation_sqrt_two ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩ ⟨V,hV⟩ t z hz
  have hc := norm_commutator_le_of_spread u hV hs hβ
  rw [norm_sub_conj_eq _ hV] at hrot
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith only [hfit] :
      4*δ ≤ 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2/2))
    (sq_nonneg ‖pathHamiltonian u*V-V*pathHamiltonian u‖)
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg π)
  linarith only [h1,hrot,h2]

/-- On one Gaussian draw and for every long prefix: a unitary of spread R
within squared distance 2(1-δ) of the orbit, at any date and for any phase,
changes the energy by at most of order ((2R+1) K log K/δ)^(1/2). -/
theorem gaussian_shallow_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) → ∀ R : ℕ, HasSpread R V →
        ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ,
          ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ) →
          δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖^2 ≤
            1008*π^2*(2*R+1)*((n+2:ℕ):ℝ)*log (B*((n+2:ℕ):ℝ)) := by
  obtain ⟨B,hB,hA⟩ := gaussian_pauli_transverse_local
  refine ⟨B,hB,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro u V hV R hs t z hz δ hfit
  have h := energy_change_of_spread u hV hs t z hz hfit hn.1
  linarith only [h]

/-- The same for circuits: d layers of gates on disjoint blocks of diameter
at most r, with any number of gates. -/
theorem gaussian_layered_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ (r d : ℕ) (V : Reg (n+2)), IsCircuit r d V →
        ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ,
          ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ) →
          δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖^2 ≤
            1008*π^2*(2*((d*r:ℕ):ℝ)+1)*((n+2:ℕ):ℝ)*log (B*((n+2:ℕ):ℝ)) := by
  obtain ⟨B,hB,hA⟩ := gaussian_shallow_energy
  refine ⟨B,hB,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro u r d V hV t z hz δ hfit
  exact hn V hV.unitary (d*r) hV.hasSpread t z hz δ hfit

#print axioms energy_change_of_spread
#print axioms gaussian_layered_energy
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
