import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.Spread
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SiteAverages
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.WindowSpread
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.IncidentMass

/-!
# The chain acts boundedly on local operators

Let H be a nearest-neighbour Pauli chain with couplings of size at most b,
and X a Hermitian sum of Hermitian terms, each acting on an interval of at
most k sites. Then

  ‖[H, X]‖ ≤ 378 k b ‖X‖,

with no dependence on the number of sites or of terms.

Proof. Cut the chain into blocks of k sites and average X over every third
block. The average Φ X is a sum of terms each inside one window between two
averaged blocks; the remainder X - Φ X is a sum of terms each inside one
window around an averaged block. In either family the windows are disjoint
and have at most 3k sites. A term in a window W commutes with the part of H
off W, and the rest of H has norm at most 63 k b; the commutators of
disjoint windows add up to at most twice that times the norm of the sum.
Since ‖Φ X‖ ≤ ‖X‖ and ‖X - Φ X‖ ≤ 2‖X‖, the two families give 126 + 252.

Consequence. For a unitary V of spread R the change V H V* - H is such a sum
with k = 2R + 2. Energy rotation bounds the square of its norm by its
commutator with H, which is now linear in the norm: a unitary of spread R at
squared distance 2(1-δ) from the orbit, at any date, satisfies

  δ ‖H V - V H‖ ≤ 189 π² (R+1) b,

independently of the number of sites.
-/

open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open SparseWords
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

section Blocks

private theorem block_le {k : ℕ} (hk : 0 < k) {v w : ℕ} (h : v < w+k) : v/k ≤ w/k+1 := by
  have h1 : v/k ≤ (w+k)/k := Nat.div_le_div_right h.le
  rwa [Nat.add_div_right w hk] at h1

private theorem lt_of_block_le {k : ℕ} (hk : 0 < k) {v w : ℕ} (h : v/k ≤ w/k+2) :
    v < w+3*k :=
  calc v < k*(v/k+1) := Nat.lt_mul_div_succ v hk
    _ ≤ k*(w/k+3) := Nat.mul_le_mul_left k (by omega)
    _ = k*(w/k)+3*k := by ring
    _ ≤ w+3*k := Nat.add_le_add_right (Nat.mul_div_le w k) _

private theorem fiber_one {a a' : ℕ} (h : a/3=a'/3) : a ≤ a'+2 := by omega

private theorem fiber_two {a a' : ℕ} (h : (a+1)/3=(a'+1)/3) : a ≤ a'+2 := by omega

private theorem window_one {a a' : ℕ} (h1 : a ≤ a'+1) (h2 : a' ≤ a+1) (h3 : ¬a%3=0)
    (h4 : ¬a'%3=0) : a/3=a'/3 := by omega

private theorem window_two {a a' g : ℕ} (hg : g%3=0) (h1 : a ≤ g+1) (h2 : g ≤ a+1)
    (h3 : a' ≤ g+1) (h4 : g ≤ a'+1) : (a+1)/3=(a'+1)/3 := by omega

/-- A set of sites of diameter below L has at most L sites. -/
private theorem card_le_of_diam {K : ℕ} (S : Finset (Fin K)) {L : ℕ}
    (h : ∀ v ∈ S, ∀ w ∈ S, (v:ℕ) < w+L) : S.card ≤ L := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨s,hs,hmin⟩ := S.exists_min_image (fun v : Fin K => (v:ℕ)) hne
  have hinj : Set.InjOn (fun v : Fin K => (v:ℕ)-(s:ℕ)) S := by
    intro a ha c hc hac
    have h1 : (s:ℕ) ≤ a := hmin a ha
    have h2 : (s:ℕ) ≤ c := hmin c hc
    have h3 : (a:ℕ)-(s:ℕ)=(c:ℕ)-(s:ℕ) := hac
    apply Fin.ext
    omega
  calc S.card = (S.image fun v : Fin K => (v:ℕ)-(s:ℕ)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range L).card := card_le_card (by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        have h0 : (s:ℕ) ≤ v := hmin v hv
        have h1 := h v hv s hs
        have h2 : (v:ℕ)-(s:ℕ) < L := by omega
        exact mem_range.mpr h2)
    _ = L := card_range L

/-- Index of the window containing a set on which f is constant. -/
private def windowOf {K : ℕ} (f : Fin K → ℕ) (T : Finset (Fin K)) : ℕ :=
  if h : T.Nonempty then f h.choose else 0

private theorem subset_window {K : ℕ} (f : Fin K → ℕ) {T : Finset (Fin K)}
    (h : ∀ v ∈ T, ∀ w ∈ T, f v=f w) : T ⊆ univ.filter fun v => f v=windowOf f T := by
  intro v hv
  have hne : T.Nonempty := ⟨v,hv⟩
  rw [mem_filter,windowOf,dif_pos hne]
  exact ⟨mem_univ v,h v hv _ hne.choose_spec⟩

end Blocks

variable {n : ℕ}

/-- The terms of the chain meeting a set W of sites have total norm at most
21 |W| b. -/
private theorem norm_incident_le (u : PathShell n) {b : ℝ} (hb : ∀ l, |u l| ≤ b)
    (W : Finset (Fin (n+2))) :
    ‖pathHamiltonian u-pathHamiltonianOnSites Wᶜ u‖ ≤ 21*W.card*b := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hc : ((W.biUnion pathIncidentLabels).card:ℝ) ≤ 21*W.card := by
    exact_mod_cast pathIncident_union_card W
  calc ‖pathHamiltonian u-pathHamiltonianOnSites Wᶜ u‖
      ≤ ∑ l ∈ W.biUnion pathIncidentLabels, |u l| := FirstAscent.incident_deletion W u
    _ ≤ ∑ _l ∈ W.biUnion pathIncidentLabels, b := sum_le_sum fun l _ => hb l
    _ = ((W.biUnion pathIncidentLabels).card:ℝ)*b := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 21*W.card*b := mul_le_mul_of_nonneg_right hc hb0

/-- A Hermitian sum of Hermitian terms, each inside one of pairwise disjoint
windows of at most L sites, commutes with the chain up to 42 L b times its
norm. -/
theorem norm_commutator_le_of_windows (u : PathShell n) {b : ℝ} (hb : ∀ l, |u l| ≤ b)
    (W : ℕ → Finset (Fin (n+2))) (hW : ∀ a d, a ≠ d → Disjoint (W a) (W d)) {L : ℕ}
    (hL : ∀ m, (W m).card ≤ L) {ι : Type*} [Fintype ι] (F : ι → Reg (n+2)) (c : ι → ℕ)
    (hF : ∀ q, (F q).IsHermitian) (hT : ∀ q, IsSiteSupported (W (c q)) (F q)) :
    ‖pathHamiltonian u*(∑ q, F q)-(∑ q, F q)*pathHamiltonian u‖ ≤ 42*L*b*‖∑ q, F q‖ := by
  classical
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  -- collect the terms window by window
  obtain ⟨Y,hY⟩ : ∃ Y : ℕ → Reg (n+2), ∀ m, Y m=∑ q ∈ univ.filter (fun q => c q=m), F q :=
    ⟨_,fun _ => rfl⟩
  have hYh (m : ℕ) : (Y m).IsHermitian := by
    rw [hY]
    exact Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ => h₁.add h₂)
      Matrix.isHermitian_zero fun q _ => hF q
  have hYS (m : ℕ) : IsSiteSupported (W m) (Y m) := by
    rw [hY]
    refine Finset.sum_induction _ (IsSiteSupported (W m)) (fun _ _ h₁ h₂ => h₁.add h₂)
      (IsSiteSupported.zero _) ?_
    intro q hq
    have hcq : c q=m := (mem_filter.mp hq).2
    rw [←hcq]
    exact hT q
  have hsum : ∑ q, F q=∑ m ∈ univ.image c, Y m := by
    simp only [hY]
    exact (Finset.sum_fiberwise_of_maps_to (fun q _ => mem_image_of_mem c (mem_univ q)) F).symm
  -- the part of the chain meeting a window
  obtain ⟨G,hGdef⟩ : ∃ G : ℕ → Reg (n+2),
      ∀ m, G m=pathHamiltonian u-pathHamiltonianOnSites (W m)ᶜ u := ⟨_,fun _ => rfl⟩
  have hG (m : ℕ) : ‖G m‖ ≤ 21*L*b := by
    rw [hGdef]
    refine (norm_incident_le u hb (W m)).trans ?_
    have h : ((W m).card:ℝ) ≤ L := by exact_mod_cast hL m
    have h' := mul_le_mul_of_nonneg_right h hb0
    linarith only [h']
  have hcomm (m : ℕ) : pathHamiltonian u*Y m-Y m*pathHamiltonian u=G m*Y m-Y m*G m := by
    have hc : Commute (pathHamiltonianOnSites (W m)ᶜ u) (Y m) :=
      commute_of_isSiteSupported_disjoint disjoint_compl_left
        (pathHamiltonianOnSites_isSiteSupported _ u) (hYS m)
    rw [hGdef,sub_mul,mul_sub,hc.eq]
    abel
  rw [hsum,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
  calc ‖∑ m ∈ univ.image c, (pathHamiltonian u*Y m-Y m*pathHamiltonian u)‖
      ≤ ∑ m ∈ univ.image c, ‖pathHamiltonian u*Y m-Y m*pathHamiltonian u‖ := norm_sum_le _ _
    _ = ∑ m ∈ univ.image c, ‖G m*Y m-Y m*G m‖ :=
        sum_congr rfl fun m _ => by rw [hcomm m]
    _ ≤ 2*(21*L*b)*‖∑ m ∈ univ.image c, Y m‖ :=
        sum_norm_commutator_le W hW Y hYh hYS G hG _
    _ = 42*L*b*‖∑ m ∈ univ.image c, Y m‖ := by ring

/-- The same with the windows given as the fibres of a function whose
fibres have diameter below L. -/
theorem norm_commutator_le_of_fibers (u : PathShell n) {b : ℝ} (hb : ∀ l, |u l| ≤ b)
    (f : Fin (n+2) → ℕ) {L : ℕ} (hL : ∀ v w : Fin (n+2), f v=f w → (v:ℕ) < w+L)
    {ι : Type*} [Fintype ι] (F : ι → Reg (n+2)) (T : ι → Finset (Fin (n+2)))
    (hF : ∀ q, (F q).IsHermitian) (hT : ∀ q, IsSiteSupported (T q) (F q))
    (hf : ∀ q, ∀ v ∈ T q, ∀ w ∈ T q, f v=f w) :
    ‖pathHamiltonian u*(∑ q, F q)-(∑ q, F q)*pathHamiltonian u‖ ≤ 42*L*b*‖∑ q, F q‖ := by
  classical
  refine norm_commutator_le_of_windows u hb (fun m => univ.filter fun v => f v=m) ?_ ?_ F
    (fun q => windowOf f (T q)) hF fun q => (hT q).mono (subset_window f (hf q))
  · intro a d had
    rw [Finset.disjoint_left]
    intro v hva hvd
    exact had ((mem_filter.mp hva).2.symm.trans (mem_filter.mp hvd).2)
  · intro m
    refine card_le_of_diam _ fun v hv w hw => hL v w ?_
    exact (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm

/-- **The chain acts boundedly on local operators.** A Hermitian sum of
Hermitian terms on intervals of at most k sites commutes with the chain up
to 378 k b times its norm. -/
theorem norm_commutator_le_of_local (u : PathShell n) {b : ℝ} (hb : ∀ l, |u l| ≤ b) {k : ℕ}
    (hk : 0 < k) {ι : Type*} [Fintype ι] (E : ι → Reg (n+2)) (T : ι → Finset (Fin (n+2)))
    (hE : ∀ q, (E q).IsHermitian) (hT : ∀ q, IsSiteSupported (T q) (E q))
    (hd : ∀ q, ∀ v ∈ T q, ∀ w ∈ T q, (v:ℕ) < w+k) :
    ‖pathHamiltonian u*(∑ q, E q)-(∑ q, E q)*pathHamiltonian u‖ ≤ 378*k*b*‖∑ q, E q‖ := by
  classical
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  -- every third block of k sites is averaged out
  obtain ⟨A,hAm⟩ : ∃ A : Finset (Fin (n+2)), ∀ v : Fin (n+2), v ∈ A ↔ ((v:ℕ)/k)%3=0 :=
    ⟨univ.filter fun v : Fin (n+2) => ((v:ℕ)/k)%3=0,fun v => by
      rw [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨mem_univ v,h⟩⟩⟩
  obtain ⟨Φ,hΦ⟩ := exists_isAverage A
  have hblock (q : ι) (v : Fin (n+2)) (hv : v ∈ T q) (w : Fin (n+2)) (hw : w ∈ T q) :
      (v:ℕ)/k ≤ (w:ℕ)/k+1 := block_le hk (hd q v hv w hw)
  -- the averaged terms lie between two averaged blocks
  have hf1 (q : ι) : ∀ v ∈ T q \ A, ∀ w ∈ T q \ A, ((v:ℕ)/k)/3=((w:ℕ)/k)/3 := by
    intro v hv w hw
    have hv' := mem_sdiff.mp hv
    have hw' := mem_sdiff.mp hw
    exact window_one (hblock q v hv'.1 w hw'.1) (hblock q w hw'.1 v hv'.1)
      (fun e => hv'.2 ((hAm v).mpr e)) (fun e => hw'.2 ((hAm w).mpr e))
  have h1 := norm_commutator_le_of_fibers u hb (fun v : Fin (n+2) => ((v:ℕ)/k)/3) (L := 3*k)
    (fun v w h => lt_of_block_le hk (fiber_one h)) (fun q => Φ (E q)) (fun q => T q \ A)
    (fun q => hΦ.hermitian _ (hE q)) (fun q => hΦ.supported _ _ (hT q)) hf1
  -- the remainders lie around one averaged block
  have hS2 (q : ι) :
      IsSiteSupported (if Disjoint (T q) A then ∅ else T q) (E q-Φ (E q)) := by
    by_cases hdj : Disjoint (T q) A
    · rw [if_pos hdj,hΦ.fixed _ _ (hT q) hdj,sub_self]
      exact IsSiteSupported.zero _
    · rw [if_neg hdj,sub_eq_add_neg]
      exact (hT q).add ((hΦ.supported _ _ (hT q)).mono sdiff_subset).neg
  have hf2 (q : ι) : ∀ v ∈ (if Disjoint (T q) A then ∅ else T q),
      ∀ w ∈ (if Disjoint (T q) A then ∅ else T q), ((v:ℕ)/k+1)/3=((w:ℕ)/k+1)/3 := by
    intro v hv w hw
    by_cases hdj : Disjoint (T q) A
    · rw [if_pos hdj] at hv
      exact absurd hv (notMem_empty v)
    · rw [if_neg hdj] at hv hw
      obtain ⟨g,hgT,hgA⟩ := not_disjoint_iff.mp hdj
      exact window_two ((hAm g).mp hgA) (hblock q v hv g hgT) (hblock q g hgT v hv)
        (hblock q w hw g hgT) (hblock q g hgT w hw)
  have h2 := norm_commutator_le_of_fibers u hb (fun v : Fin (n+2) => ((v:ℕ)/k+1)/3)
    (L := 3*k) (fun v w h => lt_of_block_le hk (fiber_two h)) (fun q => E q-Φ (E q))
    (fun q => if Disjoint (T q) A then ∅ else T q)
    (fun q => (hE q).sub (hΦ.hermitian _ (hE q))) hS2 hf2
  have hX1 : Φ (∑ q, E q)=∑ q, Φ (E q) := map_sum Φ E univ
  have hX2 : (∑ q, E q)-Φ (∑ q, E q)=∑ q, (E q-Φ (E q)) := by rw [hX1,sum_sub_distrib]
  rw [←hX1] at h1
  rw [←hX2] at h2
  obtain ⟨X,hX⟩ : ∃ X : Reg (n+2), X=∑ q, E q := ⟨_,rfl⟩
  rw [←hX] at h1 h2 ⊢
  have hn1 := hΦ.norm_le X
  have hn2 : ‖X-Φ X‖ ≤ 2*‖X‖ := (norm_sub_le _ _).trans (by linarith only [hn1])
  have hsplit : pathHamiltonian u*X-X*pathHamiltonian u=
      (pathHamiltonian u*Φ X-Φ X*pathHamiltonian u)+
      (pathHamiltonian u*(X-Φ X)-(X-Φ X)*pathHamiltonian u) := by
    rw [mul_sub,sub_mul]
    abel
  rw [hsplit]
  have h3 := norm_add_le (pathHamiltonian u*Φ X-Φ X*pathHamiltonian u)
    (pathHamiltonian u*(X-Φ X)-(X-Φ X)*pathHamiltonian u)
  have hc : ((3*k:ℕ):ℝ)=3*(k:ℝ) := by push_cast; ring
  rw [hc] at h1 h2
  have hkb : 0 ≤ 42*(3*(k:ℝ))*b := mul_nonneg (by positivity) hb0
  have h4 := mul_le_mul_of_nonneg_left hn1 hkb
  have h5 := mul_le_mul_of_nonneg_left hn2 hkb
  linarith only [h1,h2,h3,h4,h5]

/-- Two sites on which a term of the chain acts are neighbours. -/
private theorem support_adjacent (l : PathLabel n) {s s' : Fin (n+2)}
    (hs : s ∈ labelSupport (pathWord l)) (hs' : s' ∈ labelSupport (pathWord l)) :
    (s:ℕ) ≤ s'+1 := by
  have h1 : pathIncident s l := by
    by_contra hno
    exact (mem_labelSupport.mp hs) (pathWord_none_of_not_incidentSite s l hno)
  have h2 : pathIncident s' l := by
    by_contra hno
    exact (mem_labelSupport.mp hs') (pathWord_none_of_not_incidentSite s' l hno)
  rcases l with ⟨w,q⟩ | ⟨e,ab⟩
  · change w=s at h1
    change w=s' at h2
    rw [←h1,←h2]
    exact Nat.le_succ _
  · change e.castSucc=s ∨ e.succ=s at h1
    change e.castSucc=s' ∨ e.succ=s' at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [←h1,←h2] <;>
      simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

private theorem isHermitian_real_smul {K : ℕ} (r : ℝ) {M : Reg K} (hM : M.IsHermitian) :
    (((r:ℝ):ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,hM.eq]
  congr 1
  exact Complex.conj_ofReal r

/-- A unitary of spread R obeying the rotation inequality with factor δ
changes the energy by at most 189 π² (R+1) b/δ: its change of the chain is a
sum of Hermitian terms on intervals of 2R+2 sites. -/
theorem bounded_change_of_rotation (u : PathShell n) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2))) {R : ℕ} (hs : HasSpread R V) {δ : ℝ}
    (hrot : 4*δ*‖pathHamiltonian u-V*pathHamiltonian u*star V‖^2 ≤
      π^2*‖pathHamiltonian u*(V*pathHamiltonian u*star V)-
        V*pathHamiltonian u*star V*pathHamiltonian u‖) {b : ℝ} (hb : ∀ l, |u l| ≤ b) :
    δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖ ≤ 189*π^2*(R+1)*b := by
  classical
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb (.inl (0,0)))
  have hP (l : PathLabel n) :
      IsSiteSupported (labelSupport (pathWord l)) (finitePauliMatrix (pathWord l)) :=
    finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun v hv => by
      by_contra hne
      exact hv (mem_labelSupport.mpr hne)
  have hEh (l : PathLabel n) : (((u l:ℝ):ℂ) • (V*finitePauliMatrix (pathWord l)*star V-
      finitePauliMatrix (pathWord l))).IsHermitian :=
    isHermitian_real_smul _ ((Matrix.isHermitian_mul_mul_conjTranspose V
      (finitePauliMatrix_isHermitian (pathWord l))).sub
      (finitePauliMatrix_isHermitian (pathWord l)))
  have hES (l : PathLabel n) : IsSiteSupported (thicken R (labelSupport (pathWord l)))
      (((u l:ℝ):ℂ) • (V*finitePauliMatrix (pathWord l)*star V-
        finitePauliMatrix (pathWord l))) := by
    rw [sub_eq_add_neg]
    exact ((hs _ _ (hP l)).add ((hP l).mono (subset_thicken R _)).neg).complex_smul _
  have hdiam (l : PathLabel n) : ∀ v ∈ thicken R (labelSupport (pathWord l)),
      ∀ w ∈ thicken R (labelSupport (pathWord l)), (v:ℕ) < w+(2*R+2) := by
    intro v hv w hw
    obtain ⟨a,ha,ha1,ha2⟩ := mem_thicken.mp hv
    obtain ⟨c,hc,hc1,hc2⟩ := mem_thicken.mp hw
    have h := support_adjacent l ha hc
    omega
  have hloc := norm_commutator_le_of_local u hb (k := 2*R+2) (by omega)
    (fun l : PathLabel n => ((u l:ℝ):ℂ) • (V*finitePauliMatrix (pathWord l)*star V-
      finitePauliMatrix (pathWord l)))
    (fun l => thicken R (labelSupport (pathWord l))) hEh hES hdiam
  have hsum : ∑ l : PathLabel n, ((u l:ℝ):ℂ) • (V*finitePauliMatrix (pathWord l)*star V-
      finitePauliMatrix (pathWord l))=V*pathHamiltonian u*star V-pathHamiltonian u := by
    rw [pathHamiltonian_eq_sum,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_sub,Matrix.mul_smul,Matrix.smul_mul]
  rw [hsum] at hloc
  have e1 : pathHamiltonian u*(V*pathHamiltonian u*star V)-
      V*pathHamiltonian u*star V*pathHamiltonian u=
      pathHamiltonian u*(V*pathHamiltonian u*star V-pathHamiltonian u)-
      (V*pathHamiltonian u*star V-pathHamiltonian u)*pathHamiltonian u := by
    rw [mul_sub,sub_mul]
    abel
  rw [e1] at hrot
  rw [norm_sub_rev (V*pathHamiltonian u*star V) (pathHamiltonian u),
    norm_sub_conj_eq _ hV] at hloc
  rw [norm_sub_conj_eq _ hV] at hrot
  have hc : ((2*R+2:ℕ):ℝ)=2*(R:ℝ)+2 := by push_cast; ring
  rw [hc] at hloc
  obtain ⟨N,hN⟩ : ∃ N : ℝ, N=‖pathHamiltonian u*V-V*pathHamiltonian u‖ := ⟨_,rfl⟩
  rw [←hN] at hloc hrot ⊢
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact norm_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hloc (sq_nonneg π)
  have hkey : 4*δ*N^2 ≤ 756*π^2*(R+1)*b*N := by linarith only [hrot,h2]
  have hR0 : 0 ≤ 189*π^2*((R:ℝ)+1)*b := by positivity
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [←h0,mul_zero]
    exact hR0
  · by_contra hlt
    push Not at hlt
    have h3 := mul_lt_mul_of_pos_right hlt hpos
    nlinarith only [h3,hkey]

/-- **Bounded energy change.** A unitary of spread R at squared distance
2(1-δ) from the evolution at some date, up to a phase, changes the energy by
at most 189 π² (R+1) b/δ, whatever the number of sites. -/
theorem bounded_energy_change_of_spread (u : PathShell n) {V : Reg (n+2)}
    (hV : V ∈ unitary (Reg (n+2))) {R : ℕ} (hs : HasSpread R V) (t : ℝ) (z : ℂ) (hz : ‖z‖=1)
    {δ : ℝ} (hfit : ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ)) {b : ℝ}
    (hb : ∀ l, |u l| ≤ b) :
    δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖ ≤ 189*π^2*(R+1)*b := by
  have hrot : 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2/2)*
      ‖pathHamiltonian u-V*pathHamiltonian u*star V‖^2 ≤
      π^2*‖pathHamiltonian u*(V*pathHamiltonian u*star V)-
        V*pathHamiltonian u*star V*pathHamiltonian u‖ :=
    energy_rotation_sqrt_two ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩ ⟨V,hV⟩ t z hz
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith only [hfit] :
      4*δ ≤ 4*(1-‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2/2))
    (sq_nonneg ‖pathHamiltonian u-V*pathHamiltonian u*star V‖)
  exact bounded_change_of_rotation u hV hs (h1.trans hrot) hb

/-- On one Gaussian draw and for every long prefix: a unitary of spread R
within squared distance 2(1-δ) of the orbit, at any date and for any phase,
changes the energy by at most 378 π² (R+1) (log(BK))^(1/2)/δ. -/
theorem gaussian_shallow_bounded_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ V : Reg (n+2), V ∈ unitary (Reg (n+2)) → ∀ R : ℕ, HasSpread R V →
        ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ,
          ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ) →
          δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖ ≤
            378*π^2*(R+1)*√(log (B*((n+2:ℕ):ℝ))) := by
  obtain ⟨B,hB,hA⟩ := gaussian_pauli_transverse_local
  refine ⟨B,hB,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro u V hV R hs t z hz δ hfit
  have hb (l : PathLabel n) : |u l| ≤ 2*√(log (B*((n+2:ℕ):ℝ))) := by
    have h := Real.abs_le_sqrt (hn.1 l)
    rwa [show (4:ℝ)*log (B*((n+2:ℕ):ℝ))=2^2*log (B*((n+2:ℕ):ℝ)) by norm_num,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)] at h
  have h := bounded_energy_change_of_spread u hV hs t z hz hfit hb
  linarith only [h]

/-- The same for circuits of d layers of gates on disjoint blocks of
diameter at most r: the energy change is at most
378 π² (d r+1) (log(BK))^(1/2)/δ, whatever the number of gates. -/
theorem gaussian_layered_bounded_energy :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let u := pathPauliDisorderShell ω n
      ∀ (r d : ℕ) (V : Reg (n+2)), IsCircuit r d V →
        ∀ t : ℝ, ∀ z : ℂ, ‖z‖=1 → ∀ δ : ℝ,
          ‖unitaryEvolution (pathHamiltonian u) t-z • V‖^2 ≤ 2*(1-δ) →
          δ*‖pathHamiltonian u*V-V*pathHamiltonian u‖ ≤
            378*π^2*(((d*r:ℕ):ℝ)+1)*√(log (B*((n+2:ℕ):ℝ))) := by
  obtain ⟨B,hB,hA⟩ := gaussian_shallow_bounded_energy
  refine ⟨B,hB,?_⟩
  filter_upwards [hA] with ω hω
  filter_upwards [hω] with n hn
  intro u r d V hV t z hz δ hfit
  exact hn V hV.unitary (d*r) hV.hasSpread t z hz δ hfit

#print axioms norm_commutator_le_of_local
#print axioms bounded_energy_change_of_spread
#print axioms gaussian_layered_bounded_energy
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
