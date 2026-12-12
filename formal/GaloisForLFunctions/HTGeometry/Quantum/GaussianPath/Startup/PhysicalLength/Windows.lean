import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.PhysicalLength.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.UniformOverlap

/-! # A finite window certifies a local expectation

The middle fields may be frozen in any surrounding chain. Both
guard failures and small readings are detected by the same finite
window and can be charged to a single exceptional set of positions. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open MeasureTheory Filter SpanningDensity.FixedHorizon WeakBonds
open scoped Classical Topology
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

open private window_guards from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.WindowFailures

namespace LocalWindow

abbrev Readout := ∀ {n : ℕ}, PathShell n → Fin (n+1) → ℝ → ℝ

def usable (X : Readout) (R : ℕ) (γ c t : ℝ) (ω : PathPauliDisorder) (e : Fin (n+1)) : Prop :=
  R ≤ e.val ∧ e.val+R ≤ n ∧ ω ∉ failedStrips γ R e.val ∧
    c ≤ X (pathPauliDisorderShell ω n) e t

def missing (X : Readout) (n R : ℕ) (γ c t : ℝ) (ω : PathPauliDisorder) :=
  univ.filter fun e : Fin (n+1) => ¬usable X R γ c t ω e

def reject (X : Readout) (R : ℕ) (γ c t : ℝ) (e : Fin (n+1)) : Set (WindowRows (2*R+2)) :=
  {x | let ω := extendWindow (e.val-R) x
    ω ∈ failedStrips γ R e.val ∨ X (pathPauliDisorderShell ω n) e t ≤ 2*c}

variable {X : Readout} {D : ℝ}

private theorem measurable_reject (R : ℕ)
    (hm : ∀ {n : ℕ} (e : Fin (n+1)) (t : ℝ),
      Measurable fun ω => X (pathPauliDisorderShell ω n) e t) (γ c t : ℝ) (e : Fin (n+1)) :
    MeasurableSet (reject X R γ c t e) := by
  have hs : MeasurableSet (failedStrips γ R e.val) :=
    (measurable_absentStrip ..).union (measurable_absentStrip ..)
  exact (measurable_extendWindow _ hs).union
    (measurableSet_le ((hm e t).comp (measurable_extendWindow _)) measurable_const)

variable {R : ℕ} {γ c t : ℝ}

/-- The two guard bonds control all dependence on the exterior. -/
def Localized (X : Readout) (D : ℝ) :=
  ∀ {n R : ℕ} (ω : PathPauliDisorder) (e : Fin (n+1)) (t γ : ℝ),
    R≤e.val → e.val+R≤n → ω∉failedStrips γ R e.val →
    let j := e.val-R
    let L := 2*R+2
    let ω' := extendWindow j (readWindow j L ω)
    |X (pathPauliDisorderShell ω' n) e t-X (pathPauliDisorderShell ω n) e t| ≤ D*|t| *γ

private theorem pass (hloc : Localized X D) (ω : PathPauliDisorder) (e : Fin (n+1))
    (hl : R≤e.val) (hr : e.val+R≤n) (herr : D*|t| *γ≤c)
    (h : readWindow (e.val-R) (2*R+2) ω∉reject X R γ c t e) :
    usable X R γ c t ω e := by
  have hs : ω∉failedStrips γ R e.val := fun hf => h (Or.inl ((window_guards ω R e.val γ hl).mpr hf))
  refine ⟨hl,hr,hs,?_⟩
  let v := extendWindow (e.val-R) (readWindow (e.val-R) (2*R+2) ω)
  have hbig : 2*c < X (pathPauliDisorderShell v n) e t :=
    lt_of_not_ge fun h' => h (Or.inr h')
  have hd := (abs_le.mp ((hloc ω e t γ hl hr hs).trans herr)).2
  change X (pathPauliDisorderShell v n) e t - _ ≤ c at hd
  linarith only [hbig,hd]

private theorem region (hloc : Localized X D)
    (hmeas : ∀ {n : ℕ} (e : Fin (n+1)) (t : ℝ),
      Measurable fun ω => X (pathPauliDisorderShell ω n) e t)
    (hnn : ∀ {n : ℕ} (u : PathShell n) (e : Fin (n+1)) (t : ℝ), 0 ≤ X u e t) {p : ℝ} (e : Fin (n+1))
    (hl : R≤e.val) (hr : e.val+R≤n) (herr : D*|t| *γ≤c)
    (hs : ∀ j, pathPauliDisorderLaw.real (absentStrip γ R j)≤p)
    (hp : pathPauliDisorderLaw.real {ω | |X (pathPauliDisorderShell ω n) e t|≤3*c} ≤ p) :
    (windowLaw (2*R+2)).real (reject X R γ c t e) ≤ 3*p := by
  let A := failedStrips γ R e.val
  let B := {ω | |X (pathPauliDisorderShell ω n) e t|≤3*c}
  have hA : pathPauliDisorderLaw.real A ≤ 2*p :=
    (measureReal_union_le _ _).trans ((add_le_add (hs _) (hs _)).trans_eq (two_mul p).symm)
  rw [←(readWindow_preserving (e.val-R) (2*R+2)).measureReal_preimage
    (measurable_reject _ hmeas _ _ _ _).nullMeasurableSet]
  refine (measureReal_mono (s₂:=A∪B) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le A B).trans ((add_le_add hA hp).trans_eq (by ring)))
  intro ω hw
  by_cases h : ω∈A
  · exact Or.inl h
  right
  let v := extendWindow (e.val-R) (readWindow (e.val-R) (2*R+2) ω)
  rcases hw with hf|hf
  · exact (h ((window_guards ω R e.val γ hl).mp hf)).elim
  have hd := (abs_le.mp ((hloc ω e t γ hl hr h).trans herr)).1
  have hn : 0 ≤ X (pathPauliDisorderShell ω n) e t := hnn _ _ _
  change X (pathPauliDisorderShell v n) e t≤2*c at hf
  change -c ≤ X (pathPauliDisorderShell v n) e t - _ at hd
  change |X (pathPauliDisorderShell ω n) e t|≤3*c
  rw [abs_of_nonneg hn]
  linarith only [hf,hd]

private def shifted (X : Readout) (n R : ℕ) (γ c t : ℝ) (s : ℕ) : Set (WindowRows (2*R+2)) :=
  if h : s+R+R≤n then reject X R γ c t (n:=n) ⟨s+R,by omega⟩ else ∅

theorem failed_count (hloc : Localized X D) (n : ℕ) (ω : PathPauliDisorder) (herr : D*|t| *γ≤c) (R : ℕ) :
    (missing X n R γ c t ω).card ≤ 2*R+
      ((Finset.range (n+1)).filter fun s => readWindow s (2*R+2) ω∈shifted X n R γ c t s).card := by
  let B := univ.filter fun e : Fin (n+1) => e.val<R ∨ n<e.val+R
  let F := missing X n R γ c t ω
  let A := (Finset.range (n+1)).filter fun s => readWindow s (2*R+2) ω∈shifted X n R γ c t s
  have ends {e : Fin (n+1)} (he : e∈F \ B) : R≤e.val ∧ e.val+R≤n := by
    have h := (mem_sdiff.mp he).2
    simp only [B,mem_filter,mem_univ,true_and,not_or,not_lt] at h
    exact h
  have hi : (F \ B).card ≤ A.card := by
    apply card_le_card_of_injOn fun e : Fin (n+1) => e.val-R
    · intro e he
      obtain ⟨hl,hr⟩ := ends he
      refine mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le e.val R).trans_lt e.isLt),?_⟩
      simp only [shifted,dif_pos (show e.val-R+R+R≤n by omega)]
      have heq : (⟨e.val-R+R,by omega⟩ : Fin (n+1))=e := Fin.ext (Nat.sub_add_cancel hl)
      rw [heq]
      by_contra hn
      exact (mem_filter.mp (mem_sdiff.mp he).1).2 (pass hloc ω e hl hr herr hn)
    · intro e he j hj h
      change e.val-R=j.val-R at h
      have := (ends he).1
      have := (ends hj).1
      exact Fin.ext (by omega)
  have hsub : F ⊆ B∪(F \ B) := by
    intro e he
    by_cases h : e∈B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  exact ((card_le_card hsub).trans (card_union_le ..)).trans (Nat.add_le_add (boundary_count ..) hi)

private theorem local_tail (hloc : Localized X D)
    (hmeas : ∀ {n : ℕ} (e : Fin (n+1)) (t : ℝ),
      Measurable fun ω => X (pathPauliDisorderShell ω n) e t)
    (hnn : ∀ {n : ℕ} (u : PathShell n) (e : Fin (n+1)) (t : ℝ), 0 ≤ X u e t) {p : ℝ} (hp : 0<p)
    (herr : D*|t| *γ≤c)
    (hs : ∀ j, pathPauliDisorderLaw.real (absentStrip γ R j)≤p)
    (hh : ∀ e : Fin (n+1), R≤e.val → e.val+R≤n →
      pathPauliDisorderLaw.real {ω | |X (pathPauliDisorderShell ω n) e t|≤3*c} ≤ p)
    (hl : 2*(R:ℝ)+4*p*((2*R+2:ℕ):ℝ) ≤ n*(4*p)) :
    pathPauliDisorderLaw.real {ω | 8*p*(n+1:ℕ) ≤ ((missing X n R γ c t ω).card:ℝ)}
      ≤ (2*R+2:ℕ)*Real.exp (-2*p^2*(n/(2*R+2)+1:ℕ)) := by
  let L := 2*R+2
  letI : NeZero L := ⟨by dsimp only [L]; omega⟩
  let M := n/L+1
  let S := shifted X n R γ c t
  have hm (s) : MeasurableSet (S s) := by
    dsimp only [S,shifted]
    split
    · exact measurable_reject _ hmeas _ _ _ _
    · exact MeasurableSet.empty
  have hprob (s) : (windowLaw L).real (S s)≤3*p := by
    dsimp only [S,shifted]
    split
    next he =>
      let e : Fin (n+1) := ⟨s+R,by omega⟩
      have h₁ : R ≤ e.val := Nat.le_add_left ..
      exact region hloc hmeas hnn e h₁ he herr hs (hh e h₁ he)
    next => simpa only [measureReal_empty] using (mul_nonneg (by norm_num : (0:ℝ)≤3) hp.le)
  have hbound := gaussian_overlapping_windows (L:=L) n S hm hprob hp.le
  refine (measureReal_mono (μ:=pathPauliDisorderLaw) ?_ (measure_ne_top _ _)).trans hbound
  intro ω hω
  let K := ((Finset.range (n+1)).filter fun s => readWindow s L ω∈S s).card
  have hk : ((missing X n R γ c t ω).card:ℝ)≤2*(R:ℝ)+K := by
    exact_mod_cast (show (missing X n R γ c t ω).card≤2*R+K from failed_count hloc n ω herr R)
  have hcapacity : (L:ℝ)*(M:ℝ)≤(n:ℝ)+L := by
    have hnat : L*M ≤ n+L := by
      dsimp only [M]
      rw [Nat.mul_succ,Nat.mul_comm L (n/L)]
      exact Nat.add_le_add_right (Nat.div_mul_le_self n L) _
    exact_mod_cast hnat
  change 8*p*(n+1:ℕ)≤((missing X n R γ c t ω).card:ℝ) at hω
  change (L:ℝ)*((3*p+p)*M) ≤ K
  have hc := mul_le_mul_of_nonneg_left hcapacity (by positivity : 0≤4*p)
  rw [Nat.cast_succ] at hω
  change 2*(R:ℝ)+4*p*L ≤ n*(4*p) at hl
  linarith only [hc,hk,hω,hl,hp]

/-- Sampling one time, exponential tails hold uniformly throughout
any fixed compact interval bounded away from zero. -/
theorem window_tail (hloc : Localized X D)
    (hmeas : ∀ {n : ℕ} (e : Fin (n+1)) (t : ℝ),
      Measurable fun ω => X (pathPauliDisorderShell ω n) e t)
    (hnn : ∀ {n : ℕ} (u : PathShell n) (e : Fin (n+1)) (t : ℝ), 0 ≤ X u e t)
    (hD : 0 ≤ D) {A T p : ℝ} (ha : 0<A) (hp : 0<p)
    (hsmall : ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (e : Fin (n+1)) (t : ℝ), t∈Set.Icc A T →
      r+1≤e.val → e.val+(r+1)≤n →
      pathPauliDisorderLaw {ω | |X (pathPauliDisorderShell ω n) e t|≤c} ≤ ENNReal.ofReal p) :
    ∃ c>0, ∀ γ>0, D*(|T|+1)*γ≤c → ∃ R : ℕ, r<R ∧
      ∀ᶠ n : ℕ in atTop, ∀ t∈Set.Icc A T,
        pathPauliDisorderLaw.real {ω | 8*p*(n+1:ℕ)≤((missing X n R γ c t ω).card:ℝ)}
        ≤ (2*R+2:ℕ)*Real.exp (-2*p^2*(n/(2*R+2)+1:ℕ)) := by
  obtain ⟨c₀,hc₀,hsmall⟩ := hsmall
  let c := c₀/3
  refine ⟨c,by unfold c; positivity,?_⟩
  intro γ hγ hmargin
  obtain ⟨z,hz,hstrip⟩ := gaussian_weak_strip hγ
  obtain ⟨R,hR,htail⟩ := ((eventually_gt_atTop r).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hz.1 hz.2).eventually_lt_const hp)).exists
  let L := 2*R+2
  have hguard (s : ℕ) : pathPauliDisorderLaw.real (absentStrip γ R s)≤p :=
    (hstrip R (fun i => s+i.val) (fun _ _ he => Fin.ext (Nat.add_left_cancel he))).le.trans htail.le
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt ((2*(R:ℝ)+4*p*L)/(4*p))
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro t ht
  have hl : 2*(R:ℝ)+4*p*L ≤ n*(4*p) :=
    (div_le_iff₀ (by positivity : 0<4*p)).mp (hn₀.le.trans (Nat.cast_le.mpr hn))
  have hweak : D*|t| *γ≤c := by
    have htime : |t|≤|T|+1 := by
      rw [abs_of_pos (ha.trans_le ht.1)]
      linarith only [ht.2,le_abs_self T]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htime (by positivity)) hγ.le).trans hmargin
  apply local_tail hloc hmeas hnn hp hweak hguard _ hl
  intro e h₁ h₂
  rw [show 3*c=c₀ by dsimp only [c]; ring]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsmall n e t ht (by omega) (by omega))).trans_eq
    (ENNReal.toReal_ofReal hp.le)

#print axioms window_tail

end LocalWindow

abbrev usable (r R : ℕ) (γ c t : ℝ) (ω : PathPauliDisorder) (e : Fin (n+1)) :=
  LocalWindow.usable (fun {_} => observed r) R γ c t ω e

abbrev missing (r n R : ℕ) (γ c t : ℝ) (ω : PathPauliDisorder) :=
  LocalWindow.missing (fun {_} => observed r) n R γ c t ω

theorem window_tail {A T p : ℝ} (ha : 0<A) (hp : 0<p) (hr : 0<r) :
    ∃ c>0, ∀ γ>0, 72*price r*r*(|T|+1)*γ≤c → ∃ R : ℕ, r<R ∧
      ∀ᶠ n : ℕ in atTop, ∀ t∈Set.Icc A T,
        pathPauliDisorderLaw.real {ω | 8*p*(n+1:ℕ)≤((missing r n R γ c t ω).card:ℝ)}
        ≤ (2*R+2:ℕ)*Real.exp (-2*p^2*(n/(2*R+2)+1:ℕ)) := by
  have h := price_pos r
  exact LocalWindow.window_tail (X:=fun {_} => observed r) (D:=72*price r*r)
    (fun {_ _} ω e t γ => masked r ω e t γ) (fun {_} e t => measurable_observed r e t)
    (fun {_} _ _ _ => signal_nonneg _ _) (by positivity) ha hp (gaussian_observed ha hp hr)

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Orthogonality on any positive fraction of deficient cuts

Splitting prefix cuts into residue classes puts a weak link
between any two passing tests of the same class. The family of
tests allowed to vanish can be chosen after seeing the evolution. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open MeasureTheory Filter SpanningDensity.FixedHorizon WeakBonds
open scoped Classical Topology
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

open private residue_spacing from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.SeparatedCuts

def observedState (r n : ℕ) (t : ℝ) (ω : PathPauliDisorder) :=
  state r (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)

def charge (r : ℕ) (T : ℝ) := 16*(price r)^2 * (r * ((|T|+1)*9))

def cost (r : ℕ) (b c : ℝ) := 2*(2*price r)^2/(c*b)^2

variable {A T t γ b c : ℝ} {R : ℕ}

private theorem color_pair (ω : PathPauliDisorder) (ht : |t|≤|T|+1)
    {i j : Fin (n+1)} (hi : usable r R γ c t ω i)
    (ho : i<j) (he : i.val%R=j.val%R) :
    let v := observedState r n t ω
    ‖inner ℂ (fluctuation (leftBlock i) v) (fluctuation (leftBlock j) v)‖ ≤ charge r T*γ := by
  intro v
  have hm : i ∉ missedBonds n R γ ω := fun h => hi.2.2.1 (mem_filter.mp h).2
  obtain ⟨_,e,_,hie,_,hel,_,hen⟩ := brackets_of_not_missed ω hi.1 hi.2.1 hm
  have hej : e ≤ j := hel.trans (residue_spacing he ho)
  refine (intervening r _ hie.le hej t).trans ?_
  have h := mul_le_mul ht hen (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r))
    (show 0 ≤ 16*(price r)^2 by positivity)).trans_eq (by unfold charge; ring)

private theorem color_bound (ω : PathPauliDisorder) (ht : |t|≤|T|+1)
    (hb : 0<b) (hc : 0<c) (hγ : charge r T*γ≤(c*b)^2/2)
    {y : Vec (n+2) r} (hy : ‖y‖=1) (ho : b≤‖inner ℂ y (observedState r n t ω)‖)
    (s : Finset (Fin (n+1)))
    (hs : ∀ i ∈ s, usable r R γ c t ω i)
    (h : ∀ i ∈ s, alt (leftBlock i) y=0)
    (he : ∀ i ∈ s, ∀ j ∈ s, i.val%R=j.val%R) :
    (s.card:ℝ) ≤ cost r b c := by
  have hx : ‖observedState r n t ω‖=1 :=
    unit_state _ (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) _)
  apply bounded_failures s leftBlock hx hy hc (fun i hi => (hs i hi).2.2.2) h hb ho
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact (color_pair ω ht (hs i hi) hl (he i hi j hj)).trans hγ
  rw [←inner_conj_symm,Complex.norm_conj]
  exact (color_pair ω ht (hs j hj) hl (he j hj i hi)).trans hγ

/-- One constant per residue class suffices after discarding the
failed windows. -/
theorem LocalWindow.colors {L : ℕ} (hL : 0<L) {M : ℝ}
    (s F : Finset (Fin (n+1)))
    (h : ∀ G ⊆ s \ F, (∀ i∈G, ∀ j∈G, i.val%L=j.val%L) → (G.card:ℝ)≤M) :
    (s.card:ℝ)≤F.card+L*M := by
  let G := s \ F
  let f (e : Fin (n+1)) := e.val%L
  have h₁ : s ⊆ F∪G := by
    intro i hi
    by_cases h : i ∈ F
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hsum : (s.card:ℝ) ≤ (F.card:ℝ)+G.card := by
    exact_mod_cast (card_le_card h₁).trans (card_union_le ..)
  refine hsum.trans (add_le_add le_rfl ?_)
  have hf : Set.MapsTo f G (Finset.range L) := fun i _ => mem_range.mpr (Nat.mod_lt _ hL)
  rw [card_eq_sum_card_fiberwise hf,Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range L, M := by
      refine sum_le_sum fun k _ => h _ (filter_subset ..) ?_
      intro i hi j hj
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Every test missed by a common correlated unit vector is charged
either to the physical exceptional set or to a constant per color. -/
theorem all_colors (ω : PathPauliDisorder) (ht : |t|≤|T|+1)
    (hR : 0<R) (hb : 0<b) (hc : 0<c) (hγ : charge r T*γ≤(c*b)^2/2)
    {y : Vec (n+2) r} (hy : ‖y‖=1) (ho : b≤‖inner ℂ y (observedState r n t ω)‖)
    (s : Finset (Fin (n+1))) (h : ∀ i ∈ s, alt (leftBlock i) y=0) :
    (s.card:ℝ) ≤ (missing r n R γ c t ω).card+R*cost r b c := by
  apply LocalWindow.colors hR
  intro G hG he
  refine color_bound ω ht hb hc hγ hy ho G ?_
    (fun _ hi => h _ (mem_sdiff.mp (hG hi)).1) he
  intro i hi
  exact of_not_not fun hn => (mem_sdiff.mp (hG hi)).2 (mem_filter.mpr ⟨mem_univ _,hn⟩)

def obstruction (r n : ℕ) (t η b : ℝ) : Set PathPauliDisorder :=
  {ω | ∃ y : Vec (n+2) r, ‖y‖=1 ∧ b≤‖inner ℂ y (observedState r n t ω)‖ ∧
    ∃ s : Finset (Fin (n+1)), η*(n+1:ℕ) ≤ (s.card:ℝ) ∧ ∀ i ∈ s, alt (leftBlock i) y=0}

private theorem density_scale (r : ℕ) (T : ℝ) (hr : 0<r) (hc : 0<c) (hb : 0<b) :
    ∃ γ>0, 72*price r*r*(|T|+1)*γ≤c ∧ charge r T*γ≤(c*b)^2/2 := by
  let S := 72*price r*r*(|T|+1)
  have := price_pos r
  have hS : 0<S := by unfold S; positivity
  have hB : 0<charge r T := by unfold charge; positivity
  refine ⟨min (c/S) (((c*b)^2/2)/charge r T),by positivity,?_,?_⟩
  · rw [mul_comm,←le_div_iff₀ hS]
    exact min_le_left ..
  rw [mul_comm,←le_div_iff₀ hB]
  exact min_le_right ..

theorem LocalWindow.exponential {X : LocalWindow.Readout} {p M : ℝ} (ha : 0<A) (hp : 0<p)
    (S : ℕ → ℝ → Set PathPauliDisorder)
    (hbad : ∀ᶠ n : ℕ in atTop, ∀ t∈Set.Icc A T,
      pathPauliDisorderLaw.real {ω | 8*p*(n+1:ℕ)≤((LocalWindow.missing X n R γ c t ω).card:ℝ)}
        ≤ (2*R+2:ℕ)*Real.exp (-2*p^2*(n/(2*R+2)+1:ℕ)))
    (hcount : ∀ n t, |t|≤|T|+1 → ∀ ω∈S n t,
      16*p*(n+1:ℕ)≤((LocalWindow.missing X n R γ c t ω).card:ℝ)+M) :
    ∃ L>0, ∃ α>0, ∀ᶠ n : ℕ in atTop, ∀ t∈Set.Icc A T,
      pathPauliDisorderLaw.real (S n t)≤ L*Real.exp (-α*n) := by
  let L := 2*R+2
  have hL : 0<(L:ℝ) := by dsimp only [L]; positivity
  let α := 2*p^2/(L:ℝ)
  have hα : 0<α := by unfold α; positivity
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (M/(8*p))
  refine ⟨L,hL,α,hα,?_⟩
  filter_upwards [hbad,eventually_ge_atTop n₀] with n hn hnn
  intro t ht
  have htime : |t|≤|T|+1 := by
    rw [abs_of_pos (ha.trans_le ht.1)]
    linarith only [le_abs_self T,ht.2]
  have hconst : M ≤ (n+1:ℕ)*(8*p) :=
    (div_le_iff₀ (by positivity : 0<8*p)).mp (hn₀.le.trans (Nat.cast_le.mpr (by omega)))
  have hsub : S n t ⊆
      {ω | 8*p*(n+1:ℕ)≤((LocalWindow.missing X n R γ c t ω).card:ℝ)} := by
    intro ω hw
    have hq := hcount n t htime ω hw
    change 8*p*(n+1:ℕ)≤((LocalWindow.missing X n R γ c t ω).card:ℝ)
    linarith only [hconst,hq]
  refine ((measureReal_mono (μ:=pathPauliDisorderLaw) hsub (measure_ne_top _ _)).trans (hn t ht)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply Real.exp_le_exp.mpr
  have hnat : n≤L*(n/L+1) := by
    have hquot := Nat.mod_add_div n L
    have hrem := Nat.mod_lt n (Nat.cast_pos.mp hL)
    rw [Nat.mul_succ]
    omega
  have hq : (n:ℝ)/(L:ℝ)≤((n/L+1:ℕ):ℝ) := (div_le_iff₀ hL).mpr (by
    rw [mul_comm]
    exact_mod_cast hnat)
  have hprod := mul_le_mul_of_nonneg_left hq (by positivity : 0≤2*p^2)
  change -2*p^2*((n/L+1:ℕ):ℝ) ≤ -(2*p^2/(L:ℝ))*n
  exact (show -2*p^2*((n/L+1:ℕ):ℝ) = -(2*p^2*((n/L+1:ℕ):ℝ)) by ring).le.trans
    ((neg_le_neg hprod).trans_eq (by ring))

theorem exponential (hr : 0<r) {η : ℝ} (ha : 0<A) (hη : 0<η) (hb : 0<b) (T : ℝ) :
    ∃ L>0, ∃ α>0, ∀ᶠ n : ℕ in atTop, ∀ t∈Set.Icc A T,
      pathPauliDisorderLaw.real (obstruction r n t η b)≤ L*Real.exp (-α*n) := by
  let p := η/16
  have hp : 0<p := by unfold p; positivity
  obtain ⟨c,hc,hs⟩ := window_tail (T:=T) ha hp hr
  obtain ⟨γ,hγ,h₁,h₂⟩ := density_scale r T hr hc hb
  obtain ⟨R,hR,hbad⟩ := hs γ hγ h₁
  refine LocalWindow.exponential (M:=R*cost r b c) ha hp
    (fun n t => obstruction r n t η b) hbad ?_
  rintro n t htime ω ⟨y,hy,ho,s,hc',h⟩
  rw [show 16*p=η by unfold p; ring]
  exact hc'.trans (all_colors ω htime (hr.trans hR) hb hc h₂ hy ho s h)

#print axioms all_colors
#print axioms exponential

end
end GaloisForLFunctions.HTGeometry.PhysicalLength

/-! ## Uniform exclusion for correlated tensors

The window tail pays for a fine mesh. The physical speed bound
transfers an arbitrary correlated vector from its own date to the
mesh, without moving the cuts or projecting the vector again. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PhysicalLength
noncomputable section

variable {n r : ℕ}
open MeasureTheory Filter SpanningDensity.FixedHorizon WeakBonds
open scoped Classical Topology
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
open GaloisForLFunctions.RHTower OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw
open private grid near_grid from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.UniformOverlap

variable {A T η b : ℝ}

theorem grid_avoid (hT : A≤T) (S : ℕ → ℝ → Set PathPauliDisorder)
    (h : ∃ L>0, ∃ α>0, ∀ᶠ n : ℕ in atTop, ∀ t∈Set.Icc A T,
      pathPauliDisorderLaw.real (S n t) ≤ L*Real.exp (-α*n)) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ i : Fin (n^3),
      ω ∉ S n (grid A T n i.val) := by
  obtain ⟨L,hL,α,hα,htail⟩ := h
  let B (n : ℕ) := ⋃ i : Fin (n^3), S n (grid A T n i.val)
  have hs : Summable fun n => pathPauliDisorderLaw.real (B n) := by
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 3 hα).mul_left L).of_norm_bounded_eventually_nat ?_
    filter_upwards [htail] with n hn
    have hg (j : Fin (n^3)) : grid A T n j.val∈Set.Icc A T :=
      ⟨le_min hT (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))),min_le_left ..⟩
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply (measureReal_iUnion_fintype_le _).trans
    apply (sum_le_sum (s:=univ) (fun j _ => hn _ (hg j))).trans_eq
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    ring
  have hB : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ω∉B n := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top
  filter_upwards [hB] with ω hω
  filter_upwards [hω] with n hn
  exact fun i hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)

private theorem step {C t u : ℝ} {ω : PathPauliDisorder} (hb : 0<b)
    (hC : 0<C) (hn : 2≤n) (hc : 4*r*C/b < (n:ℝ))
    (hH : ‖pathHamiltonian (pathPauliDisorderShell ω n)‖ ≤ C*(n+2:ℕ))
    (hg : |t-u| ≤ 1/(n:ℝ)^2) :
    ‖observedState r n t ω-observedState r n u ω‖ ≤ b/2 := by
  have h₀ : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs := isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)
  apply (state_lipschitz r (unitaryEvolution_mem_unitary hs t) (unitaryEvolution_mem_unitary hs u)).trans
  have hh := (norm_unitaryEvolution_time_sub_le hs t u).trans
    (mul_le_mul hH hg (abs_nonneg _) (mul_nonneg hC.le (Nat.cast_nonneg _)))
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)).trans ?_
  have hK := (div_lt_iff₀ hb).mp hc
  have hN : ((n+2:ℕ):ℝ)≤2*n := by exact_mod_cast (show n+2≤2*n by omega)
  have h := mul_le_mul_of_nonneg_left hN (show 0≤r*C by positivity)
  rw [mul_one_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [h,mul_le_mul_of_nonneg_right hK.le h₀.le]

private theorem uniform (hr : 0<r) (ha : 0<A) (hη : 0<η) (hb : 0<b) (T : ℝ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T,
      ω ∉ obstruction r n t η b := by
  by_cases hT : A≤T
  · obtain ⟨C,hC,hbound⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
    obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (T-A) (4*r*C/b))
    filter_upwards [grid_avoid hT (fun n t => obstruction r n t η (b/2)) (exponential hr ha hη (half_pos hb) T),hbound] with ω hω hnorm
    filter_upwards [hω,hnorm,eventually_ge_atTop n₀,eventually_ge_atTop 2] with n hn hH hnn hn₂
    rintro t ht ⟨y,hy,ho,s,hs,he⟩
    have hlarge := hn₀.trans_le (Nat.cast_le.mpr hnn)
    obtain ⟨j,hj⟩ := near_grid ht (Nat.cast_pos.mpr (by omega)) ((le_max_left ..).trans_lt hlarge)
    let u := grid A T n j.val
    have hh := step hb hC hn₂ ((le_max_right ..).trans_lt hlarge) hH hj
    apply hn j
    refine ⟨y,hy,?_,s,hs,he⟩
    have he' := norm_sub_norm_le (inner ℂ y (observedState r n t ω))
      (inner ℂ y (observedState r n u ω))
    rw [←inner_sub_right] at he'
    have h := he'.trans (norm_inner_le_norm ..)
    rw [hy,one_mul] at h
    exact (by linarith only [ho,h.trans hh] :
      b/2 ≤ ‖inner ℂ y (observedState r n u ω)‖)
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ ht => (hT (ht.1.trans ht.2)).elim

private theorem table (r j : ℕ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, 0<r →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (1/((j:ℝ)+1)) ((j:ℝ)+1),
        ω ∉ obstruction r n t (1/((j:ℝ)+1)) (1/((j:ℝ)+1)) := by
  by_cases hr : 0<r
  · have h : 0<1/((j:ℝ)+1) := by positivity
    filter_upwards [uniform hr h h h ((j:ℝ)+1)] with _ hω
    exact fun _ => hω
  exact Eventually.of_forall fun _ hr' => (hr hr').elim

/-- All compact positive intervals, test orders, and fixed overlap
floors work on one draw. No measurability of the selected cuts,
date, or approximation is needed. -/
theorem gaussian_vectors :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ r : ℕ, 0<r → ∀ A T η b : ℝ, 0<A → 0<η → 0<b →
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc A T, ∀ y : Vec (n+2) r, ‖y‖=1 →
        b ≤ ‖inner ℂ y (observedState r n t ω)‖ →
        ∀ s : Finset (Fin (n+1)), (∀ i ∈ s, alt (leftBlock i) y=0) →
          (s.card:ℝ)<η*(n+1:ℕ) := by
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr (table r)] with ω hω
  intro r hr A T η b ha hη hb
  obtain ⟨j,hj⟩ := exists_nat_gt (max T (max (1/A) (max (1/η) (1/b))))
  have hh := hj.le.trans (le_add_of_nonneg_right zero_le_one)
  simp only [max_le_iff] at hh
  have hj' : 0<(j:ℝ)+1 := by positivity
  have convert' (x : ℝ) (hx : 0<x) (h : 1/x≤(j:ℝ)+1) : 1/((j:ℝ)+1) ≤ x := by
    rw [div_le_iff₀ hj',mul_comm]
    exact (div_le_iff₀ hx).mp h
  filter_upwards [hω r j hr] with n hn
  intro t ht y hy ho s hs
  apply lt_of_not_ge
  intro hg
  exact hn t ⟨(convert' _ ha hh.2.1).trans ht.1,ht.2.trans hh.1⟩
    ⟨y,hy,(convert' _ hb hh.2.2.2).trans ho,s,
      (mul_le_mul_of_nonneg_right (convert' _ hη hh.2.2.1) (Nat.cast_nonneg _)).trans hg,hs⟩

#print axioms gaussian_vectors

end
end GaloisForLFunctions.HTGeometry.PhysicalLength
