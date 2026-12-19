import GaloisForLFunctions.HTGeometry.Thermofield.LabelledData
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ProperBudgets

/-!
# When the proper joint spectra determine a common labelling

Deleting any one of at least three designated rows permits a permutation
of the levels. All other rows are kept in that comparison. The resulting
pairwise second moments suffice to expose a row whenever its omission
leaves a permutation that fails on it. The labelled Gibbs limits recover
every such exposed row. Either one partial permutation works throughout
or the tables are already pointwise equal.

One extra spectrum can even be omitted from all multiset comparisons.
The dimension of the space of possible exposing functionals rules out
two changed rows. A single changed row would require that same background
spectrum to dominate opposite inequalities.
-/

namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tomography
open _root_.HTGeometry.ConstraintRelativity.Budgets
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {p q : σ → ι → ℕ}

def Matches (p q : σ → ι → ℕ) : Prop :=
  ∃ e : Equiv.Perm ι, ∀ b i, p b i = q b (e i)

def Off (p q : σ → ι → ℕ) (a : σ) (e : Equiv.Perm ι) :=
  ∀ b, b ≠ a → ∀ i, p b i = q b (e i)

/-- Every pair is compared together. Every changed row has a comparison
covering all the others. -/
structure Coverage (p q : σ → ι → ℕ) : Prop where
  pairs : ∀ a b, ∃ e : Equiv.Perm ι, (∀ i, p a i = q a (e i)) ∧ ∀ i, p b i = q b (e i)
  removed : ∀ a, p a ≠ q a → ∃ e, Off p q a e

omit [Fintype ι] in
theorem covered (hd : 2 < Fintype.card σ) (h : Marginals p q) : Coverage p q := by
  refine ⟨fun a b => ?_,fun a _ => h a⟩
  obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp hd
  have ex : ∃ c, a ≠ c ∧ b ≠ c := by
    by_cases h : a ≠ i ∧ b ≠ i
    · exact ⟨i,h⟩
    by_cases h' : a ≠ j ∧ b ≠ j
    · exact ⟨j,h'⟩
    exact ⟨k,by grind⟩
  obtain ⟨c,ha,hb⟩ := ex
  obtain ⟨e,he⟩ := h c
  exact ⟨e,he _ ha,he _ hb⟩

def residual (x y : ι → ℕ) (i : ι) : ℤ := (x i : ℤ) - y i

def moment (x y : ι → ℕ) : ℤ := ∑ i, (x i : ℤ) * y i

omit [Fintype σ] in
theorem Coverage.moments (h : Coverage p q) (a b : σ) (e : Equiv.Perm ι) :
    moment (p a) (p b) = moment (q a ∘ e) (q b ∘ e) := by
  obtain ⟨f,hf,hg⟩ := h.pairs a b
  simp only [moment,Function.comp_apply,hf,hg]
  exact (Equiv.sum_comp f (fun i => (q a i : ℤ) * q b i)).trans
    (Equiv.sum_comp e (fun i => (q a i : ℤ) * q b i)).symm

omit [Fintype σ] in
theorem residual_pos {x y : ι → ℕ} (h : moment x x = moment y y) (hne : x ≠ y) :
    0 < score (residual x y) x := by
  have hs : 0 < ∑ i, (residual x y i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hr : residual x y i ≠ 0 := by unfold residual; omega
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hr⟩
  have he : ∑ i, (residual x y i)^2 = 2 * score (residual x y) x -
      moment x x + moment y y := by
    rw [score,moment,moment,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold residual
    ring
  omega

omit [Fintype σ] in
theorem Coverage.orthogonal (h : Coverage p q) {a b : σ} (e : Equiv.Perm ι)
    (hb : ∀ i, p b i = q b (e i)) :
    score (residual (p a) (q a ∘ e)) (p b) = 0 := by
  have hm := h.moments a b e
  rw [← show p b = q b ∘ e from funext hb] at hm
  simp only [score,residual,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hm

omit [Fintype σ] in
theorem Coverage.witness (h : Coverage p q) (hm : ¬ Matches p q) {a : σ}
    (ha : p a ≠ q a) :
    ∃ e : Equiv.Perm ι, let w := residual (p a) (q a ∘ e)
      0 < score w (p a) ∧ ∀ b, b ≠ a → score w (p b) = 0 := by
  obtain ⟨e,he⟩ := h.removed a ha
  refine ⟨e,residual_pos (h.moments a a e) ?_, fun b hb => h.orthogonal e (he b hb)⟩
  intro heq
  apply hm
  refine ⟨e,fun b i => ?_⟩
  by_cases hb : b = a
  · subst b
    exact congrFun heq i
  · exact he b hb i


omit [Fintype σ] in
private theorem residual_copies {x y : ι → ℕ} {L : ℕ}
    (hx : ∀ i, x i ≤ L) (hy : ∀ i, y i ≤ L) :
    copies (residual x y) ≤ Fintype.card ι * L := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => (residual x y i).natAbs) L
    (by intro i _; unfold residual; have := hx i; have := hy i; omega)
  simpa only [copies,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using h

/-- A finite ceiling for recovery when all rows participate in the
partial comparisons. The bound counts excited levels, excluding ground. -/
theorem Coverage.aligned (h : Coverage p q) {L : ℕ} (hl : ∀ a i, p a i ≤ L)
    (hs : ∀ n, n ≤ Fintype.card ι * L^2 + 1 → Same p q n) : Matches p q := by
  by_contra hm
  apply hm
  refine ⟨Equiv.refl _,fun a i => ?_⟩
  change p a i = q a i
  suffices p a = q a from congrFun this i
  by_contra ha
  obtain ⟨e,hp,he⟩ := h.witness hm ha
  obtain ⟨f,hf,_⟩ := h.pairs a a
  have hl' : ∀ i, (q a ∘ e) i ≤ L := by
    intro j
    simpa only [Function.comp_apply,hf,f.apply_symm_apply] using hl a (f.symm (e j))
  have hb := residual_copies (hl a) hl'
  have hb' := Nat.mul_le_mul_left L hb
  rw [mul_comm L (Fintype.card ι * L),mul_assoc,← sq] at hb'
  apply ha
  exact exposed hl (fun n hn => hs n (hn.trans (Nat.add_le_add_right hb' 1))) hp
    (fun b hba => (he b hba).trans_lt hp)

theorem calibrated (hd : 2 < Fintype.card σ) (h : Marginals p q)
    {L : ℕ} (hl : ∀ a i, p a i ≤ L)
    (hs : ∀ n, n ≤ Fintype.card ι * L^2 + 1 → Same p q n) : Matches p q :=
  (covered hd h).aligned hl hs

/-- The extra label participates in the chart, with no matching
requirement in the partial spectral multisets. -/
def extra (z : ι → ℕ) (p : σ → ι → ℕ) : Option σ → ι → ℕ
  | none => z
  | some a => p a

variable {z z' : ι → ℕ}

private theorem blocked (hs : ∀ n, Same (extra z p) (extra z' q) n)
    {a : σ} (ha : p a ≠ q a) {w : ι → ℤ} (hp : 0 < score w (p a))
    (hm : ∀ b, b ≠ a → score w (p b) ≤ 0) : score w (p a) ≤ score w z := by
  by_contra! hh
  apply ha
  apply unique (a := some a) (w := w) hs hp
  rintro (_|b) h
  · exact hh
  · exact (hm b (fun e => h (congrArg some e))).trans_lt hp

private theorem single_change (h : Coverage p q) (hm : ¬ Matches p q)
    (hs : ∀ n, Same (extra z p) (extra z' q) n)
    {a : σ} (ha : p a ≠ q a) : ∀ b, b ≠ a → p b = q b := by
  intro b hb
  by_contra hne
  obtain ⟨e,hp,he⟩ := h.witness hm ha
  obtain ⟨f,hq,hf⟩ := h.witness hm hne
  let u := residual (p a) (q a ∘ e)
  let v := residual (p b) (q b ∘ f)
  have hz : 0 < score u z := hp.trans_le (blocked hs ha hp (fun c hc => (he c hc).le))
  have hy : 0 < score v z := hq.trans_le (blocked hs hne hq (fun c hc => (hf c hc).le))
  let w := fun i => score v z * u i + (-score u z) * v i
  have comb (x : ι → ℕ) : score w x = score v z * score u x + (-score u z) * score v x :=
    score_combination _ _ _ _ _
  have hw : 0 < score w (p a) := by
    rw [comb,show score v (p a) = 0 from hf a hb.symm,mul_zero,add_zero]
    exact mul_pos hy hp
  have ho (c : σ) (hc : c ≠ a) : score w (p c) ≤ 0 := by
    rw [comb,show score u (p c) = 0 from he c hc,mul_zero,zero_add]
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
    by_cases hcb : c = b
    · rw [hcb]; exact hq.le
    · exact (hf c hcb).ge
  have hez : score w z = 0 := by rw [comb];ring
  exact (hw.trans_le (blocked hs ha hw ho)).ne' hez


/-- Even one untracked spectrum, which can be different in the two
systems, cannot hide a failure of common alignment. -/
theorem Coverage.one_extra (h : Coverage p q)
    (hs : ∀ n, Same (extra z p) (extra z' q) n) : Matches p q := by
  by_contra hm
  apply hm
  refine ⟨Equiv.refl _,fun a i => ?_⟩
  change p a i = q a i
  suffices p a = q a from congrFun this i
  by_contra ha
  have ho := single_change h hm hs ha
  let w := residual (p a) (q a)
  have hc : moment (p a) (p a) = moment (q a) (q a) := h.moments a a (Equiv.refl _)
  have hp : 0 < score w (p a) := residual_pos hc ha
  have hq : 0 < score (-w) (q a) := by
    have hn : -w = residual (q a) (p a) := by
      funext j
      rw [Pi.neg_apply]
      unfold w residual
      omega
    rw [hn]
    exact residual_pos hc.symm (Ne.symm ha)
  have hz (b : σ) (hb : b ≠ a) : score w (p b) = 0 :=
    h.orthogonal (Equiv.refl _) (a := a) (b := b) (congrFun (ho b hb))
  have hy : score w (p a) < score w z := by
    by_contra! hy
    have hle : Leads (extra z p) w (some a) := by
      refine ⟨hp.le,?_⟩
      rintro (_|b)
      · exact hy
      · by_cases hb : b = a
        · rw [hb]
        · exact (hz b hb).trans_le hp.le
    have he : score w (p a) = score w (q a) := (hs _).value hle
    rw [score_neg,← he] at hq
    omega
  have hz' : z = z' := by
    apply unique (w := w) (a := none) hs (hp.trans hy)
    rintro (_|b) hb
    · exact (hb rfl).elim
    · by_cases e : b = a
      · subst b; exact hy
      · exact (hz b e).trans_lt (hp.trans hy)
  have ht (b : σ) (hb : b ≠ a) : score (-w) (q b) ≤ 0 := by
    rw [score_neg,← ho b hb,hz b hb,neg_zero]
  have hh := blocked (fun n => (hs n).symm) (Ne.symm ha) hq ht
  rw [← hz',score_neg w z] at hh
  omega

theorem one_background (hd : 2 < Fintype.card σ) (h : Marginals p q)
    (hs : ∀ n, Same (extra z p) (extra z' q) n) : Matches p q :=
  (covered hd h).one_extra hs

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit.Tomography
