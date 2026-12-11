import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.Depth.ExtremeClock.Endpoints

/-! # Least enclosing width in an extremal energy clock cell -/
open Set Finset
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.ExtremeClock
noncomputable section
variable {I : Type*} [Fintype I]

def slope (θ : I→ℝ) (p : I×I) := θ p.1-θ p.2

def intercept (θ : I→ℝ) (n : ℤ) (p : I×I) :=
  residual (n*θ p.2)-residual (n*θ p.1)

/-- Least common width for two rising gap constraints. -/
def pairWidth (θ : I→ℝ) (n : ℤ) (x : (I×I)×(I×I)) : ℝ :=
  |intercept θ n x.1*slope θ x.2-intercept θ n x.2*slope θ x.1| /
    (slope θ x.1+slope θ x.2)

private theorem rising_product {θ : I→ℝ} (h : (rising θ).Nonempty) :
    ((rising θ) ×ˢ (rising θ)).Nonempty := by
  obtain ⟨p,hp⟩ := h
  exact ⟨(p,p),mem_product.mpr ⟨hp,hp⟩⟩

/-- Largest of the two-pair least widths over all rising energy pairs. -/
def cellDepth (θ : I→ℝ) (h : (rising θ).Nonempty) (n : ℤ) : ℝ :=
  ((rising θ) ×ˢ (rising θ)).sup' (rising_product h) (pairWidth θ n)

private theorem slope_pos {θ : I→ℝ} {p : I×I} (hp : p∈rising θ) : 0<slope θ p :=
  sub_pos.mpr (mem_filter.mp hp).2

private theorem cross {a b g k r : ℝ} (hg : 0<g) (hk : 0<k) :
    (a-r)/g≤(b+r)/k ↔ a*k-b*g≤r*(g+k) := by
  rw [div_le_div_iff₀ hg hk]
  constructor <;> intro h <;> linarith only [h]

/-- A width is attainable precisely when all rising pairs have compatible
offset intervals. The dual obstruction is an explicit maximum of determinants. -/
theorem offsets_nonempty_iff_depth (θ : I→ℝ) (h : (rising θ).Nonempty) (n : ℤ)
    {r : ℝ} (hr : 0≤r) : (offsets θ n r).Nonempty ↔ cellDepth θ h n≤r := by
  rw [offsets_eq_Icc θ h n hr,Set.nonempty_Icc]
  let a := intercept θ n
  let g := slope θ
  let lo := fun p => (a p-r)/g p
  let hi := fun p => (a p+r)/g p
  change (rising θ).sup' h lo≤(rising θ).inf' h hi ↔ _
  constructor
  · intro hfit
    have bound (p q) (hp : p∈rising θ) (hq : q∈rising θ) :
        a p*g q-a q*g p≤r*(g p+g q) :=
      (cross (slope_pos hp) (slope_pos hq)).mp ((le_sup' lo hp).trans (hfit.trans (inf'_le hi hq)))
    apply sup'_le
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    apply (div_le_iff₀ (add_pos (slope_pos hp) (slope_pos hq))).mpr
    apply abs_le.mpr
    exact ⟨by linarith only [bound q p hq hp],bound p q hp hq⟩
  · intro hd
    apply sup'_le
    intro p hp
    apply le_inf'
    intro q hq
    have hmem : (p,q)∈(rising θ) ×ˢ (rising θ) := mem_product.mpr ⟨hp,hq⟩
    have hb := (le_sup' (pairWidth θ n) hmem).trans hd
    have hc := (div_le_iff₀ (add_pos (slope_pos hp) (slope_pos hq))).mp hb
    exact (cross (slope_pos hp) (slope_pos hq)).mpr ((le_abs_self _).trans hc)

theorem cellDepth_nonneg (θ : I→ℝ) (h : (rising θ).Nonempty) (n : ℤ) :
    0≤cellDepth θ h n := by
  obtain ⟨p,hp⟩ := h
  have hmem : (p,p)∈(rising θ) ×ˢ (rising θ) := mem_product.mpr ⟨hp,hp⟩
  have hval : 0≤pairWidth θ n (p,p) :=
    div_nonneg (abs_nonneg _) (add_pos (slope_pos hp) (slope_pos hp)).le
  exact hval.trans (le_sup' (pairWidth θ n) hmem)

private theorem meeting {a b g k r z : ℝ} (hg : 0<g) (hk : 0<k)
    (hd : (a*k-b*g)/(g+k)=r) (hl : (a-r)/g≤z) (hu : z≤(b+r)/k) :
    z=(a+b)/(g+k) := by
  have he := (div_le_div_iff₀ hk hg).2 (by
    have h := (eq_div_iff (add_pos hg hk).ne').mp hd.symm
    linarith only [h] : (b+r)*g≤(a-r)*k)
  have hz := le_antisymm (hu.trans he) hl
  have h₁ := (eq_div_iff hg.ne').mp hz
  have h₂ := (eq_div_iff hk.ne').mp (le_antisymm hu (he.trans hl))
  apply (eq_div_iff (add_pos hg hk).ne').mpr
  linarith only [h₁,h₂]

/-- Every maximizing pair of constraints gives the same unique optimal
offset, the weighted meeting point of the two opposing interval ends. -/
theorem depth_offsets_singleton (θ : I→ℝ) (h : (rising θ).Nonempty) (n : ℤ)
    {p q : I×I} (hp : p∈rising θ) (hq : q∈rising θ)
    (he : pairWidth θ n (p,q)=cellDepth θ h n) :
    offsets θ n (cellDepth θ h n)={(intercept θ n p+intercept θ n q)/(slope θ p+slope θ q)} := by
  let r := cellDepth θ h n
  let a := intercept θ n
  let g := slope θ
  have hr := cellDepth_nonneg θ h n
  have point (z : ℝ) (hz : z∈offsets θ n r) : z=(a p+a q)/(g p+g q) := by
    rw [offsets_eq_Icc θ h n hr] at hz
    have bounds (x : I×I) (hx : x∈rising θ) :
        (a x-r)/g x≤z ∧ z≤(a x+r)/g x :=
      ⟨(le_sup' (fun x => (a x-r)/g x) hx).trans hz.1,
        hz.2.trans (inf'_le (fun x => (a x+r)/g x) hx)⟩
    change |a p*g q-a q*g p|/(g p+g q)=r at he
    rcases le_total 0 (a p*g q-a q*g p) with hs|hs
    · rw [abs_of_nonneg hs] at he
      exact meeting (slope_pos hp) (slope_pos hq) he (bounds p hp).1 (bounds q hq).2
    · rw [abs_of_nonpos hs,neg_sub,add_comm (g p)] at he
      rw [add_comm (a p),add_comm (g p)]
      exact meeting (slope_pos hq) (slope_pos hp) he (bounds q hq).1 (bounds p hp).2
  obtain ⟨z,hz⟩ := (offsets_nonempty_iff_depth θ h n hr).mpr le_rfl
  ext u
  exact ⟨fun hu => point u hu,fun hu => (show z=u from (point z hz).trans (mem_singleton_iff.mp hu).symm) ▸ hz⟩

#print axioms offsets_nonempty_iff_depth
#print axioms depth_offsets_singleton
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.ExtremeClock
