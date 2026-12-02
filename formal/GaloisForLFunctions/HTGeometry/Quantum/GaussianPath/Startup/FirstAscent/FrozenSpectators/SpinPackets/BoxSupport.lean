import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinPackets.CentralPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.TripleSignals.DisjointBoxes

/-! # Movable centres in disjoint four-row Gaussian boxes -/

open Finset Real MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
open RepeatedGates.PhysicalBlocks
noncomputable section

/-- Every coefficient in the four rows lies between one and two. -/
def box (ω : PathPauliDisorder) (k : ℕ) :=
  ∀ i : TripleBoxIndex, ω (blockCoordinate (k,i)) ∈ Set.Icc (1:ℝ) 2

open scoped Classical in
def boxes (ω : PathPauliDisorder) (m : ℕ) := (range m).filter (box ω)

theorem box_density : ∃ p>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ m : ℕ in atTop,
    p*m≤((boxes ω m).card:ℝ) := by
  classical
  obtain ⟨hp,hh⟩ := gaussian_disjoint_box_half_mass blockCoordinate blockCoordinate_injective
    (fun _ : TripleBoxIndex => (1:ℝ)) (fun _ => (2:ℝ)) (fun _ => by norm_num)
  refine ⟨_,hp,?_⟩
  filter_upwards [hh] with ω hω
  filter_upwards [hω] with m hm
  have hset : boxes ω m = (range m).filter (fun k => ∀ j : TripleBoxIndex,
      ω (blockCoordinate (k,j))∈Set.Icc (1:ℝ) 2) := by ext k; simp [boxes,box]
  rw [hset]
  exact hm

private theorem near_site {n : ℕ} (l : PathLabel n) {i j : Fin (n+2)}
    (hi : pathIncident i l) (hj : pathIncident j l) :
    i.val≤ j.val+1 ∧ j.val≤ i.val+1 := by
  rcases l with ⟨v,a⟩|⟨e,ab⟩
  · change v=i at hi
    change v=j at hj
    subst i
    subst j
    omega
  · change e.castSucc=i ∨ e.succ=i at hi
    change e.castSucc=j ∨ e.succ=j at hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

private theorem source_row {n : ℕ} (l : PathLabel n) {i : Fin (n+2)} (h : pathIncident i l) :
    (pathPauliSourceCoordinate l).1≤ i.val ∧ i.val≤(pathPauliSourceCoordinate l).1+1 := by
  rcases l with ⟨v,a⟩|⟨e,ab⟩
  · change v=i at h
    change v.val≤ i.val ∧ i.val≤v.val+1
    subst v
    omega
  · change e.castSucc=i ∨ e.succ=i at h
    change e.val≤ i.val ∧ i.val≤e.val+1
    rcases h with rfl|rfl <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

/-- Each untouched box supplies one centre with longitudinal field at
least one. Freezing at most four sites per box insulates these centres
from all active spins, with every incident coefficient bounded by two. -/
theorem packet_of_boxes {n : ℕ} (ω : PathPauliDisorder) (D : Finset (Fin (n+2)))
    (J : Finset ℕ) (hJ : J⊆boxes ω ((n+1)/4) \ (D.image (fun v => v.val/4))) :
    ∃ T F : Finset (Fin (n+2)), T⊆F ∧ D⊆Fᶜ ∧ F.card≤4*J.card ∧
      (∀ l∈T.biUnion pathIncidentLabels, PathWordSupportedIn F l) ∧
      (∀ l∈F.biUnion pathIncidentLabels, |pathPauliDisorderShell ω n l|≤2) ∧
      (J.card:ℝ)≤∑ i∈T, |pathPauliDisorderShell ω n (.inl (i,2))| := by
  classical
  let centre (j : J) : Fin (n+2) := ⟨4*j.val+2,by
    have hj := mem_range.mp (mem_filter.mp (mem_sdiff.mp (hJ j.property)).1).1
    omega⟩
  let T := univ.image centre
  let F := univ.filter (fun i : Fin (n+2) => i.val/4∈J ∧ i.val%4≠0)
  have hf (i : Fin (n+2)) : i∈F ↔ i.val/4∈J ∧ i.val%4≠0 := by simp only [F,mem_filter,mem_univ,true_and]
  have hdiv (j : J) : (centre j).val/4=j.val := by dsimp only [centre]; omega
  have htf : T⊆F := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (hf _).mpr ⟨(hdiv j).symm ▸ j.property,by dsimp only [centre]; omega⟩
  have hfcard : F.card≤4*J.card := by
    have hh := card_le_card_of_injOn (fun i : Fin (n+2) => (i.val/4,i.val%4))
      (t:=J ×ˢ range 4) (s:=F) (fun i hi => mem_product.mpr ⟨((hf i).mp hi).1,mem_range.mpr (Nat.mod_lt _ (by decide))⟩)
      (fun i _ j _ h => Fin.ext (by have h₁ := (Prod.mk.inj h).1; have h₂ := (Prod.mk.inj h).2; omega))
    simpa only [card_product,card_range,Nat.mul_comm J.card] using hh
  have hg (j : ℕ) (hj : j∈J) := (mem_filter.mp (mem_sdiff.mp (hJ hj)).1).2
  have read (l : PathLabel n) (k : ℕ) (hk : k∈J)
      (hrow : (pathPauliSourceCoordinate l).1/4=k) :
      pathPauliDisorderShell ω n l∈Set.Icc (1:ℝ) 2 := by
    let a := pathPauliSourceCoordinate l
    let j : TripleBoxIndex := (⟨a.1%4,Nat.mod_lt _ (by decide)⟩,a.2)
    have he : blockCoordinate (k,j)=a := Prod.ext (by change 4*k+a.1%4=a.1; change a.1/4=k at hrow; omega) rfl
    rw [pathPauliDisorderShell_apply_source]
    change ω a ∈ _
    rw [←he]
    exact hg k hk j
  refine ⟨T,F,htf,?_,hfcard,?_,?_,?_⟩
  · intro i hi
    apply mem_compl.mpr
    intro hin
    exact (mem_sdiff.mp (hJ ((hf i).mp hin).1)).2 (mem_image.mpr ⟨i,hi,rfl⟩)
  · intro l hl i hi
    apply pathWord_none_of_not_incidentSite
    intro hn
    obtain ⟨v,hv,hinc⟩ := mem_biUnion.mp hl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨h₁,h₂⟩ := near_site l hn (mem_filter.mp hinc).2
    change i.val≤4*j.val+2+1 at h₁
    change 4*j.val+2≤ i.val+1 at h₂
    exact hi ((hf i).mpr ⟨(show i.val/4=j.val by omega).symm ▸ j.property,by omega⟩)
  · intro l hl
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hl
    obtain ⟨hj,hmod⟩ := (hf i).mp hi
    obtain ⟨h₁,h₂⟩ := source_row l (mem_filter.mp hh).2
    have hb := read l _ hj (by omega)
    rw [abs_of_nonneg ((by norm_num : (0:ℝ)≤1).trans hb.1)]
    exact hb.2
  · have hinj : Function.Injective centre := fun i j h => Subtype.ext
      ((hdiv i).symm.trans ((congrArg (fun v : Fin (n+2) => v.val/4) h).trans (hdiv j)))
    have hc : T.card=J.card := by simp only [T,card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
    rw [←hc,←show (∑ _i∈T, (1:ℝ))=(T.card:ℝ) by simp]
    apply sum_le_sum
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have hb := read (.inl (centre j,2)) j.val j.property (hdiv j)
    exact hb.1.trans (le_abs_self _)

end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.SpinPackets
