import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.StableTateFiltration

/-! Vanishing Tate groups for the graded quotients imply vanishing for the complete filtered module. -/

namespace GroundTheory.LocalField

open Finset Filter

section Complete

variable {V : Type*} [CommGroup V]

theorem filtrationComplete_pi {ι : Type*} [Fintype ι] {F : ℕ → Subgroup V}
    (hc : FiltrationComplete F) :
    FiltrationComplete fun n => Subgroup.pi Set.univ fun _ : ι => F n := by
  intro x hx
  have hxi : ∀ i, FiltrationCauchy F fun k => x k i := by
    intro i N
    obtain ⟨M, hM⟩ := hx N
    exact ⟨M, fun m hm n hn => (Subgroup.mem_pi _).mp (hM m hm n hn) i (Set.mem_univ i)⟩
  choose y hy using fun i => hc _ (hxi i)
  refine ⟨y, fun N => ?_⟩
  choose M hM using fun i => hy i N
  refine ⟨Finset.univ.sup M, fun n hn => (Subgroup.mem_pi _).mpr fun i _ => ?_⟩
  exact hM i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)

variable {G : Type*} [Group G] [Fintype G] [MulDistribMulAction G V]

theorem subsingleton_tateZero_of_complete (S : StableFiltration G V) (h0 : S.F 0 = ⊤)
    (hc : FiltrationComplete S.F) (hs : FiltrationSeparated S.F)
    (hgr : ∀ n, Subsingleton (TateZero G (S.gr n))) : Subsingleton (TateZero G V) := by
  rw [subsingleton_tateZero_iff]
  intro x hx
  let f : V →* invariants G V := (tateNorm G V).codRestrict _ tateNorm_mem_invariants
  let E : ℕ → Subgroup (invariants G V) := fun n => (S.F n).subgroupOf (invariants G V)
  have key := map_eq_of_graded_surjective (F := S.F) (E := E) S.antitone
    (fun a b hab y hy => Subgroup.mem_subgroupOf.mpr (S.antitone hab (Subgroup.mem_subgroupOf.mp hy)))
    hc (fun y hy => Subtype.ext (hs _ fun n => Subgroup.mem_subgroupOf.mp (hy n))) f tendsto_id 0
    (fun n _ y hy => Subgroup.mem_subgroupOf.mpr (S.tateNorm_mem hy))
    (fun n _ h hh => by
      have hh' : (h : V) ∈ S.F n := Subgroup.mem_subgroupOf.mp hh
      obtain ⟨y, hy, hhy⟩ := (S.subsingleton_tateZero_gr_iff n).mp (hgr n) h hh' fun g => by
        rw [h.2 g, div_self']
        exact Subgroup.one_mem _
      exact ⟨y, hy, Subgroup.mem_subgroupOf.mpr hhy⟩)
  have hx0 : (⟨x, (mem_invariants G V).mpr hx⟩ : invariants G V) ∈ (S.F 0).map f := by
    rw [key]
    change _ ∈ E 0
    rw [Subgroup.mem_subgroupOf, h0]
    exact Subgroup.mem_top _
  obtain ⟨y, -, hy⟩ := hx0
  exact ⟨y, congrArg Subtype.val hy⟩

theorem subsingleton_tateNegOne_of_complete (S : StableFiltration G V) (h0 : S.F 0 = ⊤)
    (hc : FiltrationComplete S.F) (hs : FiltrationSeparated S.F)
    (hgr : ∀ n, Subsingleton (TateNegOne G (S.gr n))) : Subsingleton (TateNegOne G V) := by
  rw [subsingleton_tateNegOne_iff, augmentation_eq_range]
  intro x hx
  let f : (G → V) →* (tateNorm G V).ker := (augMap G V).codRestrict _ tateNorm_augMap
  let P : ℕ → Subgroup (G → V) := fun n => Subgroup.pi Set.univ fun _ : G => S.F n
  let E : ℕ → Subgroup (tateNorm G V).ker := fun n => (S.F n).subgroupOf (tateNorm G V).ker
  have key := map_eq_of_graded_surjective (F := P) (E := E)
    (fun a b hab m hm => (Subgroup.mem_pi _).mpr fun g _ =>
      S.antitone hab ((Subgroup.mem_pi _).mp hm g (Set.mem_univ g)))
    (fun a b hab y hy => Subgroup.mem_subgroupOf.mpr (S.antitone hab (Subgroup.mem_subgroupOf.mp hy)))
    (filtrationComplete_pi hc)
    (fun y hy => Subtype.ext (hs _ fun n => Subgroup.mem_subgroupOf.mp (hy n))) f tendsto_id 0
    (fun n _ m hm => Subgroup.mem_subgroupOf.mpr
      (S.augMap_mem fun g => (Subgroup.mem_pi _).mp hm g (Set.mem_univ g)))
    (fun n _ h hh => by
      have hh' : (h : V) ∈ S.F n := Subgroup.mem_subgroupOf.mp hh
      have hN : tateNorm G V h ∈ S.F (n + 1) := by
        rw [h.2]
        exact Subgroup.one_mem _
      obtain ⟨m, hm, hhm⟩ := (S.subsingleton_tateNegOne_gr_iff n).mp (hgr n) h hh' hN
      exact ⟨m, (Subgroup.mem_pi _).mpr fun g _ => hm g, Subgroup.mem_subgroupOf.mpr hhm⟩)
  have hx0 : (⟨x, MonoidHom.mem_ker.mpr hx⟩ : (tateNorm G V).ker) ∈ (P 0).map f := by
    rw [key]
    change _ ∈ E 0
    rw [Subgroup.mem_subgroupOf, h0]
    exact Subgroup.mem_top _
  obtain ⟨m, -, hm⟩ := hx0
  exact ⟨m, congrArg Subtype.val hm⟩

theorem subsingleton_tate_of_complete (S : StableFiltration G V) (h0 : S.F 0 = ⊤)
    (hc : FiltrationComplete S.F) (hs : FiltrationSeparated S.F)
    (hgr0 : ∀ n, Subsingleton (TateZero G (S.gr n)))
    (hgr1 : ∀ n, Subsingleton (TateNegOne G (S.gr n))) :
    Subsingleton (TateZero G V) ∧ Subsingleton (TateNegOne G V) :=
  ⟨subsingleton_tateZero_of_complete S h0 hc hs hgr0,
    subsingleton_tateNegOne_of_complete S h0 hc hs hgr1⟩

end Complete

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.subsingleton_tate_of_complete
