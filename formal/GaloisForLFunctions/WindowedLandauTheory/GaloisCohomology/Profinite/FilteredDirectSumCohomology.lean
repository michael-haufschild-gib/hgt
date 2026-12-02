import Mathlib

/-! Filtered colimits of modules with coordinatewise transition maps
preserve the direct-sum decomposition, including finite support. -/

namespace GroundTheory.ProfCoh

open CategoryTheory Limits
open scoped DirectSum

noncomputable section

variable {J ι : Type} [Preorder J]
  (F : J ⥤ ModuleCat ℤ)
  (A : J → ι → Type) [∀ j i, AddCommGroup (A j i)]
  (B : ι → Type) [∀ i, AddCommGroup (B i)]
  (e : ∀ j : J, F.obj j ≃+ ⨁ i, A j i)
  (tr : ∀ {j k : J}, (j ⟶ k) → ∀ i, A j i →+ A k i)
  (incl : ∀ j i, A j i →+ B i)

variable (hc : ∀ {j k : J} (f : j ⟶ k) (i : ι) (x : F.obj j),
    e k ((F.map f).hom x) i = tr f i (e j x i))
  (hi : ∀ {j k : J} (f : j ⟶ k) (i : ι) (z : A j i), incl k i (tr f i z) = incl j i z)

def filteredDirectSumCocone : Cocone F where
  pt := ModuleCat.of ℤ (⨁ i, B i)
  ι :=
    { app j := by
        let g := (DFinsupp.mapRange.addMonoidHom (incl j)).comp (e j).toAddMonoidHom
        exact ModuleCat.ofHom
          { toFun := g
            map_add' := g.map_add
            map_smul' := fun a x => by
              change g ((F.obj j).isModule.smul a x) = a • g x
              rw [int_smul_eq_zsmul (F.obj j).isModule]
              exact map_zsmul g a x }
      naturality _ _ f := by
        ext x : 2
        apply DFinsupp.ext
        intro i
        change incl _ i (e _ ((F.map f).hom x) i) = incl _ i (e _ x i)
        rw [hc, hi] }

theorem filteredDirectSumCocone_ι_apply (j : J) (x : F.obj j) (i : ι) :
    (show ⨁ k, B k from ((filteredDirectSumCocone F A B e tr incl hc hi).ι.app j).hom x) i =
      incl j i (e j x i) :=
  rfl

variable [IsDirectedOrder J] [Nonempty J]

variable (ht : ∀ {j k l : J} (f : j ⟶ k) (g : k ⟶ l) (i : ι) (x : A j i),
    tr (f ≫ g) i x = tr g i (tr f i x))
  (hs : ∀ i (b : B i), ∃ (j : J) (a : A j i), incl j i a = b)
  (hk : ∀ j i (a : A j i), incl j i a = 0 → ∃ (k : J) (f : j ⟶ k), tr f i a = 0)

def isColimit_filteredDirectSumCocone :
    IsColimit (filteredDirectSumCocone F A B e tr incl hc hi) := by
  classical
  refine isColimitOfReflects (forget (ModuleCat ℤ)) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro z₀
    let z : ⨁ i, B i := z₀
    choose j a ha using fun i : ι => hs i (z i)
    obtain ⟨q, hq⟩ := Finset.exists_le (z.support.image j)
    have hle (i : ι) (hz : i ∈ z.support) : j i ≤ q := hq _ (Finset.mem_image_of_mem _ hz)
    let y : ⨁ i, A q i := DFinsupp.mk z.support
      (fun i => tr (homOfLE (hle i.val i.prop)) i.val (a i.val))
    refine ⟨q, (e q).symm y, ?_⟩
    apply DFinsupp.ext
    intro i
    change z i = incl q i (e q ((e q).symm y) i)
    rw [AddEquiv.apply_symm_apply]
    by_cases h : i ∈ z.support
    · have hy : y i = tr (homOfLE (hle i h)) i (a i) := DFinsupp.mk_of_mem h
      rw [hy, hi, ha]
    · have hy : y i = 0 := DFinsupp.mk_of_notMem h
      rw [hy, map_zero]
      exact DFinsupp.notMem_support_iff.1 h
  · intro j x₀ y₀ hxy
    let x : F.obj j := x₀
    let y : F.obj j := y₀
    let a := e j (x - y)
    have ha (i : ι) : incl j i (a i) = 0 := by
      have h := congrArg (fun z : (⨁ i, B i) => z i) hxy
      change incl j i (e j x i) = incl j i (e j y i) at h
      have ha : a i = e j x i - e j y i :=
        congrArg (fun z : (⨁ i, A j i) => z i) ((e j).map_sub x y)
      rw [ha, map_sub, h, sub_self]
    choose q f hf using fun i => hk j i (a i) (ha i)
    obtain ⟨r, hr⟩ := Finset.exists_le (insert j (a.support.image q))
    let g : j ⟶ r := homOfLE (hr _ (Finset.mem_insert_self _ _))
    refine ⟨r, g, ?_⟩
    change (F.map g).hom x = (F.map g).hom y
    rw [← sub_eq_zero, ← map_sub]
    apply (e r).injective
    rw [map_zero]
    apply DFinsupp.ext
    intro i
    change e r ((F.map g).hom (x - y)) i = 0
    rw [hc]
    by_cases h : i ∈ a.support
    · have hh : q i ≤ r := hr _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
      have hcomp : g = f i ≫ homOfLE hh := Subsingleton.elim _ _
      rw [hcomp, ht, hf, map_zero]
    · rw [show e j (x - y) i = 0 from DFinsupp.notMem_support_iff.1 h, map_zero]

end

end GroundTheory.ProfCoh
