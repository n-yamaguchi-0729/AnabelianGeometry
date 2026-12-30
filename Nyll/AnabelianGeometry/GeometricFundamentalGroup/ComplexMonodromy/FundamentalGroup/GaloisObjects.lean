/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.ProCGroups.FiniteGeneration.QuotientTuples

/-!
# Bounding generators of the automorphism group of a fiber functor

Each open normal quotient is the opposite automorphism group of a
Galois object. Inversion removes the opposite and the finite quotient
criterion yields a single tuple of topological generators.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.FiniteGeneration

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

private theorem exists_generating_tuple_of_equiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {d : ℕ} {s : Finset G} (hs : s.card ≤ d)
    (hgen : Subgroup.closure (s : Set G) = ⊤) :
    ∃ x : Fin d → H, Subgroup.closure (Set.range x) = ⊤ := by
  let i : s → Fin d := Fin.castLE hs ∘ s.equivFin
  have hi : Function.Injective i := (Fin.castLE_injective hs).comp s.equivFin.injective
  let x := Function.extend i (fun a : s => e a.val) (fun _ => 1)
  have hsub : (e.toMonoidHom '' (s : Set G)) ⊆ Set.range x := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨i ⟨a, ha⟩, hi.extend_apply _ _ ⟨a, ha⟩⟩
  refine ⟨x, top_unique ?_⟩
  have h := Subgroup.closure_mono hsub
  rw [← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ e.surjective] at h
  exact h

universe u v w

/-- A uniform generator bound on the automorphism groups of Galois objects
gives the same topological generator bound on the fundamental group.
The fiber functor may take values in any universe. -/
theorem topologicallyGeneratedByAtMost_aut_of_galoisObjects
    {C : Type u} [Category.{v} C] [GaloisCategory C]
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F] {d : ℕ}
    (h : ∀ Y : C, [IsGalois Y] → ∃ t : Finset (Aut Y), t.card ≤ d ∧
      Subgroup.closure (t : Set (Aut Y)) = ⊤) :
    TopologicallyGeneratedByAtMost d (Aut F) := by
  classical
  have hquot (U : OpenNormalSubgroup (Aut F)) :
      ∃ x : Fin d → Aut F ⧸ (U : Subgroup (Aut F)), Subgroup.closure (Set.range x) = ⊤ := by
    obtain ⟨Y, hY, y, hy⟩ := exists_galois_object_point_stabilizer_eq_any_universe F U
    let q := galoisObjectQuotientMonoidHom F (Aut F) Y y
    have hq : q.ker = (U : Subgroup (Aut F)) :=
      (galoisObjectQuotientMonoidHom_ker F (Aut F) Y y).trans hy
    let e := QuotientGroup.quotientKerEquivOfSurjective q
      (galoisObjectQuotientMonoidHom_surjective F (Aut F) Y y)
    let f := (MulEquiv.inv' (Aut Y)).trans
      (e.symm.trans (QuotientGroup.quotientMulEquivOfEq hq))
    obtain ⟨s, hs, hgen⟩ := h Y
    exact exists_generating_tuple_of_equiv f hs hgen
  obtain ⟨x, hx⟩ := (exists_generating_tuple_iff_quotients (G := Aut F) (ι := Fin d)).mpr hquot
  refine ⟨Finset.univ.image x, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hx

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
