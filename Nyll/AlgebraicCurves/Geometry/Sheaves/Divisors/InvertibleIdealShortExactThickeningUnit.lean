/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealEpiUnitAppTensorInvModulePowShortExact
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealTensorIsoMulModule

/-! # Successive restriction maps on a Cartier thickening -/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

private noncomputable def includeIdeal (I : X.IdealSheafData) (G : X.Modules) :
    G ⊗ I.module ⟶ G := G ◁ I.moduleι ≫ (ρ_ G).hom

private theorem quotientCoordinates (I : X.IdealSheafData) {G K : X.Modules}
    (hG : Modules.IsInvertible G) (a : K ⟶ G) (e : K ≅ G ⊗ I.module)
    (ha : e.hom ≫ includeIdeal I G = a) :
    ∃ b : cokernel a ≅ (Modules.pushforward I.subschemeι).obj
        ((Modules.pullback I.subschemeι).obj G),
      cokernel.π a ≫ b.hom = (Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app G := by
  subst a
  obtain ⟨w, exactness⟩ := I.restriction_exact
    ((Modules.isLocallyFreeOfRank_one_iff_isInvertible G).mpr hG) e
  let q := cokernelIsCokernel (e.hom ≫ includeIdeal I G)
  exact ⟨q.coconePointUniqueUpToIso exactness.gIsCokernel,
    q.comp_coconePointUniqueUpToIso_hom exactness.gIsCokernel WalkingParallelPair.one⟩

private theorem productCoordinates (I J : X.IdealSheafData) (hJ : J.IsInvertible)
    (G : X.Modules) :
    ∃ e : (G ⊗ I.module) ⊗ J.module ≅ G ⊗ (I * J).module,
      e.hom ≫ includeIdeal (I * J) G =
        includeIdeal J (G ⊗ I.module) ≫ includeIdeal I G := by
  obtain ⟨mul, law⟩ := tensor_right_cartier I hJ
  refine ⟨α_ _ _ _ ≪≫ whiskerLeftIso G mul, ?_⟩
  rw [unitors_equal, tensorHom_def', Category.assoc, rightUnitor_naturality] at law
  simp only [Iso.trans_hom, whiskerLeftIso_hom, includeIdeal, Category.assoc]
  rw [← whiskerLeft_comp_assoc, law, rightUnitor_tensor_hom]
  simp only [whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc]

theorem IsInvertible.exists_shortExact_thickening_unit
    {X : Scheme.{u}} {𝓘 : X.IdealSheafData} (h𝓘 : 𝓘.IsInvertible)
    (G : X.Modules) (hG : Scheme.Modules.IsInvertible G) (j : ℕ) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ (Scheme.Modules.pushforward ((𝓘 ^ j).subschemeι)).obj
        ((Scheme.Modules.pullback ((𝓘 ^ j).subschemeι)).obj (G ⊗ 𝓘.module))) ∧
      ∃ (e₂ : S.X₂ ≅ (Scheme.Modules.pushforward ((𝓘 ^ (j + 1)).subschemeι)).obj
          ((Scheme.Modules.pullback ((𝓘 ^ (j + 1)).subschemeι)).obj G))
        (e₃ : S.X₃ ≅ (Scheme.Modules.pushforward 𝓘.subschemeι).obj
          ((Scheme.Modules.pullback 𝓘.subschemeι).obj G)),
        (Scheme.Modules.pullbackPushforwardAdjunction ((𝓘 ^ (j + 1)).subschemeι)).unit.app G ≫
          e₂.inv ≫ S.g ≫ e₃.hom
          = (Scheme.Modules.pullbackPushforwardAdjunction 𝓘.subschemeι).unit.app G := by
  let f := includeIdeal (𝓘 ^ j) (G ⊗ 𝓘.module)
  let g := includeIdeal 𝓘 G
  obtain ⟨first, _⟩ := quotientCoordinates (𝓘 ^ j) (hG.tensor h𝓘.isInvertible_module)
    f (Iso.refl _) (Category.id_comp _)
  obtain ⟨last, endMap⟩ := quotientCoordinates 𝓘 hG g (Iso.refl _) (Category.id_comp _)
  have middle : ∃ e : cokernel (f ≫ g) ≅ (Modules.pushforward (𝓘 ^ (j + 1)).subschemeι).obj
      ((Modules.pullback (𝓘 ^ (j + 1)).subschemeι).obj G), cokernel.π (f ≫ g) ≫ e.hom =
        (Modules.pullbackPushforwardAdjunction (𝓘 ^ (j + 1)).subschemeι).unit.app G := by
    rw [pow_succ']
    obtain ⟨e, eq⟩ := productCoordinates 𝓘 (𝓘 ^ j) (h𝓘.pow j) G
    exact quotientCoordinates _ hG (f ≫ g) e eq
  obtain ⟨mid, midMap⟩ := middle
  have : Mono g := by
    have := 𝓘.mono_whiskerLeft_moduleIota G
      ((Modules.isLocallyFreeOfRank_one_iff_isInvertible G).mpr hG)
    exact mono_comp (G ◁ 𝓘.moduleι) (ρ_ G).hom
  let row := kernelCokernelCompSequence f g
  have ex := kernelCokernelCompSequence_exact f g
  let S := row.sc ex.toIsComplex 3
  have vanish : row.map' 2 3 = 0 := (isZero_kernel_of_mono g).eq_of_src _ _
  have surj : Epi (row.map' 4 5) := inferInstance
  refine ⟨S, ShortComplex.ShortExact.mk' (ex.exact 3) ((ex.exact 2).mono_g vanish) surj,
    ⟨first⟩, mid, last, ?_⟩
  rw [← midMap, Category.assoc, Iso.hom_inv_id_assoc]
  change cokernel.π (f ≫ g) ≫ cokernel.map (f ≫ g) g f (𝟙 _) (by rw [Category.comp_id]) ≫ last.hom =
    _
  rw [← Category.assoc, cokernel.π_desc, Category.id_comp, endMap]

end AlgebraicGeometry.Scheme.IdealSheafData
