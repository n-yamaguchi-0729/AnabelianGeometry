/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison

/-! # Values and the residue prime of an affine chart -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

universe u v

/-- A value on an affine chart can be read off from its basic open:
the difference from the proposed constant must fail to be a unit. -/
theorem AlgebraicCurve.CurveModel.hasValue_placeOfPoint_iff_sub_algebraMap_mem
    {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] (M : CurveModel K L)
    {B : Type u} [CommRing B] [Algebra K B] (G : Spec (CommRingCat.of B) ⟶ M.C) [IsOpenImmersion G]
    (hG : G ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    [hImage : Nonempty (G ''ᵁ ⊤ : M.C.Opens)]
    (z : ↥(Spec (CommRingCat.of B))) (hz : G.base z ∈ closedPoints M.C)
    (f : B) (a : K) :
    (M.placeOfPoint ⟨G.base z, hz⟩).HasValue
      (M.ffEquiv.symm (M.C.germToFunctionField (G ''ᵁ ⊤) (h := hImage)
        ((G.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)))) a ↔
      f - algebraMap K B a ∈ z.asIdeal := by
  classical
  let x : closedPoints M.C := ⟨G.base z, hz⟩
  let U := G ''ᵁ ⊤
  have mem : G.base z ∈ U := ⟨z, trivial, rfl⟩
  let sec : B →+* Γ(M.C, U) :=
    (G.appIso ⊤).inv.hom.comp (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  let j := (M.C.presheaf.germ U (G.base z) mem).hom.comp sec
  let e := M.stalkValuationEquiv x
  have read (b : B) : (e (j b) : L) = M.ffEquiv.symm (M.C.germToFunctionField U (sec b)) := by
    rw [show e = M.stalkValuationEquiv x from rfl, M.stalkValuationEquiv_coe]
    exact congrArg M.ffEquiv.symm (M.C.algebraMap_germ_eq_germToFunctionField mem (sec b))
  have constant : (e (j (algebraMap K B a)) : L) = algebraMap K L a := by
    apply M.ffEquiv.injective
    rw [read, RingEquiv.apply_symm_apply, M.ffEquiv_algebraMap]
    let c := CommRingCat.ofHom (algebraMap K B)
    have comp : c ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ (G.appIso ⊤).inv =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ M.toBase.appTop ≫
          M.C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
      erw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, ← hG, Scheme.Hom.comp_appTop,
        Category.assoc, Category.assoc, G.app_appIso_inv]
      rfl
    have coeff := ConcreteCategory.congr_hom comp a
    change sec (algebraMap K B a) =
      M.C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (M.toBase.affineCoefficients a) at coeff
    rw [coeff]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  let b := f - algebraMap K B a
  have vanishes : (M.placeOfPoint x).VanishesAt (e (j b) : L) ↔ ¬ IsUnit (j b) := by
    have iffMem : (M.placeOfPoint x).VanishesAt (e (j b) : L) ↔
        e (j b) ∈ IsLocalRing.maximalIdeal _ :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨(e (j b)).property, h⟩⟩
    rw [iffMem, IsLocalRing.mem_maximalIdeal]
    exact not_congr (isUnit_map_iff e _)
  have units : IsUnit (j b) ↔ b ∉ z.asIdeal := by
    change IsUnit (M.C.presheaf.germ U (G.base z) mem
      ((G.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b))) ↔ _
    rw [← Scheme.mem_basicOpen, ← Scheme.image_basicOpen, basicOpen_eq_of_affine]
    constructor
    · rintro ⟨w, hw, eq⟩
      exact (PrimeSpectrum.mem_basicOpen b z).mp (G.isOpenEmbedding.injective eq ▸ hw)
    · exact fun h => ⟨z, (PrimeSpectrum.mem_basicOpen b z).mpr h, rfl⟩
  rw [Place.hasValue_iff_vanishesAt_sub]
  change (M.placeOfPoint x).VanishesAt
    (M.ffEquiv.symm (M.C.germToFunctionField U (sec f)) - algebraMap K L a) ↔ _
  have diff : (e (j b) : L) = (e (j f) : L) - (e (j (algebraMap K B a)) : L) := by
    unfold b
    rw [map_sub, map_sub]
    rfl
  rw [← read, ← constant, ← diff, vanishes, units, not_not]

theorem AlgebraicCurve.CurveModel.hasValue_placeOfPoint_of_sub_algebraMap_mem
    {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] (M : CurveModel K L)
    {B : Type u} [CommRing B] [Algebra K B] (G : Spec (CommRingCat.of B) ⟶ M.C) [IsOpenImmersion G]
    (hG : G ≫ M.toBase = Spec.map (CommRingCat.ofHom (algebraMap K B)))
    [hImage : Nonempty (G ''ᵁ ⊤ : M.C.Opens)]
    (z : ↥(Spec (CommRingCat.of B))) (hz : G.base z ∈ closedPoints M.C)
    (f : B) (a : K) (hfa : f - algebraMap K B a ∈ z.asIdeal) :
    (M.placeOfPoint ⟨G.base z, hz⟩).HasValue
      (M.ffEquiv.symm (M.C.germToFunctionField (G ''ᵁ ⊤) (h := hImage)
        ((G.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of B)).inv f)))) a :=
  (M.hasValue_placeOfPoint_iff_sub_algebraMap_mem G hG z hz f a).mpr hfa
