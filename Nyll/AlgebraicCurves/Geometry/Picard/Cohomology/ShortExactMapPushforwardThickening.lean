/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Determinants.DetSuccIsoDetTensor
public import Nyll.SchemeTheory.Modules.ExteriorPower.ExteriorPowerLocal
public import Nyll.SchemeTheory.Modules.Exactness
public import Nyll.SchemeTheory.Modules.Functoriality.LocallyFreePushforwardFinite
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealShortExactThickeningUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealEpiUnitAppTensorInvModulePowShortExact
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition
public import Nyll.SchemeTheory.Modules.OpenImmersionUnit

/-! # Exactness of pushforward along a thickening -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

/-- Intersecting with a neighbourhood of the support changes no sections
of a direct image. -/
private theorem supported_restriction {Y X : Scheme.{u}} (i : Y ⟶ X) (M : Y.Modules)
    (B V : X.Opens) (h : i ⁻¹ᵁ B ≤ i ⁻¹ᵁ V) :
    Function.Bijective (((Scheme.Modules.pushforward i).obj M).presheaf.map
      (homOfLE (inf_le_left : B ⊓ V ≤ B)).op) := by
  have equal : i ⁻¹ᵁ (B ⊓ V) = i ⁻¹ᵁ B := inf_eq_left.mpr h
  change Function.Bijective (M.presheaf.map
    (homOfLE (i.preimage_mono (inf_le_left : B ⊓ V ≤ B))).op)
  have : IsIso (homOfLE (i.preimage_mono (inf_le_left : B ⊓ V ≤ B))) := by
    rw [Subsingleton.elim (homOfLE (i.preimage_mono (inf_le_left : B ⊓ V ≤ B)))
      (eqToHom equal)]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

/-- Epimorphisms between direct images supported on the same section
remain epimorphisms on the base. Only the underlying point sets matter. -/
private theorem epi_over_section {Y Z X T : Scheme.{u}} (π : X ⟶ T) (σ : T ⟶ X)
    (sec : σ ≫ π = 𝟙 T) (i : Y ⟶ X) (j : Z ⟶ X)
    (hi : Set.range i ⊆ Set.range σ) (hj : Set.range j ⊆ Set.range σ)
    (M : Y.Modules) (N : Z.Modules)
    (f : (Scheme.Modules.pushforward i).obj M ⟶ (Scheme.Modules.pushforward j).obj N)
    [Epi f] : Epi ((Scheme.Modules.pushforward π).map f) := by
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective _).mpr
  intro U s t ht
  have retraction (x : T) : π (σ x) = x := by rw [← Scheme.Hom.comp_apply, sec]; rfl
  have mem : σ t ∈ π ⁻¹ᵁ U := show π (σ t) ∈ U by rw [retraction]; exact ht
  obtain ⟨V, v, atMark, m, lift⟩ :=
    (Scheme.Modules.Hom.epi_iff_locallySurjective f).mp inferInstance (π ⁻¹ᵁ U) s (σ t) mem
  let W := σ ⁻¹ᵁ V
  have w : W ≤ U := fun x hx => retraction x ▸ (show π (σ x) ∈ U from v hx)
  let B := π ⁻¹ᵁ W
  have support {D : Scheme.{u}} (d : D ⟶ X) (hd : Set.range d ⊆ Set.range σ) :
      d ⁻¹ᵁ B ≤ d ⁻¹ᵁ V := by
    intro z hz
    change σ (π (d z)) ∈ V at hz
    change d z ∈ V
    obtain ⟨x, e⟩ := hd ⟨z, rfl⟩
    rw [← e, retraction] at hz
    exact e ▸ hz
  let k := homOfLE (inf_le_right : B ⊓ V ≤ V)
  let l := homOfLE (inf_le_left : B ⊓ V ≤ B)
  obtain ⟨n, hn⟩ := (supported_restriction i M B V (support i hi)).surjective
    (((Scheme.Modules.pushforward i).obj M).presheaf.map k.op m)
  refine ⟨W, w, atMark, n, ?_⟩
  let G := (Scheme.Modules.pushforward j).obj N
  change f.app B n = G.presheaf.map (homOfLE (π.preimage_mono w)).op s
  apply (supported_restriction j N B V (support j hj)).injective
  change G.presheaf.map l.op (f.app B n) = _
  have nat (r : B ⊓ V ⟶ B) :
      f.app (B ⊓ V) (((Scheme.Modules.pushforward i).obj M).presheaf.map r.op n) =
        G.presheaf.map r.op (f.app B n) := PresheafOfModules.naturality_apply f.val r.op n
  rw [← nat l, show ((Scheme.Modules.pushforward i).obj M).presheaf.map l.op n = _ from hn]
  exact (PresheafOfModules.naturality_apply f.val k.op m).trans
    ((congrArg (G.presheaf.map k.op) lift).trans
      ((PresheafOfModules.map_comp_apply G.val (homOfLE v).op k.op s).symm.trans
        (PresheafOfModules.map_comp_apply G.val (homOfLE (π.preimage_mono w)).op l.op s)))

theorem shortExact_map_pushforward_thickening
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType t]
    (H : (pullback c t).Modules) (_hH : Scheme.Modules.IsInvertible H) (m : ℕ)
    (S : ShortComplex (pullback c t).Modules) (hS : S.ShortExact)
    (e₂ : S.X₂ ≅ (Scheme.Modules.pushforward ((sectionIdeal c ε t ^ (m + 1)).subschemeι)).obj
        ((Scheme.Modules.pullback ((sectionIdeal c ε t ^ (m + 1)).subschemeι)).obj H))
    (e₃ : S.X₃ ≅ (Scheme.Modules.pushforward (sectionIdeal c ε t).subschemeι).obj
        ((Scheme.Modules.pullback (sectionIdeal c ε t).subschemeι).obj H))
    (_hpin :
      (Scheme.Modules.pullbackPushforwardAdjunction
        ((sectionIdeal c ε t ^ (m + 1)).subschemeι)).unit.app H ≫
        e₂.inv ≫ S.g ≫ e₃.hom
      = (Scheme.Modules.pullbackPushforwardAdjunction (sectionIdeal c ε t).subschemeι).unit.app H) :
    (S.map (Scheme.Modules.pushforward (pullback.snd c t))).ShortExact := by
  let σ := rigSection c t ε
  let π := pullback.snd c t
  have sec : σ ≫ π = 𝟙 T := pullback.lift_snd _ _ _
  have : IsClosedImmersion (σ ≫ π) := by rw [sec]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ π
  have supp : Set.range (sectionIdeal c ε t).subschemeι = Set.range σ := by
    change Set.range σ.ker.subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker,
      σ.isClosedEmbedding.isClosed_range.closure_eq]
  have supp' : Set.range (sectionIdeal c ε t ^ (m+1)).subschemeι = Set.range σ := by
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.support_pow _ _ (Nat.succ_ne_zero m),
      ← Scheme.IdealSheafData.range_subschemeι, supp]
  let F := Scheme.Modules.pushforward π
  have := hS.mono_f
  have := hS.epi_g
  have image := epi_over_section π σ sec _ _ supp'.le supp.le _ _ (e₂.inv ≫ S.g ≫ e₃.hom)
  refine { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
           mono_f := F.map_mono S.f
           epi_g := ?_ }
  change Epi (F.map S.g)
  have fac : F.map S.g = F.map e₂.hom ≫ F.map (e₂.inv ≫ S.g ≫ e₃.hom) ≫ F.map e₃.inv := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [fac]
  infer_instance

end AlgebraicGeometry.RelPicard
