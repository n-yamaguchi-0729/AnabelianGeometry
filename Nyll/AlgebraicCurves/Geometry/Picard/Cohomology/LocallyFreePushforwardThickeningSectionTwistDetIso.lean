/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ShortExactMapPushforwardThickening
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
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.DeterminantSectionTwistPullback
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit
import Nyll.SchemeTheory.Modules.Invertible.Field
import StacksFrontier.AlgebraicGeometry.ConormalAffineShape.PullbackIso

/-! # Local freeness and determinants on a thickened section -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

/-- In degree zero every section of the indexing family is empty. -/
private theorem wedge_zero_independent {T : Scheme.{u}} {A B : T.Modules} (f g : A ⟶ B) :
    (Scheme.Modules.sheafifiedExteriorPower T 0).map f =
      (Scheme.Modules.sheafifiedExteriorPower T 0).map g := by
  rw [Scheme.Modules.exteriorPower_map_eq, Scheme.Modules.exteriorPower_map_eq]
  apply congrArg ((Scheme.Modules.sheafify T).map)
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  change exteriorPower.map 0 (PresheafOfModules.ExteriorPower.appₗ (R := T.sheaf.obj) f.val U) =
    exteriorPower.map 0 (PresheafOfModules.ExteriorPower.appₗ (R := T.sheaf.obj) g.val U)
  apply exteriorPower.linearMap_ext
  ext m : 1
  change exteriorPower.map 0 _ (exteriorPower.ιMulti _ 0 m) =
    exteriorPower.map 0 _ (exteriorPower.ιMulti _ 0 m)
  rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
  exact congrArg (exteriorPower.ιMulti _ 0) (funext fun i => Fin.elim0 i)

private theorem trivial_det_zero {T : Scheme.{u}} (A : T.Modules) :
    Nonempty (Scheme.Modules.det 0 A ≅ 𝟙_ T.Modules) := by
  obtain ⟨u⟩ := Scheme.Modules.nonempty_exteriorPower_free_iso_unit T 0
  let F := Scheme.Modules.sheafifiedExteriorPower T 0
  let B : T.Modules := SheafOfModules.free.{u} (R := T.ringCatSheaf) (ULift.{u} (Fin 0))
  let e : F.obj A ≅ F.obj B :=
    ⟨F.map 0, F.map 0,
      by rw [← F.map_comp, wedge_zero_independent _ (𝟙 A), F.map_id],
      by rw [← F.map_comp, wedge_zero_independent _ (𝟙 B), F.map_id]⟩
  exact ⟨e ≪≫ u⟩

/-- Restriction to the image of a section, then projection to the base. -/
private theorem image_restriction {X T : Scheme.{u}} (p : X ⟶ T) [IsSeparated p]
    (s : T ⟶ X) (h : s ≫ p = 𝟙 T) (H : X.Modules) :
    Nonempty ((Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pushforward s.ker.subschemeι).obj
        ((Scheme.Modules.pullback s.ker.subschemeι).obj H)) ≅
          (Scheme.Modules.pullback s).obj H) := by
  have : IsClosedImmersion (s ≫ p) := by rw [h]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s p
  let e := asIso s.toImage
  have eq : s.imageι ≫ p = e.inv := by
    apply (cancel_epi s.toImage).mp
    rw [← Category.assoc, s.toImage_imageι, h]
    exact e.hom_inv_id.symm
  exact ⟨(Scheme.Modules.pushforwardComp s.imageι p).app _ ≪≫
    (Scheme.Modules.pushforwardCongr eq).app _ ≪≫
    (Stacks.Conormal.AffineShape.pullbackIsoPushforwardInv e).symm.app _ ≪≫
    (Scheme.Modules.pullbackComp s.toImage s.imageι).app H ≪≫
    (Scheme.Modules.pullbackCongr s.toImage_imageι).app H⟩

section

variable {k : Type u} [Field k] {C T : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c]
  (ε : SchemeHomOver (𝟙 _) c) (t : T ⟶ Spec (.of k))

omit [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- Both the line of poles and the ideal of the mark come from the ground field. -/
private theorem restrict_from_ground {G : (pullback c (𝟙 _)).Modules} {H : (pullback c t).Modules}
    (line : Scheme.Modules.IsInvertible G)
    (base : Nonempty ((Scheme.Modules.pullback (baseChangeSnd c
      (⟨t, Category.comp_id t⟩ : SchemeHomOver t (𝟙 _)))).obj G ≅ H)) :
    Nonempty ((Scheme.Modules.pullback (rigSection c t ε)).obj H ≅ 𝟙_ T.Modules) := by
  obtain ⟨e⟩ := base
  let ψ : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  obtain ⟨u⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field k _
    (line.pullback (rigSection c (𝟙 _) ε))
  exact ⟨(Scheme.Modules.pullback (rigSection c t ε)).mapIso e.symm ≪≫
    Stacks.Cech.pullbackSquareIso _ _ _ _ (rigSection_baseChangeSnd c ε ψ) G ≪≫
    (Scheme.Modules.pullback t).mapIso u ≪≫ Scheme.Modules.pullbackUnitIso t⟩

private noncomputable abbrev jets (n : ℕ) (M : (pullback c t).Modules) :=
  (Scheme.Modules.pushforward (pullback.snd c t)).obj
    ((Scheme.Modules.pushforward (sectionIdeal c ε t ^ n).subschemeι).obj
      ((Scheme.Modules.pullback (sectionIdeal c ε t ^ n).subschemeι).obj M))

private theorem jet_rank (n : ℕ) {M : (pullback c t).Modules}
  (line : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.IsLocallyFreeOfRank n (jets c ε t n M) := by
  let p := pullback.snd c t
  have : SmoothOfRelativeDimension 1 p :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c t) inferInstance
  let i := (sectionIdeal c ε t ^ n).subschemeι
  obtain ⟨fin, rk, flat, fp⟩ := Scheme.Hom.isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id
    (p := p) (rigSection c t ε) (pullback.lift_snd _ _ _) n
  have : IsFinite (i ≫ p) := fin
  have : Flat (i ≫ p) := flat
  have : LocallyOfFinitePresentation (i ≫ p) := fp
  apply Scheme.Modules.IsLocallyFreeOfRank.of_iso ((Scheme.Modules.pushforwardComp i p).app _).symm
  exact Scheme.Modules.isLocallyFreeOfRank_pushforward_of_isFinite_of_flat_of_locallyTrivialOver
    (i ≫ p) n rk _
    (Scheme.Modules.IsInvertible.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite
      (i ≫ p) (line.pullback i))

private theorem jet_det [LocallyOfFiniteType t] (n : ℕ) (M : (pullback c t).Modules)
    (line : Scheme.Modules.IsInvertible M)
    (pin : Nonempty ((Scheme.Modules.pullback (rigSection c t ε)).obj M ≅ 𝟙_ T.Modules)) :
    Nonempty (Scheme.Modules.det n (jets c ε t n M) ≅ 𝟙_ T.Modules) := by
  induction n generalizing M with
  | zero => exact trivial_det_zero _
  | succ n ih =>
    let I := sectionIdeal c ε t
    have inv := sectionIdeal_line c ε t
    let ψ : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
    have comparison := (sectionPowerComparison c ε (𝟙 _) _ inv (sectionIdeal_comap c ε ψ) 1).1
    rw [pow_one, pow_one] at comparison
    obtain ⟨i⟩ := restrict_from_ground c ε t (sectionIdeal_line c ε (𝟙 _)).isInvertible_module
      comparison
    obtain ⟨m⟩ := pin
    have next := line.tensor inv.isInvertible_module
    obtain ⟨prior⟩ := ih (M ⊗ I.module) next
      ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (m ⊗ᵢ i) ≪≫ λ_ _⟩
    obtain ⟨S, h, ⟨a⟩, b, d, compat⟩ := inv.exists_shortExact_thickening_unit M line n
    have exactS := shortExact_map_pushforward_thickening k c ε t M line n S h b d compat
    let F := Scheme.Modules.pushforward (pullback.snd c t)
    obtain ⟨eval⟩ := image_restriction (pullback.snd c t) (rigSection c t ε)
      (pullback.lift_snd _ _ _) M
    obtain ⟨det⟩ := det_of_presented_sequence _ exactS (F.mapIso a) (F.mapIso b)
      (F.mapIso d ≪≫ eval) (jet_rank c ε t n next) (jet_rank c ε t (n+1) line)
      (line.pullback _)
    exact ⟨det ≪≫ (prior ⊗ᵢ m) ≪≫ λ_ _⟩

end

theorem isLocallyFreeOfRank_pushforward_thickening_sectionTwist_and_nonempty_det_iso
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType t]
    (M : RigidifiedLineBundle c ε t) (r n : ℕ) :
    Scheme.Modules.IsLocallyFreeOfRank n
        ((Scheme.Modules.pushforward (pullback.snd c t)).obj
          ((Scheme.Modules.pushforward ((sectionIdeal c ε t ^ n).subschemeι)).obj
            ((Scheme.Modules.pullback ((sectionIdeal c ε t ^ n).subschemeι)).obj
              (M.L ⊗ sectionTwist c ε t r)))) ∧
      Nonempty (Scheme.Modules.det n
          ((Scheme.Modules.pushforward (pullback.snd c t)).obj
            ((Scheme.Modules.pushforward ((sectionIdeal c ε t ^ n).subschemeι)).obj
              ((Scheme.Modules.pullback ((sectionIdeal c ε t ^ n).subschemeι)).obj
                (M.L ⊗ sectionTwist c ε t r))))
        ≅ 𝟙_ T.Modules) := by
  let ψ : SchemeHomOver t (𝟙 _) := ⟨t, Category.comp_id t⟩
  have source := ((sectionIdeal_line c ε (𝟙 _)).pow r).isInvertible_invModule
  obtain ⟨u⟩ := restrict_from_ground c ε t source (nonempty_pullback_sectionTwist_iso k c ε ψ r)
  obtain ⟨m⟩ := M.rigidified
  have line := M.isInvertible.tensor ((sectionIdeal_line c ε t).pow r).isInvertible_invModule
  exact ⟨jet_rank c ε t n line, jet_det c ε t n _ line
    ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (m ⊗ᵢ u) ≪≫ λ_ _⟩⟩

end AlgebraicGeometry.RelPicard
