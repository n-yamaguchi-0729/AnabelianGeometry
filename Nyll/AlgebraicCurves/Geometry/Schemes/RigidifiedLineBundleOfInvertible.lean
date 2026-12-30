/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackRigidifyIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleRigidifyPullbackTensorIso

/-! # Normalization along the marked section

Specialize rigidification for a split morphism to the projection of
a base changed family. The correction for a product is characterized
by its evaluation pairing.
-/

@[expose] public noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra
namespace AlgebraicGeometry

namespace Scheme.Modules

variable {V : Scheme.{u}}

/-- Identify two tensor inverses of the same module. -/
def isoOfTensorIsoUnit (X Y Y' : V.Modules) (i : X ⊗ Y ≅ 𝟙_ _) (i' : X ⊗ Y' ≅ 𝟙_ _) : Y ≅ Y' :=
  (ρ_ Y).symm ≪≫ (tensorLeft Y).mapIso i'.symm ≪≫ (α_ Y X Y').symm ≪≫
    (tensorRight Y').mapIso ((β_ Y X) ≪≫ i) ≪≫ λ_ Y'

/-- Interchange the middle two tensor factors. -/
def tensorTensorTensorComm (W X Y Z : V.Modules) : (W ⊗ X) ⊗ (Y ⊗ Z) ≅ (W ⊗ Y) ⊗ (X ⊗ Z) :=
  ⟨tensorμ W X Y Z, tensorδ W X Y Z, tensorμ_tensorδ W X Y Z, tensorδ_tensorμ W X Y Z⟩

theorem nonempty_dual_tensorUnit_iso (V : Scheme.{u}) :
    Nonempty (tensorDual (𝟙_ V.Modules) ≅ 𝟙_ V.Modules) :=
  ⟨MonoidalClosed.unitIsoSelf _⟩

end Scheme.Modules

namespace RelPicard
variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {T T' : Scheme.{u}}
  {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}

@[reassoc (attr := simp)]
theorem rigSection_snd (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (t : T ⟶ Spec
    (CommRingCat.of R)) :
    rigSection c t ε ≫ pullback.snd c t = 𝟙 T :=
  pullback.lift_snd _ _ _
@[reassoc]
theorem baseChangeSnd_snd (ψ : SchemeHomOver t' t) :
    baseChangeSnd c ψ ≫ pullback.snd c t = pullback.snd c t' ≫ ψ.val :=
  pullback.lift_snd _ _ _


/-- Correction factor for rigidification. -/
abbrev rigCorrection (ε : SchemeHomOver (𝟙 _) c) (t : T ⟶ Spec (CommRingCat.of R))
    (L : (Limits.pullback c t).Modules) :=
  Scheme.Modules.tensorDual ((Scheme.Modules.pullback (rigSection c t ε)).obj L)

/-- Pullback identification used along the rigidifying section. -/
def rigSectionPullbackSndPullbackIso (ε : SchemeHomOver (𝟙 _) c)
    (t : T ⟶ Spec (CommRingCat.of R)) (D : T.Modules) :=
  Scheme.Modules.sectionFactorIso (rigSection_snd ε t) D

namespace RigidifiedLineBundle

/-- Rigidify an invertible module using the chosen section. -/
def ofInvertible (L : (Limits.pullback c t).Modules) (hL : Scheme.Modules.IsInvertible L) :
    RigidifiedLineBundle c ε t :=
  let normalized := hL.rigidify (rigSection_snd ε t)
  ⟨Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t) L, normalized.1, normalized.2⟩

@[simp] theorem ofInvertible_L (L : (Limits.pullback c t).Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    (ofInvertible (ε := ε) L hL).L = Scheme.Modules.rigidify (rigSection c t ε)
      (pullback.snd c t) L := rfl

theorem ofInvertible_L_eq_tensor (L : (Limits.pullback c t).Modules)
    (hL : Scheme.Modules.IsInvertible L) :
    (ofInvertible (ε := ε) L hL).L =
      L ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj (rigCorrection ε t L) :=
  Scheme.Modules.rigidify_def _ _ _

theorem nonempty_ofInvertible_iso_of_iso {L L' : (Limits.pullback c t).Modules} (hL :
    Scheme.Modules.IsInvertible L)
    (hL' : Scheme.Modules.IsInvertible L') (e : L ≅ L') :
    Nonempty ((ofInvertible (ε := ε) L hL).L ≅ (ofInvertible (ε := ε) L' hL').L) := by
  exact ⟨Scheme.Modules.rigidifyMapIso _ _ e⟩

theorem nonempty_ofInvertible_iso_of_rigidified (M : RigidifiedLineBundle c ε t) :
    Nonempty ((ofInvertible (ε := ε) M.L M.isInvertible).L ≅ M.L) := by
  exact Scheme.Modules.nonempty_rigidify_iso_of_nonempty_pullback_iso_unit
    (rigSection c t ε) (pullback.snd c t) M.L M.rigidified

theorem correctionProduct {L L' : (Limits.pullback c t).Modules}
    (hL : Scheme.Modules.IsInvertible L) (hL' : Scheme.Modules.IsInvertible L') :
    Nonempty (rigCorrection ε t (L ⊗ L') ≅ rigCorrection ε t L ⊗ rigCorrection ε t L') := by
  let σ := rigSection c t ε
  obtain ⟨a⟩ := (hL.pullback σ).dual.2
  obtain ⟨b⟩ := (hL'.pullback σ).dual.2
  obtain ⟨ab⟩ := ((hL.tensor hL').pullback σ).dual.2
  exact ⟨Scheme.Modules.isoOfTensorIsoUnit _ _ _ ab
    ((Scheme.Modules.pullbackTensorObjIso σ L L' ⊗ᵢ Iso.refl _) ≪≫
      Scheme.Modules.tensorTensorTensorComm _ _ _ _ ≪≫ (a ⊗ᵢ b) ≪≫ λ_ _)⟩

theorem nonempty_ofInvertible_tensor_iso {L L' : (Limits.pullback c t).Modules} (hL :
    Scheme.Modules.IsInvertible L)
    (hL' : Scheme.Modules.IsInvertible L') :
    Nonempty ((ofInvertible (ε := ε) (L ⊗ L') (hL.tensor hL')).L ≅
      ((ofInvertible (ε := ε) L hL).tensor (ofInvertible (ε := ε) L' hL')).L) := by
  refine (correctionProduct (ε := ε) hL hL').map fun e => ?_
  let q := pullback.snd c t
  exact (tensorLeft (L ⊗ L')).mapIso
    ((Scheme.Modules.pullback q).mapIso e ≪≫ Scheme.Modules.pullbackTensorObjIso q _ _) ≪≫
      Scheme.Modules.tensorTensorTensorComm _ _ _ _

theorem nonempty_ofInvertible_pullbackSnd_tensor_iso {N : T.Modules} (hN :
    Scheme.Modules.IsInvertible N)
    {L : (Limits.pullback c t).Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty ((ofInvertible (ε := ε) ((Scheme.Modules.pullback (pullback.snd c t)).obj N ⊗ L)
      ((hN.pullback _).tensor hL)).L ≅
      (ofInvertible (ε := ε) L hL).L) := by
  exact Scheme.Modules.IsInvertible.nonempty_rigidify_pullback_tensor_iso
    (rigSection_snd ε t) hN hL

theorem nonempty_ofInvertible_pullbackAlong_iso (ψ : SchemeHomOver t' t) {L : (Limits.pullback c
    t).Modules}
    (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (((ofInvertible (ε := ε) L hL).pullbackAlong ψ).L ≅
      (ofInvertible (ε := ε) ((Scheme.Modules.pullback (baseChangeSnd c ψ)).obj L) (hL.pullback
        _)).L) := by
  exact Scheme.Modules.IsInvertible.nonempty_pullback_rigidify_iso ψ.val (baseChangeSnd c ψ)
    (rigSection_baseChangeSnd c ε ψ) (baseChangeSnd_snd ψ) hL

end RigidifiedLineBundle
end RelPicard
end AlgebraicGeometry
