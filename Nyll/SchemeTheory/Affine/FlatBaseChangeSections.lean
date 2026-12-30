/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Flat base change on affine sections

The actual maps on sections form a pushout for a qcqs source and a flat
base change. The tensor comparison retains those maps as its scalar owners.
The four section rings retain their canonical bundled ring structures. The
three displayed algebra structures are the only explicit scalar owners; the
tensor product uses its canonical structure. No target is redeclared.
-/


@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
variable [QuasiCompact f] [QuasiSeparated f] [Flat g]
variable {U : S.Opens} {V : T.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
variable (hVU : V ≤ g ⁻¹ᵁ U)

include hU hV in
/-- The section maps in a flat pullback square exhibit a pushout on affine charts. -/
theorem isPushout_affinePullbackSections :
    IsPushout (g.appLE U V hVU) (f.app U) ((pullback.snd f g).app V)
      ((pullback.fst f g).appLE (f ⁻¹ᵁ U) (pullback.snd f g ⁻¹ᵁ V) (by
        rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
        exact Scheme.Hom.preimage_mono _ hVU)) := by
  have meet : pullback.snd f g ⁻¹ᵁ V =
      pullback.fst f g ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ pullback.snd f g ⁻¹ᵁ V := by
    symm
    apply inf_eq_right.mpr
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ hVU
  rw [f.app_eq_appLE, (pullback.snd f g).app_eq_appLE]
  apply IsPushout.flip
  apply (isIso_pushoutSection_iff (IsPullback.of_hasPullback f g) hVU le_rfl meet).mp
  exact isIso_pushoutSection_of_isQuasiSeparated_of_flat_right
    (IsPullback.of_hasPullback f g) hVU le_rfl meet hU hV
    (f.isCompact_preimage hU.isCompact) (f.isQuasiSeparated_preimage hU.isQuasiSeparated)

/-- Flat qcqs base change identifies the actual sections with the tensor product. -/
def affinePullbackSectionsTensorEquiv :
    let : Algebra Γ(S, U) Γ(T, V) := (g.appLE U V hVU).hom.toAlgebra
    let : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    let : Algebra Γ(T, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
      ((pullback.snd f g).app V).hom.toAlgebra
    Γ(T, V) ⊗[Γ(S, U)] Γ(X, f ⁻¹ᵁ U) ≃ₐ[Γ(T, V)]
      Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) := by
  intro hRT hRX hTP
  let e := (CommRingCat.isPushout_tensorProduct Γ(S, U) Γ(T, V) Γ(X, f ⁻¹ᵁ U)).isoPushout ≪≫
    (isPushout_affinePullbackSections f g hU hV hVU).isoPushout.symm
  refine AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv ?_
  intro a
  change (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e.hom) a =
    (pullback.snd f g).app V a
  congr 2
  simp only [e, Iso.trans_hom, Iso.symm_hom, IsPushout.inl_isoPushout_hom_assoc,
    IsPushout.inl_isoPushout_inv]

/-- The tensor comparison agrees with restriction from the source on its right
factor; this fixes the actual map, as opposed to only its isomorphism class. -/
theorem affinePullbackSectionsTensorEquiv_one_tmul :
    let : Algebra Γ(S, U) Γ(T, V) := (g.appLE U V hVU).hom.toAlgebra
    let : Algebra Γ(S, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    let : Algebra Γ(T, V) Γ(pullback f g, pullback.snd f g ⁻¹ᵁ V) :=
      ((pullback.snd f g).app V).hom.toAlgebra
    ∀ x : Γ(X, f ⁻¹ᵁ U),
      affinePullbackSectionsTensorEquiv f g hU hV hVU (1 ⊗ₜ[Γ(S, U)] x) =
        (pullback.fst f g).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
          exact Scheme.Hom.preimage_mono _ hVU) x := by
  intro hRT hRX hTP x
  change (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫
    ((CommRingCat.isPushout_tensorProduct Γ(S, U) Γ(T, V) Γ(X, f ⁻¹ᵁ U)).isoPushout ≪≫
      (isPushout_affinePullbackSections f g hU hV hVU).isoPushout.symm).hom) x = _
  congr 2
  simp only [Iso.trans_hom, Iso.symm_hom, IsPushout.inr_isoPushout_hom_assoc,
    IsPushout.inr_isoPushout_inv]

end AlgebraicGeometry
