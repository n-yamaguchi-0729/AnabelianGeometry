/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.ExteriorPower.Wedge
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Determinants.EpiWhiskerRightWedgeVec
public import Nyll.SchemeTheory.Modules.ExteriorPower.ExteriorPowerLocal
public import Nyll.SchemeTheory.Modules.Invertible.Determinant
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleIsoLocallySurjective
public import Nyll.SchemeTheory.Modules.LocalMorphisms

/-! # Descending the top wedge along the quotient line -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.Limits

private theorem iso_of_tensor_quotient {X : Scheme.{u}} {P D : X.Modules}
    {S : ShortComplex X.Modules} (seq : S.ShortExact)
    (source : IsInvertible (D ⊗ S.X₃)) (target : IsInvertible P)
    (q : D ⊗ S.X₂ ⟶ P) (surj : Epi q) (ann : (D ◁ S.f) ≫ q = 0) :
    Nonempty (P ≅ D ⊗ S.X₃) := by
  have := seq.epi_g
  obtain ⟨f, fac⟩ := CokernelCofork.IsColimit.desc'
    (CokernelCofork.mapIsColimit _ seq.exact.gIsCokernel (tensorLeft D)) q ann
  change (D ◁ S.g) ≫ f = q at fac
  have epi : Epi f := epi_of_epi_fac fac
  have : IsIso f := source.isIso_of_locallySurjective target f
    ((Hom.epi_iff_locallySurjective f).mp epi)
  exact ⟨(asIso f).symm⟩

theorem nonempty_det_succ_iso_det_tensor_of_shortExact
    {X : Scheme.{u}} {n : ℕ} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : IsLocallyFreeOfRank n S.X₁) (h₂ : IsLocallyFreeOfRank (n + 1) S.X₂)
    (h₃ : IsInvertible S.X₃) :
    Nonempty (det (n + 1) S.X₂ ≅ det n S.X₁ ⊗ S.X₃) := by
  refine iso_of_tensor_quotient hS ((isInvertible_det_of_isLocallyFreeOfRank h₁).tensor h₃)
    (isInvertible_det_of_isLocallyFreeOfRank h₂) _
    (epi_whiskerRight_wedgeVec_of_shortExact S hS h₁ h₃) ?_
  have vanish := isZero_exteriorPower_of_isLocallyFreeOfRank h₁ (Nat.lt_succ_self n)
  erw [← Category.assoc, ← MonoidalCategory.tensorHom_def', wedgeVec_naturality,
    vanish.eq_of_tgt (wedgeVec n S.X₁) 0, zero_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules
