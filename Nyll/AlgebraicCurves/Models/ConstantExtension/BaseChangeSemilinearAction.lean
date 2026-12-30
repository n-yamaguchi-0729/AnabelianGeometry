/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.ConstantExtension.SemilinearAutBaseAutEqPointPlaceEqSmul
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

public import Nyll.SchemeTheory.Morphisms.ConstantTwist

/-! # Transporting a coefficient twist to a curve model -/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve NeronModelInfra
open scoped Pointwise

namespace AlgebraicCurve.CurveModel

section

variable {k Ω : Type u} {F : Type v} [Field k] [Field Ω] [Algebra k Ω] [Field F] [Algebra Ω F]
    (M : CurveModel Ω F) {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    (e : M.C ≅ pullback c (specMap k Ω))

/-- The actual coefficient twist transported to the chosen curve model. -/
def coefficientIso (σ : Ω ≃ₐ[k] Ω) : M.C ≅ M.C :=
  e ≪≫ Scheme.constantTwist c σ ≪≫ e.symm

/-- The coefficient action fixes the original curve projection. -/
theorem coefficientIso_fst (σ : Ω ≃ₐ[k] Ω) :
    (M.coefficientIso c e σ).hom ≫ e.hom ≫ pullback.fst c (specMap k Ω) =
      e.hom ≫ pullback.fst c (specMap k Ω) := by
  simp only [coefficientIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    e.inv_hom_id_assoc, Scheme.constantTwist_fst]

variable (he : e.hom ≫ pullback.snd c (specMap k Ω) = M.toBase)

include he in
/-- The base projection is twisted by the specified coefficient automorphism. -/
theorem coefficientIso_base (σ : Ω ≃ₐ[k] Ω) :
    (M.coefficientIso c e σ).hom ≫ M.toBase =
      M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  change (e.hom ≫ (Scheme.constantTwist c σ).hom ≫ e.inv) ≫ M.toBase = _
  rw [Category.assoc, Category.assoc, ← he, e.inv_hom_id_assoc,
    Scheme.constantTwist_snd, ← Category.assoc, he]

end

/-- A coefficient automorphism acts on the actual scalar-extension curve and its
function field. The action fixes the projection to the original curve and retains
the induced formulas on germs and on point valuations. -/
theorem exists_baseChange_semilinear_action
    {K Ω : Type u} {F : Type v} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Field F] [Algebra Ω F] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
    (M : CurveModel Ω F) (e : M.C ≅ pullback c (specMap K Ω))
    (he : e.hom ≫ pullback.snd c (specMap K Ω) = M.toBase)
    (σ : Ω ≃ₐ[K] Ω) :
    ∃ (θ : M.C ≅ M.C) (g : SemilinearAut Ω F),
      θ.hom ≫ e.hom ≫ pullback.fst c (specMap K Ω) =
        e.hom ≫ pullback.fst c (specMap K Ω) ∧
      θ.hom ≫ M.toBase = M.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
      SemilinearAut.baseAut g = σ.toRingEquiv ∧
      (∀ (U : M.C.Opens) [Nonempty (Scheme.Opens.toScheme U)]
        [Nonempty (Scheme.Opens.toScheme (θ.hom ⁻¹ᵁ U))] (t : Γ(M.C, U)),
        g • M.ffEquiv.symm (M.C.germToFunctionField U t) =
          M.ffEquiv.symm (M.C.germToFunctionField (θ.hom ⁻¹ᵁ U) ((θ.hom.app U).hom t))) ∧
      ∀ x y : SchemeHomOver (𝟙 (Spec (.of Ω))) M.toBase,
        y.val ≫ θ.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.val →
          M.pointEquivPlace y = g • M.pointEquivPlace x := by
  let θ := M.coefficientIso c e σ
  have base := M.coefficientIso_base c e he σ
  obtain ⟨g, aut, germ, image⟩ :=
    M.exists_semilinearAut_baseAut_eq_and_pointEquivPlace_eq_smul σ.toRingEquiv θ.hom base
  exact ⟨θ, g, M.coefficientIso_fst c e σ, base, aut, germ, image⟩

end AlgebraicCurve.CurveModel
