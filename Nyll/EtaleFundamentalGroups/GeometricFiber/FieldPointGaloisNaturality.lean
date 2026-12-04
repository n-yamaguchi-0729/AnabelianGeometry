/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldPointArithmeticSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-!
# Pushing an actual field-point Galois comparison

The actual pullback functor pushes a comparison of fibers through a scheme
morphism. The point-map naturality and the original pullback fiber comparison
compute its effect on every original field Galois element. Both specified
morphism triangles enter only as equalities used for the actual transport.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- A comparison of the actual point and the chosen source fiber pushes
through the original scheme morphism. The resulting comparison intertwines
the original point Galois map and the actual fundamental-group map. -/
theorem exists_repointedFieldPointGaloisHom_pushforward
    (E κ L : Type u) [Field E] [Field κ] [Field L]
    [Algebra E κ] [IsSepClosure E κ] [IsSepClosed κ] [IsSepClosed L]
    {S X : Scheme.{u}} [IsIntegral S] [IsIntegral X]
    (r : S ⟶ X) (xS : Spec (.of E) ⟶ S) (xX : Spec (.of E) ⟶ X)
    (hx : xS ≫ r = xX) (z : Spec (.of L) ⟶ S) (y : Spec (.of L) ⟶ X)
    (hz : z ≫ r = y) (s : fiber (ξ E κ ≫ xS) ≅ fiber z) :
    ∃ t : fiber (ξ E κ ≫ xX) ≅ fiber y,
      ∀ σ : Gal(κ/E),
        repointedFieldPointGaloisHom E κ xX y t σ =
          continuousConjAut (eqToIso (congrArg fiber hz))
            (fundamentalGroupHom r z
              (s.conjAut (fieldSourceAbsoluteGaloisHom E κ xS σ))) := by
  let p := ξ E κ ≫ xS
  have hp : p ≫ r = ξ E κ ≫ xX := by
    change (ξ E κ ≫ xS) ≫ r = _
    rw [Category.assoc, hx]
  let ex := eqToIso (congrArg fiber hp)
  let ey := eqToIso (congrArg fiber hz)
  let push : fiber (p ≫ r) ≅ fiber (z ≫ r) :=
    (pullbackFiberIso r p).symm ≪≫
      Functor.isoWhiskerLeft (pullback r) s ≪≫ pullbackFiberIso r z
  let t : fiber (ξ E κ ≫ xX) ≅ fiber y := ex.symm ≪≫ push ≪≫ ey
  refine ⟨t, ?_⟩
  intro σ
  let a := fieldSourceAbsoluteGaloisHom E κ xS σ
  have hclosed : ex.conjAut (fundamentalGroupHom r p a) =
      fieldSourceAbsoluteGaloisHom E κ xX σ := by
    have hnatural := fieldSourceAbsoluteGaloisHom_naturality E E κ r xS xX hp σ
    have hself : σ.restrictScalars E = σ := by
      apply AlgEquiv.ext
      intro c
      rfl
    rw [hself] at hnatural
    exact hnatural
  have hstart : ex.symm.conjAut (fieldSourceAbsoluteGaloisHom E κ xX σ) =
      fundamentalGroupHom r p a := by
    rw [← hclosed]
    exact ex.conjAut.symm_apply_apply _
  change t.conjAut (fieldSourceAbsoluteGaloisHom E κ xX σ) =
    ey.conjAut (fundamentalGroupHom r z (s.conjAut a))
  dsimp only [t]
  rw [Iso.trans_conjAut, Iso.trans_conjAut, hstart]
  exact congrArg ey.conjAut (fundamentalGroupHom_conjAut r p z s a)

end AlgebraicGeometry.FiniteEtale
