module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GeometricGaloisDescent
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-!
# The descended isomorphism has the same geometric base change

The finite descent square determines both projections of the geometric map.
It identifies the reconstructed map with the direct base change of the
descended isomorphism as actual scheme morphisms.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- An isomorphism with the specified descent square has the actual recovered
geometric isomorphism as its direct base change. -/
theorem constantCoverIsoScalarExtension_eq_coefficientBaseChangeSchemeIso
    (k L κ : Type) [Field k] [Field L] [Field κ]
    [Algebra k L] [Algebra L κ] [Algebra k κ] [IsScalarTower k L κ]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (IL : pullback (specMap k L) f ≅ pullback (specMap k L) g)
    (hIL : IL.hom ≫ pullback.fst (specMap k L) g = pullback.fst (specMap k L) f)
    (J : X ≅ Y) (hJ : J.hom ≫ g = f)
    (hComp : pullback.snd (specMap k L) f ≫ J.hom = IL.hom ≫ pullback.snd (specMap k L) g) :
    constantCoverIsoScalarExtension k L κ f g IL hIL =
      coefficientBaseChangeSchemeIso (specMap k κ) f g J hJ := by
  let Iκ := constantCoverIsoScalarExtension k L κ f g IL hIL
  let Jκ := coefficientBaseChangeSchemeIso (specMap k κ) f g J hJ
  let Rf := constantCoverRestriction k L κ f
  let Rg := constantCoverRestriction k L κ g
  let sf := pullback.snd (specMap k L) f
  let sg := pullback.snd (specMap k L) g
  let tf := pullback.snd (specMap k κ) f
  let tg := pullback.snd (specMap k κ) g
  have hf : Rf ≫ sf = tf := pullback.lift_snd _ _ _
  have hg : Rg ≫ sg = tg := pullback.lift_snd _ _ _
  have hR : Iκ.hom ≫ Rg = Rf ≫ IL.hom :=
    constantCoverIsoScalarExtension_hom_restriction k L κ f g IL hIL
  apply Iso.ext
  apply pullback.hom_ext
  · exact (constantCoverIsoScalarExtension_hom_base k L κ f g IL hIL).trans
      (coefficientBaseChangeSchemeIso_fst (specMap k κ) f g J hJ).symm
  · change Iκ.hom ≫ tg = Jκ.hom ≫ tg
    calc
      Iκ.hom ≫ tg = (Iκ.hom ≫ Rg) ≫ sg :=
        (congrArg (Iκ.hom ≫ ·) hg.symm).trans (Category.assoc Iκ.hom Rg sg).symm
      _ = (Rf ≫ IL.hom) ≫ sg := congrArg (· ≫ sg) hR
      _ = Rf ≫ sf ≫ J.hom :=
        (Category.assoc Rf IL.hom sg).trans (congrArg (Rf ≫ ·) hComp.symm)
      _ = tf ≫ J.hom := (Category.assoc Rf sf J.hom).symm.trans (congrArg (· ≫ J.hom) hf)
      _ = Jκ.hom ≫ tg := (coefficientBaseChangeSchemeIso_snd (specMap k κ) f g J hJ).symm

/-- Transfer a chart square of the recovered geometric map to the direct
geometric base change of its descended isomorphism. -/
theorem coefficientBaseChangeSchemeIso_chart_of_finite_reconstruction
    (k L κ : Type) [Field k] [Field L] [Field κ]
    [Algebra k L] [Algebra L κ] [Algebra k κ] [IsScalarTower k L κ]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (IL : pullback (specMap k L) f ≅ pullback (specMap k L) g)
    (hIL : IL.hom ≫ pullback.fst (specMap k L) g = pullback.fst (specMap k L) f)
    (J : X ≅ Y) (hJ : J.hom ≫ g = f)
    (hComp : pullback.snd (specMap k L) f ≫ J.hom = IL.hom ≫ pullback.snd (specMap k L) g)
    {S T : Scheme} (j₁ : pullback (specMap k κ) f ⟶ S)
    (j₂ : pullback (specMap k κ) g ⟶ T) (F : S ⟶ T)
    (hChart : (constantCoverIsoScalarExtension k L κ f g IL hIL).hom ≫ j₂ = j₁ ≫ F) :
    (coefficientBaseChangeSchemeIso (specMap k κ) f g J hJ).hom ≫ j₂ = j₁ ≫ F := by
  have hSame := constantCoverIsoScalarExtension_eq_coefficientBaseChangeSchemeIso
    k L κ f g IL hIL J hJ hComp
  exact (congrArg (fun R => R.hom ≫ j₂) hSame.symm).trans hChart

end AnabelianGeometry.ArithmeticIsomorphisms
