/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ClosedPointDivisorIsoCoefficients
public import Nyll.EtaleCohomology.Classical.EtaleRestrictionObjectCohomology
public import Nyll.EtaleFundamentalGroups.Cohomology.SchemePullback

/-!
# Coherent constant coefficients for actual etale restriction

The canonical constant comparison for the exact restriction functor is compatible with the
actual inverse-image comparison. Its section formula also proves compatibility with arrows
in the original etale site. These are the coefficient identifications needed to apply native
Mayer--Vietoris to the original constant-coefficient cohomological pullbacks.
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

/-- The canonical constant comparison for actual etale restriction. -/
def constantEtaleRestrictionIso
    {U X : Scheme.{u}} (f : U ⟶ X) [Etale f] (A : AddCommGrpCat.{u}) :
    (etaleRestriction f AddCommGrpCat.{u}).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≅
      (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj A :=
  (Sites.constantSheafCompLeftAdjointIso (smallEtaleBaseChange f)
    AddCommGrpCat.{u} terminalIsTerminal
    (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ X.Etale))
    (etaleRestriction f AddCommGrpCat.{u})
    (etaleRestrictionPushforwardAdjunction f AddCommGrpCat.{u})).app A

/-- Restriction and actual inverse image use the same constant coefficients. -/
theorem constantEtaleRestrictionIso_pullback
    {U X : Scheme.{u}} (f : U ⟶ X) [Etale f] (A : AddCommGrpCat.{u}) :
    (etaleAbelianPullbackRestrictionIso f).hom.app
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≫
      (constantEtaleRestrictionIso f A).hom =
        (etaleAbelianPullbackConstantIso f).hom.app A := by
  let a := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} terminalIsTerminal
  let b : constantSheaf U.smallEtaleTopology AddCommGrpCat.{u} ⊣
      etaleAbelianPushforward f ⋙
        (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op (⊤_ X.Etale)) :=
    constantSheafAdj U.smallEtaleTopology AddCommGrpCat.{u}
      (terminalIsTerminal.isTerminalObj (smallEtaleBaseChange f) (⊤_ X.Etale))
  let P := etaleAbelianPullbackPushforwardAdjunction f
  let R : etaleRestriction f AddCommGrpCat.{u} ⊣ etaleAbelianPushforward f :=
    etaleRestrictionPushforwardAdjunction f AddCommGrpCat.{u}
  let e := constantEtaleRestrictionIso f A
  let C := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let D := (constantSheaf U.smallEtaleTopology AddCommGrpCat.{u}).obj A
  have hτ : P.homEquiv C D
      ((P.leftAdjointUniq R).hom.app C ≫ e.hom) = R.homEquiv C D e.hom := by
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  apply ((a.comp P).homEquiv A D).injective
  change (a.comp P).homEquiv A D
      ((P.leftAdjointUniq R).hom.app C ≫ e.hom) =
    (a.comp P).homEquiv A D (((a.comp P).leftAdjointUniq b).hom.app A)
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.comp_homEquiv, Equiv.trans_apply, hτ]
  change (a.comp R).homEquiv A D (((a.comp R).leftAdjointUniq b).hom.app A) = _
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app (a.comp R) b A

/-- The inverse comparison preserves the original constant section. -/
theorem constantEtaleRestrictionIso_inv_section
    {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]
    (A : AddCommGrpCat.{u}) (V : U.Etale) :
    (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj A)).app (op V) ≫
        (constantEtaleRestrictionIso f A).inv.hom.app (op V) =
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).app
        (op ((smallEtaleCompose f).obj V)) := by
  let e := (((sheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u}).mapIso
    (constantEtaleRestrictionIso f A)).app (op V))
  apply (Iso.comp_inv_eq e).mpr
  exact (etaleRestrictionConstantAbelianIso_hom_section f A V).symm

/-- The actual object comparison commutes with both original constant identifications. -/
theorem constantEtaleRestrictionIso_object_inv
    {X : Scheme.{u}} {V W : X.Etale} (g : W ⟶ V) (A : AddCommGrpCat.{u}) :
    (constantEtaleRestrictionIso W.hom A).inv =
      (constantEtaleRestrictionIso g.left A).inv ≫
        (etaleRestriction g.left AddCommGrpCat.{u}).map
          (constantEtaleRestrictionIso V.hom A).inv ≫
        (etaleRestrictionObjectIso g).hom.app
          ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext W.left.smallEtaleTopology _ _
    ((etaleRestriction W.hom AddCommGrpCat.{u}).obj
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A)).property
  apply NatTrans.ext
  funext Z
  obtain ⟨Z⟩ := Z
  change
    (toSheafify W.left.smallEtaleTopology
      ((Functor.const W.left.Etaleᵒᵖ).obj A)).app (op Z) ≫
        (constantEtaleRestrictionIso W.hom A).inv.hom.app (op Z) =
    (toSheafify W.left.smallEtaleTopology
      ((Functor.const W.left.Etaleᵒᵖ).obj A)).app (op Z) ≫
      (constantEtaleRestrictionIso g.left A).inv.hom.app (op Z) ≫
      (constantEtaleRestrictionIso V.hom A).inv.hom.app
        (op ((smallEtaleCompose g.left).obj Z)) ≫
      ((etaleRestrictionObjectIso g).hom.app
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A)).hom.app (op Z)
  let ηW := (toSheafify W.left.smallEtaleTopology
    ((Functor.const W.left.Etaleᵒᵖ).obj A)).app (op Z)
  let ηV := (toSheafify V.left.smallEtaleTopology
    ((Functor.const V.left.Etaleᵒᵖ).obj A)).app (op ((smallEtaleCompose g.left).obj Z))
  let ηXW := (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj A)).app (op ((smallEtaleCompose W.hom).obj Z))
  let ηXV := (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj A)).app
      (op ((smallEtaleCompose V.hom).obj ((smallEtaleCompose g.left).obj Z)))
  let dW := (constantEtaleRestrictionIso W.hom A).inv.hom.app (op Z)
  let dg := (constantEtaleRestrictionIso g.left A).inv.hom.app (op Z)
  let dV := (constantEtaleRestrictionIso V.hom A).inv.hom.app
    (op ((smallEtaleCompose g.left).obj Z))
  let c := ((etaleRestrictionObjectIso g).hom.app
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A)).hom.app (op Z)
  let m := ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A).obj.map
    (etaleRestrictionObjectSiteMap g Z).op
  have hW : ηW ≫ dW = ηXW := constantEtaleRestrictionIso_inv_section W.hom A Z
  have hg : ηW ≫ dg = ηV := constantEtaleRestrictionIso_inv_section g.left A Z
  have hV : ηV ≫ dV = ηXV :=
    constantEtaleRestrictionIso_inv_section V.hom A ((smallEtaleCompose g.left).obj Z)
  have hc : c = m := etaleRestrictionObjectIso_hom_app g _ Z
  have h := (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj A)).naturality (etaleRestrictionObjectSiteMap g Z).op
  change 𝟙 A ≫ ηXW = ηXV ≫ m at h
  have hn : ηXW = ηXV ≫ m := (Category.id_comp ηXW).symm.trans h
  have hV' : ηXV ≫ m = (ηV ≫ dV) ≫ m := congrArg (fun z => z ≫ m) hV.symm
  have hg' : (ηV ≫ dV) ≫ m = ((ηW ≫ dg) ≫ dV) ≫ m :=
    congrArg (fun z => (z ≫ dV) ≫ m) hg.symm
  have ha : ((ηW ≫ dg) ≫ dV) ≫ m = ηW ≫ dg ≫ dV ≫ m :=
    (Category.assoc (ηW ≫ dg) dV m).trans (Category.assoc ηW dg (dV ≫ m))
  have hc' : ηW ≫ dg ≫ dV ≫ m = ηW ≫ dg ≫ dV ≫ c :=
    congrArg (fun z => ηW ≫ dg ≫ dV ≫ z) hc.symm
  change ηW ≫ dW = ηW ≫ dg ≫ dV ≫ c
  exact hW.trans (hn.trans (hV'.trans (hg'.trans (ha.trans hc'))))

end EtaleCohomology
