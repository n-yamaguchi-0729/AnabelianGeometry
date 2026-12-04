/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ConstantEtaleRestrictionCoherence
public import Nyll.EtaleCohomology.Classical.EtaleTwoOpenCohomologyGluing

/-!
# Gluing original constant-coefficient cohomology classes

The canonical constant restriction comparisons identify native objectwise cohomology with
original scheme cohomology, compatibly with all original pullback maps. Native
Mayer--Vietoris then glues compatible classes.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology

/-- Forward coherence of the original constant comparisons. -/
theorem constantEtaleRestrictionIso_object
    {X : Scheme.{u}} {V W : X.Etale} (g : W ⟶ V) (A : AddCommGrpCat.{u}) :
    (etaleRestrictionObjectIso g).hom.app
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) ≫
      (constantEtaleRestrictionIso W.hom A).hom =
    (etaleRestriction g.left AddCommGrpCat.{u}).map
        (constantEtaleRestrictionIso V.hom A).hom ≫
      (constantEtaleRestrictionIso g.left A).hom := by
  let R := etaleRestriction g.left AddCommGrpCat.{u}
  let eV := constantEtaleRestrictionIso V.hom A
  let eW := constantEtaleRestrictionIso W.hom A
  let eg := constantEtaleRestrictionIso g.left A
  let c := (etaleRestrictionObjectIso g).hom.app
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A)
  have hi : eW.inv = eg.inv ≫ R.map eV.inv ≫ c :=
    constantEtaleRestrictionIso_object_inv g A
  have hcancel : R.map eV.inv ≫ R.map eV.hom = 𝟙 _ :=
    (R.map_comp eV.inv eV.hom).symm.trans
      ((congrArg R.map eV.inv_hom_id).trans (R.map_id _))
  have hright : (eg.inv ≫ R.map eV.inv) ≫ (R.map eV.hom ≫ eg.hom) = 𝟙 _ :=
    (Category.assoc eg.inv (R.map eV.inv) (R.map eV.hom ≫ eg.hom)).trans
      ((congrArg (fun z => eg.inv ≫ z)
        (Category.assoc (R.map eV.inv) (R.map eV.hom) eg.hom).symm).trans
        ((congrArg (fun z => eg.inv ≫ (z ≫ eg.hom)) hcancel).trans
          ((congrArg (fun z => eg.inv ≫ z) (Category.id_comp eg.hom)).trans eg.inv_hom_id)))
  apply (cancel_epi (eg.inv ≫ R.map eV.inv)).mp
  change (eg.inv ≫ R.map eV.inv) ≫ (c ≫ eW.hom) =
    (eg.inv ≫ R.map eV.inv) ≫ (R.map eV.hom ≫ eg.hom)
  calc
    _ = (eg.inv ≫ R.map eV.inv ≫ c) ≫ eW.hom :=
      (Category.assoc (eg.inv ≫ R.map eV.inv) c eW.hom).symm.trans
        (congrArg (fun z => z ≫ eW.hom) (Category.assoc eg.inv (R.map eV.inv) c))
    _ = eW.inv ≫ eW.hom := congrArg (fun z => z ≫ eW.hom) hi.symm
    _ = 𝟙 _ := eW.inv_hom_id
    _ = _ := hright.symm

/-- Actual scheme pullback equals restriction with its actual constant comparison. -/
theorem constantCohomologyPullback_restriction
    {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]
    (A : AddCommGrpCat.{u}) (n : ℕ)
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n) :
    constantCohomologyPullback f A n a =
      Sheaf.H.map (constantEtaleRestrictionIso f A).hom n
        (etaleAbelianRestrictionCohomologyPullback f
          ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n a) := by
  change Sheaf.H.map ((etaleAbelianPullbackConstantIso f).hom.app A) n
      (etaleAbelianCohomologyPullbackMap f _ n a) =
    Sheaf.H.map (constantEtaleRestrictionIso f A).hom n
      (Sheaf.H.map ((etaleAbelianPullbackRestrictionIso f).hom.app _) n
        (etaleAbelianCohomologyPullbackMap f _ n a))
  rw [← Sheaf.H.map_comp_apply, constantEtaleRestrictionIso_pullback]

/-- Native cohomology at an etale object, with the original constant coefficients. -/
def constantEtaleObjectCohomologyEquiv
    {X : Scheme.{u}} (V : X.Etale) (A : AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H'.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n V ≃+
      Sheaf.H.{u} ((constantSheaf V.left.smallEtaleTopology AddCommGrpCat.{u}).obj A) n :=
  (etaleCohomologyPresheafRestrictionEquiv V _ n).trans
    (((Sheaf.functorH V.left.smallEtaleTopology n).mapIso
      (constantEtaleRestrictionIso V.hom A)).addCommGroupIsoToAddEquiv)

/-- Object restrictions are exactly the original scheme pullbacks, even for classes
which do not extend to the base. -/
theorem constantEtaleObjectCohomologyEquiv_restriction
    {X : Scheme.{u}} {V W : X.Etale} (g : W ⟶ V) (A : AddCommGrpCat.{u}) (n : ℕ)
    (a : Sheaf.H'.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n V) :
    constantEtaleObjectCohomologyEquiv W A n
      ((((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A).cohomologyPresheaf n).map
        g.op a) =
      constantCohomologyPullback g.left A n (constantEtaleObjectCohomologyEquiv V A n a) := by
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let RV := (etaleRestriction V.hom AddCommGrpCat.{u}).obj F
  let R := etaleRestriction g.left AddCommGrpCat.{u}
  let eV := constantEtaleRestrictionIso V.hom A
  let eW := constantEtaleRestrictionIso W.hom A
  let eg := constantEtaleRestrictionIso g.left A
  let c := (etaleRestrictionObjectIso g).hom.app F
  let r := etaleCohomologyPresheafRestrictionEquiv V F n a
  let s := etaleAbelianRestrictionCohomologyPullback g.left RV n r
  have h₀ := congrArg (Sheaf.H.map eW.hom n)
    (etaleCohomologyPresheafRestrictionEquiv_object_restriction g F n a)
  have h₁ : Sheaf.H.map (c ≫ eW.hom) n s =
      Sheaf.H.map (R.map eV.hom ≫ eg.hom) n s :=
    congrArg (fun k => Sheaf.H.map k n s) (constantEtaleRestrictionIso_object g A)
  have h₂ := congrArg (Sheaf.H.map eg.hom n)
    (etaleAbelianRestrictionCohomologyPullback_naturality g.left eV.hom n r).symm
  exact h₀.trans
    ((Sheaf.H.map_comp_apply c eW.hom s).symm.trans
      (h₁.trans ((Sheaf.H.map_comp_apply (R.map eV.hom) eg.hom s).trans
        (h₂.trans (constantCohomologyPullback_restriction g.left A n
          (Sheaf.H.map eV.hom n r)).symm))))

/-- Terminal restriction retains the original constant-coefficient pullback. -/
theorem constantEtaleObjectCohomologyEquiv_terminal_restriction
    {X : Scheme.{u}} {V T : X.Etale} (hT : IsTerminal T) (i : V ⟶ T)
    (A : AddCommGrpCat.{u}) (n : ℕ)
    (a : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n) :
    constantEtaleObjectCohomologyEquiv V A n
      ((((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A).cohomologyPresheaf n).map
        i.op (sheafCohomologyTerminalEquiv X.smallEtaleTopology hT _ n a)) =
      constantCohomologyPullback V.hom A n a := by
  exact (congrArg (Sheaf.H.map (constantEtaleRestrictionIso V.hom A).hom n)
    (etaleCohomologyPresheafRestrictionEquiv_terminal_restriction V hT i
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n a)).trans
        (constantCohomologyPullback_restriction V.hom A n a).symm

/-- Compatible original constant-coefficient classes on two etale monomorphisms
covering a terminal object glue to an original global class. -/
theorem exists_constantCohomology_twoMono_gluing
    {X : Scheme.{u}} {U V T : X.Etale} (hT : IsTerminal T)
    (f : U ⟶ T) (g : V ⟶ T) [Mono f] [Mono g] [HasPullback f g]
    (hc : ∀ w : T.left, (∃ u, f.left u = w) ∨ (∃ v, g.left v = w))
    (A : AddCommGrpCat.{u}) (n : ℕ)
    (a : Sheaf.H.{u} ((constantSheaf U.left.smallEtaleTopology AddCommGrpCat.{u}).obj A) n)
    (b : Sheaf.H.{u} ((constantSheaf V.left.smallEtaleTopology AddCommGrpCat.{u}).obj A) n)
    (hab : constantCohomologyPullback (pullback.fst f g).left A n a =
      constantCohomologyPullback (pullback.snd f g).left A n b) :
    ∃ c : Sheaf.H.{u} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) n,
      constantCohomologyPullback U.hom A n c = a ∧
        constantCohomologyPullback V.hom A n c = b := by
  let F := (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A
  let a' := (constantEtaleObjectCohomologyEquiv U A n).symm a
  let b' := (constantEtaleObjectCohomologyEquiv V A n).symm b
  have hab' : (F.cohomologyPresheaf n).map (pullback.fst f g).op a' =
      (F.cohomologyPresheaf n).map (pullback.snd f g).op b' := by
    apply (constantEtaleObjectCohomologyEquiv (pullback f g) A n).injective
    rw [constantEtaleObjectCohomologyEquiv_restriction,
      constantEtaleObjectCohomologyEquiv_restriction]
    simpa only [a', b', AddEquiv.apply_symm_apply] using hab
  obtain ⟨c', hca, hcb⟩ := exists_etale_cohomology_gluing f g hc F n a' b' hab'
  let c := (sheafCohomologyTerminalEquiv X.smallEtaleTopology hT F n).symm c'
  refine ⟨c, ?_, ?_⟩
  · rw [← constantEtaleObjectCohomologyEquiv_terminal_restriction hT f]
    change constantEtaleObjectCohomologyEquiv U A n
      ((F.cohomologyPresheaf n).map f.op
        ((sheafCohomologyTerminalEquiv X.smallEtaleTopology hT F n) c)) = a
    rw [AddEquiv.apply_symm_apply, hca]
    exact AddEquiv.apply_symm_apply _ a
  · rw [← constantEtaleObjectCohomologyEquiv_terminal_restriction hT g]
    change constantEtaleObjectCohomologyEquiv V A n
      ((F.cohomologyPresheaf n).map g.op
        ((sheafCohomologyTerminalEquiv X.smallEtaleTopology hT F n) c)) = b
    rw [AddEquiv.apply_symm_apply, hcb]
    exact AddEquiv.apply_symm_apply _ b

end EtaleCohomology
