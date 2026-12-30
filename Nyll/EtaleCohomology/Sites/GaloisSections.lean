/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.SelfProduct
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.SchemeTheory.FiniteEtale.Forget.FiniteLimits
public import Nyll.SchemeTheory.FiniteEtale.Forget.FiniteCoproducts
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.Thickening
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleSeparated

/-!
# Actual Galois descent of small-etale sheaf sections

A section on a finite etale Galois cover descends exactly when it is fixed
by its deck transformations. The proof uses actual sheaf descent and the
proved decomposition of the cover's self-product into deck graphs.
No Galois/etale cohomology comparison is assumed.
-/

@[expose] public section

noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory Limits Opposite
open CategoryTheory.PreGaloisCategory

namespace EtaleCohomology

/-- Any terminal representative of the small étale site has an
isomorphic structure map to the original scheme. -/
theorem etaleTerminal_hom_isIso (X : Scheme.{u}) {T : X.Etale}
    (hT : IsTerminal T) : IsIso T.hom := by
  let L := Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X
  let e : T ≅ Scheme.Etale.mk (𝟙 X) := hT.uniqueUpToIso
    (MorphismProperty.Over.mkIdTerminal
      (show MorphismProperty Scheme.{u} from @Etale) X)
  let e' : T.left ≅ X := L.mapIso e
  have hw : e'.hom ≫ 𝟙 X = T.hom :=
    MorphismProperty.Over.w
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤) e.hom
  have he : e'.hom = T.hom := (Category.comp_id e'.hom).symm.trans hw
  rw [← he]
  infer_instance

/-- The actual pullback of two finite étale objects over any terminal
representative remains finite over the original scheme. -/
theorem etaleTerminalPullback_finite (X : Scheme.{u}) {T U V : X.Etale}
    (hT : IsTerminal T) (f : U ⟶ T) (g : V ⟶ T)
    [IsFinite U.hom] [IsFinite V.hom] : IsFinite (pullback f g).hom := by
  let L := Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X
  have : IsIso T.hom := etaleTerminal_hom_isIso X hT
  have hg : g.left ≫ T.hom = V.hom :=
    MorphismProperty.Over.w
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤) g
  have : IsFinite (g.left ≫ T.hom) := by
    rw [hg]
    infer_instance
  have : IsFinite g.left := IsFinite.of_comp g.left T.hom
  have hp : IsPullback (pullback.fst f g).left (pullback.snd f g).left
      f.left g.left := (IsPullback.of_hasPullback f g).map L
  have : IsFinite (pullback.fst f g).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) hp.flip inferInstance
  have hfst : (pullback.fst f g).left ≫ U.hom = (pullback f g).hom :=
    MorphismProperty.Over.w
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤) (pullback.fst f g)
  rw [← hfst]
  infer_instance

/-- The canonical inclusion of finite etale objects into the small etale site. -/
abbrev finiteEtaleInclusion (X : Scheme.{u}) : FiniteEtale X ⥤ X.Etale :=
  (FiniteEtale.equivStacks X).functor ⋙ AlgebraicGeometry.finiteEtaleToEtale X

instance finiteEtaleInclusion_full (Z : Scheme.{u}) :
    (finiteEtaleInclusion Z).Full :=
  ((FiniteEtale.equivStacks Z).fullyFaithfulFunctor.comp
    (AlgebraicGeometry.finiteEtaleToEtaleFullyFaithful Z)).full

instance finiteEtaleInclusion_faithful (Z : Scheme.{u}) :
    (finiteEtaleInclusion Z).Faithful :=
  ((FiniteEtale.equivStacks Z).fullyFaithfulFunctor.comp
    (AlgebraicGeometry.finiteEtaleToEtaleFullyFaithful Z)).faithful

instance finiteEtaleInclusion_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (finiteEtaleInclusion X) := by
  constructor
  intro J _ _
  have : PreservesLimitsOfShape J
      (finiteEtaleInclusion X ⋙ Scheme.Etale.forget X) := by
    change PreservesLimitsOfShape J (FiniteEtale.forget X)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (finiteEtaleInclusion X) (Scheme.Etale.forget X)

/-- The actual structure map of a finite etale object to the base site object. -/
abbrev finiteEtaleCoverBaseMap (X : Scheme.{u}) (Y : FiniteEtale X) :
    (finiteEtaleInclusion X).obj Y ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk Y.hom (Category.comp_id Y.hom)

/-- Express a surjective cover of the small étale site as a singleton presieve. -/
theorem singleton_mem_smallEtaleTopology_of_surjective {X : Scheme.{u}} {U V : X.Etale}
    (g : U ⟶ V) (hg : Function.Surjective g.left.base) :
    Sieve.generate (Presieve.singleton g) ∈ X.smallEtaleTopology V := by
  simpa only [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
    Stacks.EtaleCohomology.ofArrows_mem_smallEtaleTopology_of_surjective g hg

/-- A section pulled back from the base is fixed by every actual deck transformation. -/
theorem finiteEtaleSheaf_restrict_invariant
    (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology (Type u))
    (Y : FiniteEtale X) (t : F.obj.obj (op (Scheme.Etale.mk (𝟙 X))))
    (σ : Aut Y) :
    F.obj.map ((finiteEtaleInclusion X).map σ.asIso.hom).op
      (F.obj.map (finiteEtaleCoverBaseMap X Y).op t) =
        F.obj.map (finiteEtaleCoverBaseMap X Y).op t := by
  have h : (finiteEtaleInclusion X).map σ.asIso.hom ≫ finiteEtaleCoverBaseMap X Y =
      finiteEtaleCoverBaseMap X Y := by
    apply MorphismProperty.Over.Hom.ext
    exact σ.asIso.hom.w
  rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, h]

/-- Sections on the actual finite coproduct are determined by their
restrictions to its summands. Covering is proved on the underlying schemes. -/
theorem finiteEtale_sheaf_coproduct_sections_ext
    (X : Scheme.{u}) (F : Sheaf X.smallEtaleTopology (Type u))
    {ι : Type v} [Finite ι] (A : ι → FiniteEtale X)
    (s t : F.obj.obj (op ((finiteEtaleInclusion X).obj (∐ A))))
    (h : ∀ i, F.obj.map ((finiteEtaleInclusion X).map (Sigma.ι A i)).op s =
      F.obj.map ((finiteEtaleInclusion X).map (Sigma.ι A i)).op t) : s = t := by
  let I : FiniteEtale X ⥤ X.Etale := finiteEtaleInclusion X
  let T : FiniteEtale X ⥤ Type u :=
    FiniteEtale.forget X ⋙ Over.forget X ⋙ Scheme.forgetToTop ⋙ forget TopCat
  let j : ∀ i, I.obj (A i) ⟶ I.obj (∐ A) := fun i => I.map (Sigma.ι A i)
  have hcover : Sieve.ofArrows (fun i => I.obj (A i)) j ∈
      X.smallEtaleTopology (I.obj (∐ A)) := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff j).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, a, ha⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfHasCoproductOfPreservesColimit T A) x
    exact Set.mem_iUnion.mpr ⟨i.as, a, ha⟩
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSeparated _ hcover).ext
  intro V g hg
  obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff (fun i => I.obj (A i)) j g).mp hg
  rw [op_comp, F.obj.map_comp]
  exact congrArg (F.obj.map k.op) (h i)

/-- Every deck-invariant section on an actual finite etale Galois cover
descends uniquely to the base in the actual small etale sheaf. -/
theorem existsUnique_section_of_galois_invariant
    (X : Scheme.{u}) [ConnectedSpace X]
    (F : Sheaf X.smallEtaleTopology (Type u))
    (Y : FiniteEtale X) [IsGalois Y]
    (s : F.obj.obj (op ((finiteEtaleInclusion X).obj Y)))
    (hs : ∀ σ : Aut Y,
      F.obj.map ((finiteEtaleInclusion X).map σ.asIso.hom).op s = s) :
    ∃! t : F.obj.obj (op (Scheme.Etale.mk (𝟙 X))),
      F.obj.map (finiteEtaleCoverBaseMap X Y).op t = s := by
  let I : FiniteEtale X ⥤ X.Etale := finiteEtaleInclusion X
  have hcompat : F.obj.map (I.map (prod.fst : Y ⨯ Y ⟶ Y)).op s =
      F.obj.map (I.map (prod.snd : Y ⨯ Y ⟶ Y)).op s := by
    apply (F.obj.mapIso (I.mapIso (galoisSelfProductIso Y)).op).toEquiv.injective
    apply finiteEtale_sheaf_coproduct_sections_ext X F (fun _ : Aut Y => Y)
    intro σ
    have hl : Sigma.ι (fun _ : Aut Y => Y) σ ≫
        (galoisSelfProductIso Y).hom ≫ prod.fst = 𝟙 Y := by
      rw [← Category.assoc, galoisSelfProductIso_ι, prod.lift_fst]
    have hr : Sigma.ι (fun _ : Aut Y => Y) σ ≫
        (galoisSelfProductIso Y).hom ≫ prod.snd = σ.asIso.hom := by
      rw [← Category.assoc, galoisSelfProductIso_ι, prod.lift_snd]
    change F.obj.map (I.map (Sigma.ι (fun _ : Aut Y => Y) σ)).op
        (F.obj.map (I.map (galoisSelfProductIso Y).hom).op
          (F.obj.map (I.map prod.fst).op s)) =
      F.obj.map (I.map (Sigma.ι (fun _ : Aut Y => Y) σ)).op
        (F.obj.map (I.map (galoisSelfProductIso Y).hom).op
          (F.obj.map (I.map prod.snd).op s))
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      hl, hr]
    rw [I.map_id, op_id, F.obj.map_id]
    exact (hs σ).symm
  have : ConnectedSpace Y.left := FiniteEtale.connectedSpace_left_of_isConnected Y
  have : Surjective Y.hom :=
    IsFiniteEtale.surjective (show Y.left ⟶ X from Y.hom)
  have hF : Presieve.IsSheafFor F.obj
      (Presieve.singleton (finiteEtaleCoverBaseMap X Y)) :=
    (Presieve.isSheafFor_iff_generate _).mpr
      ((isSheaf_iff_isSheaf_of_type _ _).mp F.property _
        (singleton_mem_smallEtaleTopology_of_surjective
          (finiteEtaleCoverBaseMap X Y) Y.hom.surjective))
  apply (Presieve.isSheafFor_singleton.mp hF) s
  intro Z p q _hpq
  let hlim := isLimitOfHasBinaryProductOfPreservesLimit I Y Y
  let l : Z ⟶ I.obj (Y ⨯ Y) := hlim.lift (BinaryFan.mk p q)
  have hp : l ≫ I.map prod.fst = p := hlim.fac (BinaryFan.mk p q) ⟨.left⟩
  have hq : l ≫ I.map prod.snd = q := hlim.fac (BinaryFan.mk p q) ⟨.right⟩
  calc
    F.obj.map p.op s = F.obj.map l.op (F.obj.map (I.map prod.fst).op s) := by
      rw [← hp, op_comp, F.obj.map_comp]
      rfl
    _ = F.obj.map l.op (F.obj.map (I.map prod.snd).op s) := congrArg _ hcompat
    _ = F.obj.map q.op s := by
      rw [← hq, op_comp, F.obj.map_comp]
      rfl

end EtaleCohomology
