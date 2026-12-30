/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.EtaleFundamentalGroups.ContinuousActions.RestrictionEssentialImage
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Surjectivity
public import Nyll.EtaleFundamentalGroups.GaloisCategories.TrivialComposite
public import Mathlib.Data.List.TFAE
public import Nyll.ProCGroups.Presentations.Profinite
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberFunctorExactness
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategoryExactSequence

/-!
# Exact sequences of Galois categories

For two composable functors of Galois categories, exactness of the induced
sequence of profinite automorphism groups is equivalent to the two standard
categorical essential-image criteria.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ x₁ x₂ w

noncomputable section

open CategoryTheory Limits
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable {C' : Type v₁} [Category.{v₂} C'] [GaloisCategory C']
variable {C'' : Type x₁} [Category.{x₂} C''] [GaloisCategory C'']
variable {F : C ⥤ FintypeCat.{w}} [FiberFunctor F]
variable {F' : C' ⥤ FintypeCat.{w}} [FiberFunctor F']
variable {F'' : C'' ⥤ FintypeCat.{w}} [FiberFunctor F'']

private theorem essImage_of_res_essImage
    (H : C ⥤ C') (t : H ⋙ F' ≅ F) (X' : C')
    (ha : (ContAction.res FintypeCat (autHomOfCompIso H t)).essImage
      ((functorToContAction F').obj X')) :
    H.essImage X' := by
  let E := functorToContAction F
  let E' := functorToContAction F'
  let R := ContAction.res FintypeCat (autHomOfCompIso H t)
  obtain ⟨Y, ⟨eY⟩⟩ := ha
  let X : C := E.objPreimage Y
  let eX : E.obj X ≅ Y := E.objObjPreimageIso Y
  let s : E'.obj (H.obj X) ≅ R.obj (E.obj X) :=
    (functorToContActionCompIso H t).app X
  let e : E'.obj (H.obj X) ≅ E'.obj X' :=
    s ≪≫ R.mapIso eX ≪≫ eY
  exact
    ⟨X, ⟨(Functor.FullyFaithful.ofFullyFaithful E').preimageIso e⟩⟩

private theorem kernel_fixed_functor_obj
    (H : C ⥤ C') (t : H ⋙ F' ≅ F) (X : C)
    (a : Aut F') (ha : autHomOfCompIso H t a = 1)
    (x : F'.obj (H.obj X)) :
    a • x = x := by
  let s := (functorToContActionCompIso H t).app X
  apply
    (ConcreteCategory.bijective_of_isIso
      (t.app X).hom).injective
  have heq := ConcreteCategory.congr_hom (s.hom.hom.comm a) x
  change (t.app X).hom (a • x) =
    autHomOfCompIso H t a • (t.app X).hom x at heq
  rw [ha, one_smul] at heq
  exact heq

private theorem kernel_fixed_of_epi
    (H : C ⥤ C') (t : H ⋙ F' ≅ F) (X : C) (X' : C')
    (q : H.obj X ⟶ X') [Epi q]
    (a : Aut F') (ha : autHomOfCompIso H t a = 1)
    (y : F'.obj X') :
    a • y = y := by
  obtain ⟨x, hx⟩ := surjective_on_fiber_of_epi F' q y
  calc
    a • y = a • F'.map q x := congrArg (a • ·) hx.symm
    _ = F'.map q (a • x) := mulAction_naturality F' a q x
    _ = F'.map q x :=
      congrArg (F'.map q) (kernel_fixed_functor_obj H t X a ha x)
    _ = y := hx

/-- Under a surjective fundamental-group map, an epimorphic quotient of an
object in the functor image lies in its actual essential image. -/
theorem essImage_of_epi_of_autHom_surjective
    (H : C ⥤ C') (t : H ⋙ F' ≅ F)
    (hs : Function.Surjective (autHomOfCompIso H t))
    (X : C) (X' : C') (q : H.obj X ⟶ X') [Epi q] :
    H.essImage X' := by
  apply essImage_of_res_essImage H t X'
  apply
    (ContAction.essImage_res_iff_ker_le_ker_ρAut
      (autHomOfCompIso H t) hs
      ((functorToContAction F').obj X')).2
  intro a ha
  apply MonoidHom.mem_ker.mpr
  apply Aut.ext
  apply Iso.ext
  apply FintypeCat.hom_ext
  intro y
  change a • y = y
  exact
    kernel_fixed_of_epi H t X X' q a
      (MonoidHom.mem_ker.mp ha) y

/--
The exactness criterion for two composable functors of Galois categories:
exactness of the induced sequence of automorphism groups, the
essential-image characterization, and the epimorphic-cover characterization
are equivalent.
-/
@[stacks 0BS9]
theorem autHomOfCompIso_exact_sequence_tfae
    (H : C ⥤ C') (H' : C' ⥤ C'')
    [PreservesLimitsOfShape (Discrete PEmpty.{1}) H]
    (t : H ⋙ F' ≅ F) (t' : H' ⋙ F'' ≅ F') :
    List.TFAE [
      Function.Surjective (autHomOfCompIso H t) ∧
        (autHomOfCompIso H t).comp
            (autHomOfCompIso H' t') = 1 ∧
        (autHomOfCompIso H t).toMonoidHom.ker =
          ProCGroups.Presentations.Subgroup.closedNormalClosure
            (Set.range (autHomOfCompIso H' t')),
      Nonempty H.FullyFaithful ∧
        ∀ X' : C', H.essImage X' ↔
          ∃ (ι : Type) (_ : Finite ι),
            Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ H'.obj X'),
      Nonempty H.FullyFaithful ∧
        (∀ X : C, ∃ (ι : Type) (_ : Finite ι),
          Nonempty
            ((∐ fun _ : ι => ⊤_ C'') ≅ (H ⋙ H').obj X)) ∧
        ∀ X' : C',
          (∃ (ι : Type) (_ : Finite ι),
            Nonempty ((∐ fun _ : ι => ⊤_ C'') ≅ H'.obj X')) →
          ∃ (X : C) (q : H.obj X ⟶ X'), Epi q] := by
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F) :=
    FiberFunctor.isGaloisCategory_incl F
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F') :=
    FiberFunctor.isGaloisCategory_incl F'
  have : CategoryTheory.IsGaloisCategory (setValuedFiberFunctor F'') :=
    FiberFunctor.isGaloisCategory_incl F''
  let d := galoisFunctorDataOfFiberIso F F' H t
  let d' := galoisFunctorDataOfFiberIso F' F'' H' t'
  have criterion := Stacks.FundamentalGroup.galoisExact_iff_categorical_conditions
    F F' F'' H H' (exactFunctor_of_comp_iso F F' H t) (exactFunctor_of_comp_iso F' F'' H' t')
    t t' d d'
  rw [autHomOfCompIso_eq_data H t d, autHomOfCompIso_eq_data H' t' d']
  simpa only [Stacks.FundamentalGroup.IsExactSequence, comp_eq_one_iff_monoidHom,
    ProCGroups.Presentations.Subgroup.closedNormalClosure, terminal_coproduct_iff_iso]
    using criterion

end CategoryTheory.PreGaloisCategory
