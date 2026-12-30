/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal

/-! # Monoidal pullback via finite intersections

A product cone of opens is a finite intersection. The same argument
works for every finite cardinality, including the empty family.
Sheafification descends the presheaf comparison using the Stacks
tensor stability of local equivalences.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

private theorem productLift {n : ℕ} {K : Discrete (Fin n) ⥤ Y.Opens}
    {c : Cone K} (hc : IsLimit c) (s : Cone (K ⋙ Opens.map f.base)) :
    s.pt ≤ f ⁻¹ᵁ c.pt := by
  let U (j : Fin n) := K.obj ⟨j⟩
  let sections : Cone K :=
    { pt := ⨅ j, U j
      π := Discrete.natTrans fun j => homOfLE (iInf_le U j.as) }
  apply le_trans _ (f.preimage_mono (leOfHom (hc.lift sections)))
  intro x hx
  change f x ∈ (((⨅ j, U j) : Y.Opens) : Set Y)
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr fun j => (leOfHom (s.π.app ⟨j⟩)) hx

instance preservesFiniteProducts_opensMap : PreservesFiniteProducts (Opens.map f.base) where
  preserves _ :=
    { preservesLimit {_} := ⟨fun {_} hc => ⟨
        { lift := fun s => homOfLE (productLift f hc s)
          fac := fun _ _ => Subsingleton.elim _ _
          uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩ }

instance preservesBinaryProducts_opensMap :
    PreservesLimitsOfShape (Discrete WalkingPair) (Opens.map f.base) := inferInstance

instance preservesTerminal_opensMap :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (Opens.map f.base) := inferInstance

/-- Pullback of module presheaves along the underlying map of sites. -/
abbrev pullback₀ : Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  PresheafOfModules.PullbackMonoidal.pb (Opens.map f.base) (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

instance pullback₀_monoidal : (pullback₀ f).Monoidal :=
  PresheafOfModules.PullbackMonoidal.pullback_monoidal (Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c

local instance : (PresheafOfModules.pushforward.{u}
    (F := Opens.map f.base) f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (Opens.map f.base)
    (R := X.sheaf.obj) (S := Y.sheaf.obj) f.c).isRightAdjoint

variable (Y) in
instance sheafify_isLocalization' : (Modules.sheafify Y).IsLocalization
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj) :=
  inferInstanceAs ((SheafOfModules.sheafifyFunctor Y.sheaf.obj
    Y.ringCatSheaf.property).IsLocalization
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj))

instance sheafifyPullback_lifting : Localization.Lifting (Modules.sheafify Y)
    (SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj)
    (pullback₀ f ⋙ Modules.sheafify X) (Modules.pullback f) :=
  ⟨SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom⟩

/-- Descend the strong monoidal structure through the localization on the target. -/
instance pullback_monoidal : (Modules.pullback f).Monoidal := by
  let W := SheafOfModules.presheafW (Opens.grothendieckTopology Y) Y.sheaf.obj
  have idMem : W.ContainsIdentities :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (Y.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  have stable : W.IsMonoidal := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology Y) Y.sheaf.obj Y.ringCatSheaf.property
  exact Localization.Monoidal.functorMonoidalOfComp (Modules.sheafify Y)
    W (Modules.pullback f) (pullback₀ f ⋙ Modules.sheafify X)

/-- Pullback commutes with the tensor product of two modules. -/
def pullbackTensorObjIso (L M : Y.Modules) :
    (Modules.pullback f).obj (L ⊗ M) ≅ (Modules.pullback f).obj L ⊗ (Modules.pullback f).obj M :=
  Iso.symm (Functor.Monoidal.μIso (Modules.pullback f) L M)

/-- Pullback preserves the tensor unit. -/
def pullbackTensorUnitObjIso : (Modules.pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  Iso.symm (Functor.Monoidal.εIso (Modules.pullback f))

end AlgebraicGeometry.Scheme.Modules

end
