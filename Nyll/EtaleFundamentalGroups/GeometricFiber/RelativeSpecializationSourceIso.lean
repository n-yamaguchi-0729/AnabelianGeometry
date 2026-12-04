/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativePathComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedBaseIsomorphism
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationFunctoriality

/-! # Relative specialization and change of geometric source -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

universe u v

variable {W X S : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ]
  [ConnectedSpace W] (J : W ≅ X) (a : W ⟶ S) (b : X ⟶ S) (h : a = J.hom ≫ b)
  (x : Spec (.of Ω) ⟶ W) (y : Spec (.of Λ) ⟶ S)
  (t : fiber (x ≫ a) ≅ fiber y)

local notation "x'" => x ≫ J.hom
local notation "e" => namedModelPointedGroupEquiv J x (x ≫ J.hom) rfl

/-- The relative path obtained from the chosen source isomorphism. -/
def relativePathOfSourceIso : fiber ((x ≫ J.hom) ≫ b) ≅ fiber y :=
  eqToIso (congrArg fiber ((Category.assoc x J.hom b).trans (congrArg (x ≫ ·) h.symm))) ≪≫ t

local notation "t'" => relativePathOfSourceIso J a b h x y t

/-- The relative homomorphisms on the two geometric presentations commute with the
pointed group comparison associated to the source isomorphism. -/
theorem relativeHom_comp_sourceIso :
    ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
      (fundamentalGroupHom b x')).comp (ContinuousMonoidHom.toContinuousMonoidHom e) =
    (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x) := by
  apply ContinuousMonoidHom.ext
  intro v
  change continuousConjAut t' (fundamentalGroupHom b x' (e v)) =
    continuousConjAut t (fundamentalGroupHom a x v)
  rw [namedModelPointedGroupEquiv_apply]
  exact relativePath_apply_of_factorization a J.hom b h x y t v

/-- A fixed relative abelian lift gives commuting abelian specializations on the
two geometric presentations. -/
theorem relativeAbelianLift_comp_sourceIso
    {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (r : π₁ᵉᵗ(y) →ₜ* A) :
    (TopologicalAbelianization.lift (r.comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t')).comp
        (fundamentalGroupHom b x')))).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr e)) =
    TopologicalAbelianization.lift (r.comp
      ((ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
        (fundamentalGroupHom a x))) := by
  apply TopologicalAbelianization.hom_ext
  intro v
  exact congrArg r (DFunLike.congr_fun (relativeHom_comp_sourceIso J a b h x y t) v)

end AlgebraicGeometry.FiniteEtale
