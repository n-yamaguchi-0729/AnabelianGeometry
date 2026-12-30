/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison

/-! # Functoriality of abelianized fundamental groups for unrelated base points -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y Z : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
    {Ω Ω' Ω'' : Type u} [Field Ω] [Field Ω'] [Field Ω'']
    [IsSepClosed Ω] [IsSepClosed Ω'] [IsSepClosed Ω'']
    (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (y : Spec (.of Ω') ⟶ Y)

local notation "Ab" => TopologicalAbelianization.mk

omit [ConnectedSpace X] in
/-- A pointed map computes the canonical map on abelianizations. -/
theorem abelianFundamentalGroupHom_pointed (w : Spec (.of Ω) ⟶ Y) (e : x ≫ f = w)
    (a : π₁ᵉᵗ(x)) :
    abelianFundamentalGroupHom x f w (Ab _ a) =
      Ab _ (pointedFundamentalGroupHom f x w e a) := by
  subst w
  exact abelianFundamentalGroupHom_mk x f (x ≫ f) (Iso.refl _) a

/-- The identity morphism acts as the identity. -/
theorem abelianFundamentalGroupHom_id :
    abelianFundamentalGroupHom x (𝟙 X) x =
      ContinuousMonoidHom.id (TopologicalAbelianization π₁ᵉᵗ(x)) := by
  apply TopologicalAbelianization.hom_ext
  intro a
  rw [abelianFundamentalGroupHom_pointed x _ x (Category.comp_id x),
    pointedFundamentalGroupHom_id]
  rfl

omit [ConnectedSpace X] in
/-- The intermediate base point in a composite can be chosen arbitrarily. -/
theorem abelianFundamentalGroupHom_comp (g : Y ⟶ Z) (z : Spec (.of Ω'') ⟶ Z) :
    (abelianFundamentalGroupHom y g z).comp (abelianFundamentalGroupHom x f y) =
      abelianFundamentalGroupHom x (f ≫ g) z := by
  apply TopologicalAbelianization.hom_ext
  intro a
  let s := (nonempty_fiber_iso (x ≫ f) y).some
  let t := (nonempty_fiber_iso (y ≫ g) z).some
  let s' := (pullbackFiberIso g (x ≫ f)).symm ≪≫
    (pullback g).isoWhiskerLeft s ≪≫ pullbackFiberIso g y
  let h := Category.assoc x f g
  let w := eqToIso (congrArg fiber h)
  have hw : w.conjAut (fundamentalGroupHom g (x ≫ f) (fundamentalGroupHom f x a)) =
      fundamentalGroupHom (f ≫ g) x a := by
    have tr {p q : Spec (.of Ω) ⟶ Z} (e : p = q) (b : π₁ᵉᵗ(p)) :
        (eqToIso (congrArg fiber e)).conjAut b = e ▸ b := by
      subst q
      rfl
    exact (tr h _).trans (fundamentalGroupHom_comp_of_eq f g _ rfl x h a)
  change abelianFundamentalGroupHom y g z (abelianFundamentalGroupHom x f y (Ab _ a)) = _
  rw [abelianFundamentalGroupHom_mk x f y s,
    abelianFundamentalGroupHom_mk y g z t, ← fundamentalGroupHom_conjAut,
    abelianFundamentalGroupHom_mk x (f ≫ g) z (w.symm ≪≫ s' ≪≫ t), ← hw,
    ← Iso.trans_conjAut w, Iso.self_symm_id_assoc, Iso.trans_conjAut s']

end AlgebraicGeometry.FiniteEtale
