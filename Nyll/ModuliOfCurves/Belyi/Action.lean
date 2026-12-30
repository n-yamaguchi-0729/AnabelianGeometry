/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.BaseChange
public import Nyll.ModuliOfCurves.Belyi.Deck
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIsoGalois

/-!
# The lift of the rational point 2 and its Galois action

The arithmetic projection in NYLL uses a choice of path to the field fiber.
We keep its conjugating element, which is independent of the automorphism.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The spectrum isomorphism associated to a coefficient automorphism. -/
def source (σ : L ≃ₐ[k] L) : Spec (.of L) ≅ Spec (.of L) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

theorem projection_over (σ : L ≃ₐ[k] L) :
    projection σ.toRingHom ≫ projection (algebraMap k L) = projection (algebraMap k L) := by
  have h : σ.toRingHom.comp (algebraMap k L) = algebraMap k L := RingHom.ext σ.commutes
  unfold projection
  rw [← Spec.map_comp]
  exact congrArg Spec.map (congrArg CommRingCat.ofHom
    ((onBase_comp (algebraMap k L) σ.toRingHom).trans (congrArg onBase h)))

variable [CharZero L]

/-- The geometric point over the rational value 2. -/
abbrev atTwo (L : Type u) [Field L] [CharZero L] :=
  Spec.map (CommRingCat.ofHom (two L))

theorem source_atTwo (σ : L ≃ₐ[k] L) :
    (source σ).hom ≫ atTwo L = atTwo L ≫ projection σ.toRingHom := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (two L)) =
    Spec.map (CommRingCat.ofHom (two L)) ≫ Spec.map (CommRingCat.ofHom (onBase σ.toRingHom))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (congrArg CommRingCat.ofHom (two_natural σ.toRingHom).symm)

theorem source_fixed (σ : L ≃ₐ[k] L) :
    (source σ).hom ≫ (atTwo L ≫ projection (algebraMap k L)) =
      atTwo L ≫ projection (algebraMap k L) := by
  rw [← Category.assoc, source_atTwo, Category.assoc, projection_over]

theorem two_base :
    (atTwo L ≫ projection (algebraMap k L)) ≫ structureMap k = ξ k L := by
  rw [Category.assoc, ← (base_pullback (algebraMap k L)).w, ← Category.assoc]
  have he : atTwo L ≫ structureMap L = 𝟙 _ := by
    unfold atTwo structureMap
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom
      (show (two L).comp (constants Polynomial.X) = RingHom.id L from RingHom.ext two_constants))
  rw [he, Category.id_comp]

variable [IsSepClosed L]

/-- The arithmetic loop induced by a coefficient automorphism above 2. -/
def loop (σ : L ≃ₐ[k] L) : Aut (fiber (atTwo L ≫ projection (algebraMap k L))) :=
  Aut.of (fiberSourceIso _ (source σ) ≪≫ eqToIso (congrArg fiber (source_fixed σ)))

/-- Compute all arithmetic labels with one simultaneous conjugation. -/
theorem loop_labels [IsSepClosure k L] :
    ∃ α : L ≃ₐ[k] L, ∀ σ : L ≃ₐ[k] L, arithmeticFundamentalGroupHom k L (structureMap k)
      (atTwo L ≫ projection (algebraMap k L)) (loop σ) = α * σ * α⁻¹ := by
  obtain ⟨α, h⟩ := arithmeticFundamentalGroupHom_sourceAction k L L (structureMap k)
    (atTwo L ≫ projection (algebraMap k L)) two_base
  refine ⟨α, fun σ => h (source σ) σ.toRingHom rfl σ ?_ (source_fixed σ)⟩
  exact RingHom.ext fun _ => rfl

end Nyll.ModuliOfCurves.Belyi
