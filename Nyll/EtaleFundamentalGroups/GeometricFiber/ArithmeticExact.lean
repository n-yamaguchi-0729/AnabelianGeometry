/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSectionFactorization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNormal
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticComposite
public import Nyll.EtaleFundamentalGroups.GaloisCategories.SectionFactorizationEpi
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ExactSequence
public import Nyll.ProCGroups.Presentations.Profinite
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed

/-!
# Arithmetic Exact

Exactness at the middle fundamental group for the separable constant
extension of a qcqs scheme whose geometric base change is connected.
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits CategoryTheory.PreGaloisCategory
universe u
namespace AlgebraicGeometry.FiniteEtale

/-- Exactness at the middle fundamental group for the separable constant
extension of a qcqs scheme whose geometric base change is connected. -/
theorem fundamentalGroupHom_constantField_ker_eq_range
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] [IsSepClosed L]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace ↑(Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f) :
    (fundamentalGroupHom f (xi ≫ Limits.pullback.snd _ f)).toMonoidHom.ker =
      (fundamentalGroupHom (Limits.pullback.snd _ f) xi).toMonoidHom.range := by
  let : ConnectedSpace X := connectedSpace_of_connected_constantField k L f
  let p := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) f
  let : (pullback p).Faithful := (pullbackFiberIso p xi).faithful_of_comp
  have : GeometricallyConnected f := by
    let b := Spec.map (CommRingCat.ofHom (algebraMap k L))
    rw [geometricallyConnected_iff_baseChange_fieldExtension k L f,
      geometricallyConnected_iff_connectedSpace L]
    exact ((pullbackSymmetry f b).hom.homeomorph.connectedSpace_iff.mpr inferInstance)
  have hcomp := fundamentalGroupHom_constantField_comp_eq_one k L f xi
  have hcriterion := ((autHomOfCompIso_exact_sequence_tfae (pullback f) (pullback p)
    (pullbackFiberIso f (xi ≫ p)) (pullbackFiberIso p xi)).out 3 1).mp
      (by
        refine ⟨pullback_fullyFaithful_of_geometricallyConnected f, ?_, ?_⟩
        · exact (autHomOfCompIso_comp_eq_one_iff (pullback f) (pullback p)
            (pullbackFiberIso f (xi ≫ p)) (pullbackFiberIso p xi)).1 hcomp
        · intro Y hY
          exact exists_epi_of_terminal_section_factorizations (pullback f) (pullback p) Y
            (exists_constantCover_section_factorization k L X f Y) hY)
  change (fundamentalGroupHom f (xi ≫ p)).toMonoidHom.ker =
    (fundamentalGroupHom p xi).toMonoidHom.range
  have hker : (fundamentalGroupHom f (xi ≫ p)).toMonoidHom.ker =
      ProCGroups.Presentations.Subgroup.closedNormalClosure
        (Set.range (fundamentalGroupHom p xi)) := hcriterion.2.2
  refine hker.trans ?_
  let h := fundamentalGroupHom p xi
  let : h.toMonoidHom.range.Normal := fundamentalGroupHom_constantField_range_normal k L f xi
  have hclosed : IsClosed (Set.range h) := (isCompact_range h.continuous).isClosed
  apply le_antisymm
  · exact ProCGroups.Presentations.closedNormalClosure_le_closed_normal
      hclosed (fun _ hx ↦ hx)
  · exact ProCGroups.Presentations.subset_closedNormalClosure (Set.range h)

end AlgebraicGeometry.FiniteEtale
