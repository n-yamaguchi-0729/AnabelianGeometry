/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.SchemeTheory.LocalGeometry.Normality
public import Nyll.SchemeTheory.Morphisms.SectionComplementProjection
public import Nyll.SchemeTheory.Normalization.Normal
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullbackCycles.SchemeTheoreticImage

/-! # Extension of isomorphisms of complements of sections on normal proper models -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

private theorem properProjection_isIso_of_dense_chart
    {U X Z : Scheme.{u}} [IsIntegral U] [IsIntegral X] [IsIntegral Z]
    [IsLocallyNoetherian X] [IsNormalIntegral X]
    (a : U ⟶ X) [IsOpenImmersion a] (j : U ⟶ Z) [IsOpenImmersion j]
    (p : Z ⟶ X) [IsProper p] (hp : j ≫ p = a) (hinj : Function.Injective p) : IsIso p := by
  have : LocallyQuasiFinite p := LocallyQuasiFinite.of_injective hinj
  have hX := IsNormalIntegral.isNormal X
  have hopen : IsOpenImmersion p := by
    refine isOpenImmersion_of_locallyQuasiFinite_of_isIntegrallyClosed_stalk_of_denseRange p
      (fun x => ⟨hX.stalk_isDomain x, hX.stalk_normal x⟩) a.opensRange
      a.denseRange_of_isOpenImmersion (a.isoOpensRange.inv ≫ j) ?_ ?_
    · rw [Category.assoc, hp, Scheme.Hom.isoOpensRange_inv_comp]
    · exact j.denseRange_of_isOpenImmersion.comp
        (Scheme.homeoOfIso a.isoOpensRange.symm).surjective.denseRange j.continuous
  have : IsDominant p := p.isDominant_of_isOpenImmersion
  exact (isIso_iff_isOpenImmersion_and_surjective p).mpr
    ⟨hopen, surjective_of_isDominant_of_isClosed_range p p.isClosedMap.isClosed_range⟩

/-- A common open chart extends to the first compactification when the second
chart misses at most one section. Taking the scheme-theoretic graph closure
gives an injective proper birational projection onto the normal source. -/
theorem exists_extension_of_section_complement
    {S X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalIntegral X]
    [Nonempty U] (c : X ⟶ S) (d : Y ⟶ S) [IsSeparated c] [IsProper d]
    (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [QuasiCompact i] [IsOpenImmersion j]
    (h : i ≫ c = j ≫ d) (t : S ⟶ Y) (ht : t ≫ d = 𝟙 S)
    (hy : (Set.range j)ᶜ ⊆ Set.range t) :
    ∃ f : X ⟶ Y, i ≫ f = j ∧ f ≫ d = c := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion i
  let g := pullback.lift i j h
  have hgi : g ≫ pullback.fst c d = i := pullback.lift_fst ..
  have hgj : g ≫ pullback.snd c d = j := pullback.lift_snd ..
  have : IsImmersion (g ≫ pullback.fst c d) := by rw [hgi]; infer_instance
  have : IsImmersion g := IsImmersion.of_comp g (pullback.fst c d)
  have : QuasiCompact (g ≫ pullback.fst c d) := by rw [hgi]; infer_instance
  have : QuasiCompact g := QuasiCompact.of_comp g (pullback.fst c d)
  have : IsIntegral g.image := Stacks.Chow.isIntegral_image g
  let p := g.imageι ≫ pullback.fst c d
  let q := g.imageι ≫ pullback.snd c d
  have hp : g.toImage ≫ p = i := by
    unfold p
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hgi]
  have hq : g.toImage ≫ q = j := by
    unfold q
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hgj]
  have hinj := injective_projection_of_section_complement
    c d g.imageι g.toImage i j hp hq t ht hy
  have : IsIso p := properProjection_isIso_of_dense_chart i g.toImage p hp hinj
  refine ⟨inv p ≫ q, ?_, ?_⟩
  · rw [← hp, Category.assoc, IsIso.hom_inv_id_assoc, hq]
  · have he : q ≫ d = p ≫ c := by
      unfold q p
      rw [Category.assoc, Category.assoc, pullback.condition]
    rw [Category.assoc, he, IsIso.inv_hom_id_assoc]

end AlgebraicGeometry
