/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.GeometricQuotient
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProCMaximality
public import Nyll.ProCGroups.ProP.ProPCharacterRank

/-!
# Recovering the geometric pro-p kernel from finite character counts

For pro-p groups finiteness of the first mod-p cohomology suffices for
finite generation. The first group in an arithmetic exact sequence maps
onto the reduced kernel, so it suffices to count its characters.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.ProC ProCGroups.FiniteGeneration

variable {D P Q : Type*} [Group D] [TopologicalSpace D]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [T2Space P] [TotallyDisconnectedSpace P] [Group Q] [TopologicalSpace Q] [T1Space Q]

omit [T1Space Q] in
/-- Characters of a quotient pull back injectively. -/
theorem finite_characters_of_surjective (p : ℕ)
    (i : D →ₜ* Q) (hi : Function.Surjective i) [Finite (D →ₜ* Multiplicative (ZMod p))] :
    Finite (Q →ₜ* Multiplicative (ZMod p)) := by
  apply Finite.of_injective (fun f : Q →ₜ* Multiplicative (ZMod p) => f.comp i)
  intro f g h
  ext x
  obtain ⟨d, rfl⟩ := hi x
  exact DFunLike.congr_fun h d

/-- Finite mod-p character data on the geometric term implies finite
generation of the reduced kernel, with no condition on its other
finite quotients. -/
theorem finitelyGenerated_arithmeticProP_ker (p : ℕ) [Fact p.Prime]
    (i : D →ₜ* P) (π : P →ₜ* Q) (he : π.toMonoidHom.ker = i.toMonoidHom.range)
    [Finite (D →ₜ* Multiplicative (ZMod p))] :
    TopologicallyFinitelyGenerated
      (arithmeticProCProjection (FiniteGroupClass.pGroup p) π).toMonoidHom.ker := by
  let C := FiniteGroupClass.pGroup p
  let j : D →ₜ* π.toMonoidHom.ker :=
    ⟨i.toMonoidHom.codRestrict _ (fun x => he.ge ⟨x, rfl⟩), i.continuous.subtype_mk _⟩
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨d, hd⟩ := he.le x.property
    exact ⟨d, Subtype.ext hd⟩
  let m := isMaximalProCQuotient_arithmeticProCGeometricProjection
    (FiniteGroupClass.pGroup_formation p) (FiniteGroupClass.pGroup_hereditary p) π
  have hs : Function.Surjective ((arithmeticProCGeometricProjection C π).comp j) :=
    m.surjective_π.comp hj
  have := finite_characters_of_surjective p _ hs
  exact ClassFieldTower.ProP.topologicallyFinitelyGenerated_of_finite_characters
    (p := p) m.hasOpenNormalBasisInClass

end HilbertianFields
