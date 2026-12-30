/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertPointAddition

/-! # Degree-one divisors and the Hilbert family of a point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Hilbert

universe u

namespace AlgebraicGeometry

variable {𝒞 S T : Scheme.{u}} (f : 𝒞 ⟶ S) {g : T ⟶ S}
    (a : T ⟶ 𝒞) (ha : a ≫ f = g)

/-- The section of the product, expanded for projection simplification. -/
noncomputable def graphOver (a : T ⟶ 𝒞) (ha : a ≫ f = g) : T ⟶ pullback f g :=
  pullback.lift a (𝟙 T) (by rw [Category.id_comp, ha])

lemma graphOver_eq_lift :
    graphOver f a ha = pullback.lift a (𝟙 T) (ha.trans (Category.id_comp g).symm) := rfl

@[reassoc (attr := simp)]
lemma graphOver_fst : graphOver f a ha ≫ pullback.fst f g = a :=
  pointGraph_comp_fst (Over.mk f) (Over.mk g) (Over.homMk a ha)

@[reassoc (attr := simp)]
lemma graphOver_snd : graphOver f a ha ≫ pullback.snd f g = 𝟙 T :=
  pointGraph_comp_snd (Over.mk f) (Over.mk g) (Over.homMk a ha)

section Separated

variable [IsSeparated f]

instance isClosedImmersion_graphOver : IsClosedImmersion (graphOver f a ha) := by
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  exact isClosedImmersion_pointGraph_of_isSeparated (Over.mk f) (Over.mk g) (Over.homMk a ha)

instance isIso_ker_graphOver_subschemeIota_snd :
    IsIso ((graphOver f a ha).ker.subschemeι ≫ pullback.snd f g) := by
  have : IsClosedImmersion (pointGraph (Over.mk f) (Over.mk g) (Over.homMk a ha)) :=
    isClosedImmersion_graphOver f a ha
  exact isIso_subschemeι_pointIdeal_comp (Over.mk f) (Over.mk g) (Over.homMk a ha)

/-- The rank-one Hilbert family cut out by the ideal of the graph. -/
noncomputable def RelEffCartierDiv.ofPoint (a : T ⟶ 𝒞) (ha : a ≫ f =
  g) : RelEffCartierDiv f 1 g := by
  let x : Over.mk g ⟶ Over.mk f := Over.homMk a ha
  have : IsClosedImmersion (pointGraph (Over.mk f) (Over.mk g) x) :=
    isClosedImmersion_graphOver f a ha
  exact (RelEffCartierDiv.hilbertEquiv f g 1).symm
    ⟨pointIdeal (Over.mk f) (Over.mk g) x,
      isFiniteLocallyFreeOfRank_pointIdeal (Over.mk f) (Over.mk g) x⟩

@[simp] lemma RelEffCartierDiv.ofPoint_I :
    (RelEffCartierDiv.ofPoint f a ha).I = (graphOver f a ha).ker := rfl

end Separated

namespace RelEffCartierDiv

variable {f} (D : RelEffCartierDiv f 1 g)

instance isIso_subschemeIota_snd_of_degree_one :
    IsIso (D.I.subschemeι ≫ pullback.snd f g) := by
  have := D.isFinite
  have := D.flat
  exact (Scheme.Hom.isIso_iff_finrank_eq _).mpr (funext D.finrank_eq)

/-- Read the ambient coordinate through the inverse of the degree-one projection. -/
noncomputable def toPoint : T ⟶ 𝒞 :=
  (asIso (D.I.subschemeι ≫ pullback.snd f g)).inv ≫ D.I.subschemeι ≫ pullback.fst f g

@[reassoc (attr := simp)]
lemma toPoint_comp : D.toPoint ≫ f = g := by
  apply (cancel_epi (D.I.subschemeι ≫ pullback.snd f g)).mp
  simp only [toPoint, asIso_inv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rw [Category.assoc, pullback.condition, ← Category.assoc]

end RelEffCartierDiv

end AlgebraicGeometry
