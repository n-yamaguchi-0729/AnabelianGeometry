/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDualTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Products and duals of families joining two line bundles -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
    AlgebraicGeometry.RelPicard
  NeronModelInfra GoodReductionJacobian

noncomputable section

namespace AlgebraicGeometry

theorem GeometricallyIntegral.fst_comp_of_field {k : Type u} [Field k] {T₁ T₂ : Scheme.{u}}
    (h₁ : T₁ ⟶ Spec (CommRingCat.of k)) (h₂ : T₂ ⟶ Spec (CommRingCat.of k))
    [GeometricallyIntegral h₁] [LocallyOfFiniteType h₁] [GeometricallyIntegral h₂]
        [LocallyOfFiniteType h₂] :
    GeometricallyIntegral (pullback.fst h₁ h₂ ≫ h₁) := by
  rw [pullback.condition, geometricallyIntegral_iff]
  intro K _ s X u v sq
  have : IsIntegral (pullback h₂ s) :=
    GeometricallyIntegral.geometrically_isIntegral (f := h₂) s _ _
      (IsPullback.of_hasPullback h₂ s)
  have : IsIntegral (pullback (pullback.snd h₁ h₂) (pullback.fst h₂ s)) := inferInstance
  let i := pullbackRightPullbackFstIso h₂ s (pullback.snd h₁ h₂)
  exact IsIntegral.of_isIso (i ≪≫ sq.isoPullback.symm).hom

end AlgebraicGeometry

namespace AlgebraicGeometry.RelPicard

section

variable {k : Type u} [Field k] {A B D : Scheme.{u}} {a : A ⟶ Spec (.of k)}
  {b : B ⟶ Spec (.of k)} {d : D ⟶ Spec (.of k)}

/-- Evaluate an inverse image family at a parameter above a given point. -/
private theorem specialiseOver (p : SchemeHomOver d b) (z : SchemeHomOver (𝟙 _) d)
    (x : SchemeHomOver (𝟙 _) b) (w : postComp p z = x)
    {F : (pullback a b).Modules} {U : (pullback a (𝟙 _)).Modules}
    (i : (Scheme.Modules.pullback (baseChangeSnd a x)).obj F ≅ U) :
    Nonempty ((Scheme.Modules.pullback (baseChangeSnd a z)).obj
      ((Scheme.Modules.pullback (baseChangeSnd a p)).obj F) ≅ U) := by
  have h := (baseChangeSnd_comp a p z).trans (congrArg (baseChangeSnd a) w)
  exact ⟨(Scheme.Modules.pullbackAlongFactorizationIso _ _ _ h F).symm ≪≫ i⟩

/-- Pair both initial parameters and both final parameters on the product base. -/
theorem JoinedByFamily.tensor {U V W Z : (pullback a (𝟙 _)).Modules}
    (h : JoinedByFamily a U V) (k' : JoinedByFamily a W Z) :
    JoinedByFamily a (U ⊗ W) (V ⊗ Z) := by
  obtain ⟨B, b, ft, gi, F, line, x, y, ⟨ix⟩, ⟨iy⟩⟩ := h
  obtain ⟨D, d, ft', gi', G, line', r, s, ⟨ir⟩, ⟨is⟩⟩ := k'
  let p : SchemeHomOver (prodStr b d) b := prodFst
  let q : SchemeHomOver (prodStr b d) d := prodSnd
  let H := (Scheme.Modules.pullback (baseChangeSnd a p)).obj F ⊗
    (Scheme.Modules.pullback (baseChangeSnd a q)).obj G
  have atPair (u : SchemeHomOver (𝟙 _) b) (v : SchemeHomOver (𝟙 _) d)
      {L M : (pullback a (𝟙 _)).Modules}
      (i : (Scheme.Modules.pullback (baseChangeSnd a u)).obj F ≅ L)
      (j : (Scheme.Modules.pullback (baseChangeSnd a v)).obj G ≅ M) :
      Nonempty ((Scheme.Modules.pullback (baseChangeSnd a (prodPairPt u v))).obj H ≅ L ⊗ M) := by
    obtain ⟨l⟩ := specialiseOver p (prodPairPt u v) u (prodFstPt_prodPairPt u v) i
    obtain ⟨m⟩ := specialiseOver q (prodPairPt u v) v (prodSndPt_prodPairPt u v) j
    exact ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (l ⊗ᵢ m)⟩
  exact ⟨_, prodStr b d, inferInstance, GeometricallyIntegral.fst_comp_of_field b d, H,
    (line.pullback (baseChangeSnd a p)).tensor (line'.pullback (baseChangeSnd a q)),
    prodPairPt x r, prodPairPt y s, atPair x r ix ir, atPair y s iy is⟩

end

theorem IsAlgEquivZero.tensor {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec
    (CommRingCat.of k)}
    {L M : A.Modules} (hL : IsAlgEquivZero a L) (hM : IsAlgEquivZero a M) : IsAlgEquivZero a (L
        ⊗ M) := by
  exact (JoinedByFamily.tensor hL hM).rename (λ_ _)
    (Scheme.Modules.pullbackTensorObjIso (pullback.fst a (𝟙 _)) L M).symm

theorem IsAlgEquivZero.of_tensor_iso_unit {k : Type u} [Field k] {A : Scheme.{u}} {a : A ⟶ Spec
    (CommRingCat.of k)}
    {L M : A.Modules} (hL : IsAlgEquivZero a L) (e : L ⊗ M ≅ 𝟙_ A.Modules) : IsAlgEquivZero a M
        := by
  obtain ⟨B, b, ft, gi, F, line, x, y, ⟨i⟩, ⟨j⟩⟩ := hL
  let p := pullback.fst a (𝟙 (Spec (.of k)))
  let q := baseChangeSnd a y
  have pair : (Scheme.Modules.pullback q).obj F ⊗ (Scheme.Modules.pullback p).obj M ≅ 𝟙_ _ :=
    (j ⊗ᵢ Iso.refl _) ≪≫ (Scheme.Modules.pullbackTensorObjIso p L M).symm ≪≫
      (Scheme.Modules.pullback p).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso p
  refine ⟨B, b, ft, gi, _, line.dual.1, x, y, ?_, ?_⟩
  · exact (Scheme.Modules.IsInvertible.pullback_dual (baseChangeSnd a x) line).map fun d =>
      d ≪≫ Scheme.Modules.dualMapIso i ≪≫ MonoidalClosed.unitIsoSelf _
  · obtain ⟨v⟩ := (line.pullback q).dualIsoOfPairing pair
    exact (Scheme.Modules.IsInvertible.pullback_dual q line).map (· ≪≫ v)

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}

theorem FibrewiseAlgEquivZero.tensor {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {L M : RigidifiedLineBundle c ε t} (hL : FibrewiseAlgEquivZero L) (hM :
        FibrewiseAlgEquivZero M) :
    FibrewiseAlgEquivZero (L.tensor M) := by
  exact fun k _ _ s => ((hL k s).tensor (hM k s)).of_iso
    (Scheme.Modules.pullbackTensorObjIso _ _ _).symm

theorem FibrewiseAlgEquivZero.of_tensor_iso_unit {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {L M : RigidifiedLineBundle c ε t}
    (e : Nonempty ((L.tensor M).L ≅ (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L))
    (hL : FibrewiseAlgEquivZero L) : FibrewiseAlgEquivZero M := by
  obtain ⟨i⟩ := e
  intro k _ _ s
  let p := pullback.fst (pullback.snd c t) s
  exact (hL k s).of_tensor_iso_unit ((Scheme.Modules.pullbackTensorObjIso p L.L M.L).symm ≪≫
    (Scheme.Modules.pullback p).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso p)

/-- The subgroup condition of being algebraically equivalent to zero on every geometric fibre. -/
def algEquivZeroGroupCut (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver (𝟙 (Spec
    (CommRingCat.of R))) c) :
    SubPicGroupCondition c ε where
  toSubPicCondition := algEquivZeroCut c ε
  tensor_mem := fun _ _ _ hL hM => FibrewiseAlgEquivZero.tensor hL hM
  inv_mem := fun _ _ _ e hL => FibrewiseAlgEquivZero.of_tensor_iso_unit e hL

@[simp] theorem algEquivZeroGroupCut_toSubPicCondition (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    (algEquivZeroGroupCut c ε).toSubPicCondition = algEquivZeroCut c ε := rfl

end AlgebraicGeometry.RelPicard

end
