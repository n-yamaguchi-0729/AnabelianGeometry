/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricKernelNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverDegree

/-! # The equivariant abelian map of a finite étale cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian EtaleFundamentalGroups

universe u

namespace AlgebraicGeometry.FiniteEtale

private theorem abelianizationMap_injective_and_rangeIndex
    {A B : Type u} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T1Space A] [T1Space B]
    (f : A →ₜ* B) (hf : Function.Injective f) :
    Function.Injective (TopologicalAbelianization.map f) ∧
      (TopologicalAbelianization.map f).toMonoidHom.range.index = f.toMonoidHom.range.index := by
  let q := TopologicalAbelianization.mk B
  have hq : Function.Bijective q :=
    ⟨TopologicalAbelianization.injective_mk_of_commGroup, TopologicalAbelianization.surjective_mk B⟩
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk A a
    obtain ⟨y, rfl⟩ := TopologicalAbelianization.surjective_mk A b
    exact congrArg (TopologicalAbelianization.mk A) (hf (hq.injective h))
  · have hRange : (TopologicalAbelianization.map f).toMonoidHom.range =
        f.toMonoidHom.range.map q := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk A a
        exact ⟨f x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨TopologicalAbelianization.mk A x, rfl⟩
    rw [hRange]
    exact Subgroup.index_map_of_bijective hq _

/-- A connected finite étale cover of constant rank induces an injective map
of the same index on geometric abelianizations when the target geometric
fundamental group is commutative. The map is induced by the given cover and
a geometric fibre path over the fixed coefficient point. -/
theorem exists_equivariant_geometricAbelianMap_of_finiteEtale
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) cX : Scheme)]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) cY : Scheme)]
    (a : X ⟶ Y) [IsFiniteEtale a] (ha : a ≫ cY = cX) (d : ℕ)
    (hRank : ∀ b, a.finrank b = d)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) cX)
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) cY)
    (hxy : x ≫ Limits.pullback.fst (Spec.algebraMap k K) cX =
      y ≫ Limits.pullback.fst (Spec.algebraMap k K) cY)
    (hComm : ∀ g h : π₁ᵉᵗ(y), g * h = h * g) :
    ∃ F : TopologicalAbelianization (π₁ᵉᵗ(x)) →ₜ* TopologicalAbelianization (π₁ᵉᵗ(y)),
      Function.Injective F ∧ F.toMonoidHom.range.index = d ∧
      ∀ (σ : Gal(K/k)) (z : TopologicalAbelianization (π₁ᵉᵗ(x))),
        F (geometricAbelianGaloisAction k K X cX x σ z) =
          geometricAbelianGaloisAction k K Y cY y σ (F z) := by
  subst cX
  let β := Spec.algebraMap k K
  let J := coefficientModelMap β cY a
  have hPullback := coefficientBaseChange_isPullback β cY a
  let : IsFiniteEtale J := MorphismProperty.of_isPullback (P := @IsFiniteEtale)
    hPullback.flip ‹IsFiniteEtale a›
  let W : FiniteEtale (Limits.pullback β cY) := FiniteEtale.mk J
  let : ConnectedSpace W.left := inferInstanceAs
    (ConnectedSpace (Limits.pullback β (a ≫ cY) : Scheme))
  let z := x ≫ J
  let t : fiber z ≅ fiber y := (nonempty_fiber_iso z y).some
  let e := continuousConjAut t
  let g := fundamentalGroupHom J x
  let f : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(y) := (ContinuousMonoidHom.toContinuousMonoidHom e).comp g
  obtain ⟨hg, hI⟩ := fundamentalGroupHom_injective_and_index_eq_finrank W x
  have hProj : J ≫ Limits.pullback.fst β cY = Limits.pullback.fst β (a ≫ cY) :=
    Limits.pullback.lift_fst _ _ _
  have hz : z ≫ Limits.pullback.fst β cY = y ≫ Limits.pullback.fst β cY :=
    (Category.assoc _ _ _).trans ((congrArg (fun a => x ≫ a) hProj).trans hxy)
  have hf : Function.Injective f := e.injective.comp hg
  have hIndex : f.toMonoidHom.range.index = d := by
    change (e.toMulEquiv.toMonoidHom.comp g.toMonoidHom).range.index = d
    rw [MonoidHom.range_comp]
    have hMap : (g.toMonoidHom.range.map e.toMonoidHom).index = g.toMonoidHom.range.index :=
      Subgroup.index_map_equiv g.toMonoidHom.range e.toMulEquiv
    exact hMap.trans (hI.trans ((Scheme.Hom.finrank_of_isPullback _ _ _ _ hPullback.flip
      (z (IsLocalRing.closedPoint Ω))).trans (hRank _)))
  let : CommGroup (π₁ᵉᵗ(y)) := { (inferInstance : Group (π₁ᵉᵗ(y))) with mul_comm := hComm }
  let : CommGroup (π₁ᵉᵗ(x)) := { (inferInstance : Group (π₁ᵉᵗ(x))) with
    mul_comm := fun b b' => hf ((map_mul f b b').trans
      ((hComm (f b) (f b')).trans (map_mul f b' b).symm)) }
  obtain ⟨hInjective, hAbIndex⟩ := abelianizationMap_injective_and_rangeIndex f hf
  refine ⟨TopologicalAbelianization.map f, hInjective, hAbIndex.trans hIndex, fun σ v => ?_⟩
  rw [show f = (ContinuousMonoidHom.toContinuousMonoidHom e).comp g from rfl,
    TopologicalAbelianization.map_comp]
  change TopologicalAbelianization.congr e
      (TopologicalAbelianization.map g (geometricAbelianGaloisAction k K X (a ≫ cY) x σ v)) =
    geometricAbelianGaloisAction k K Y cY y σ
      (TopologicalAbelianization.congr e (TopologicalAbelianization.map g v))
  rw [geometricAbelianGaloisAction_baseChange_map k K a cY x σ v]
  exact geometricAbelianGaloisAction_congr_sameCoefficient k K cY z y hz t σ
    (TopologicalAbelianization.map g v)

end AlgebraicGeometry.FiniteEtale
