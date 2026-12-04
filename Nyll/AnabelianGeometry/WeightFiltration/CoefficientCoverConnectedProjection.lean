/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CoefficientGeometricCoverFiber
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspCoverBoundaryProjection
public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticMap

/-! # Arithmetic labels of a geometrically connected covering fibre -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups
open AnabelianGeometry.CuspidalInertia
open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

/-- An actual cartesian geometric covering fibre acts transitively on
the arithmetic covering fibre through the original geometric map. -/
theorem cartesianCoverFiber_geometric_transitive
    {X Y : Scheme} [ConnectedSpace Y]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (u : Y ⟶ X)
    (y : Spec (.of Ω) ⟶ Y) (V : FiniteEtale X)
    (W : FiniteEtale Y) [IsConnected W] (e : W ≅ (FiniteEtale.pullback u).obj V)
    (z z' : (fiber (y ≫ u)).obj V) :
    ∃ a : π₁ᵉᵗ(y), fundamentalGroupHom u y a • z = z' := by
  let E := cartesianCoverFiberEquiv u y V W e
  obtain ⟨w, rfl⟩ := E.surjective z
  obtain ⟨w', rfl⟩ := E.surjective z'
  let : MulAction.IsPretransitive π₁ᵉᵗ(y) ((fiber y).obj W) :=
    FiberFunctor.isPretransitive_of_isConnected (fiber y) W
  obtain ⟨a, hw⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(y) w w'
  refine ⟨a, ?_⟩
  have he : E (a • w) = fundamentalGroupHom u y a • E w := by
    let h := (fiber y).map e.hom
    let t := (pullbackFiberIso u y).hom.app V
    have ha : h (a • w) = a • h w :=
      ConcreteCategory.congr_hom (a.asIso.hom.naturality e.hom).symm w
    change t (h (a • w)) = fundamentalGroupHom u y a • t (h w)
    exact (congrArg t ha).trans (pullbackFiberIso_hom_fundamentalGroupHom_apply u y a V (h w))
  exact he.symm.trans (congrArg E hw)

/-- The arithmetic labels on the actual point stabilizer of a cover
are surjective when its geometric pullback is connected. -/
theorem cartesianCoverFiber_stabilizer_surjective
    {X Y : Scheme} [ConnectedSpace Y]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (u : Y ⟶ X)
    (y : Spec (.of Ω) ⟶ Y) (V : FiniteEtale X)
    (W : FiniteEtale Y) [IsConnected W] (e : W ≅ (FiniteEtale.pullback u).obj V)
    {Γ : Type*} [Group Γ] (q : π₁ᵉᵗ(y ≫ u) →* Γ) (hq : Function.Surjective q)
    (hgeo : ∀ a, q (fundamentalGroupHom u y a) = 1) (w : (fiber (y ≫ u)).obj V) :
    Function.Surjective (q.comp (MulAction.stabilizer π₁ᵉᵗ(y ≫ u) w).subtype) :=
  surjective_stabilizer_projection_of_geometric_transitivity q hq
    (fundamentalGroupHom u y).toMonoidHom hgeo
    (cartesianCoverFiber_geometric_transitive u y V W e) w

/-- The covering subgroup itself has every coefficient label when its
actual base-changed finite cover is connected. -/
theorem retainedCover_arithmeticProjection_surjective
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
    [ConnectedSpace (pullback (Spec.algebraMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) f)
    (p : ℕ) [Fact p.Prime] (V : FiniteEtale X)
    [IsConnected (coefficientGeometricCover (κ := κ) f V)] :
    let u := pullback.snd (Spec.algebraMap k κ) f
    let q := arithmeticFundamentalGroupHom k κ f (y ≫ u)
    let β := arithmeticProPMetabelianMk p q
    let r := arithmeticProPMetabelianProjection p q
    ∀ (w : (fiber (y ≫ u)).obj V) (H : Subgroup (ArithmeticProPMetabelianQuotient p q)),
      MulAction.stabilizer π₁ᵉᵗ(y ≫ u) w = H.comap β.toMonoidHom →
      Function.Surjective (r.toMonoidHom.comp H.subtype) := by
  intro u q β r w H hH σ
  have hq : Function.Surjective q :=
    arithmeticFundamentalGroupHom_surjective_of_connected_constantField k κ κ f (y ≫ u)
  have hg (g : π₁ᵉᵗ(y)) : q (fundamentalGroupHom u y g) = 1 := by
    let e := geometricFundamentalGroupKernelEquiv k κ X f y
    exact (congrArg q (geometricFundamentalGroupKernelEquiv_apply k κ X f y g).symm).trans
      (e g).property
  let W := coefficientGeometricCover (κ := κ) f V
  let e := coefficientGeometricCoverIso (κ := κ) f V
  have hSurj := cartesianCoverFiber_stabilizer_surjective u y V W e q.toMonoidHom hq hg w
  obtain ⟨a, ha⟩ := hSurj σ
  have haH : β a.val ∈ H := hH.le a.property
  exact ⟨⟨β a.val, haH⟩, (arithmeticProPMetabelianProjection_mk p q a.val).trans ha⟩

end AnabelianGeometry.WeightFiltration
