/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverImage
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCategories.TrivialMonodromy

/-!
# Actual monodromy in a composed connected finite etale tower

The image of each original pointed covering group is its actual fibre stabilizer.
Composition of these images proves that a normal subgroup which acts trivially at both
stages acts trivially on the total cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace CategoryTheory.PreGaloisCategory

/-- For a normal subgroup, fixing one point of a connected fibre implies
trivial monodromy on the entire original fibre. -/
theorem trivialMonodromy_of_normal_le_stabilizer
    {C : Type*} [Category C] [GaloisCategory C]
    (F : C ⥤ FintypeCat) [FiberFunctor F]
    (N : Subgroup (Aut F)) [N.Normal]
    (A : C) [IsConnected A] (x : F.obj A)
    (hx : N ≤ MulAction.stabilizer (Aut F) x) : trivialMonodromy F N A := by
  apply (trivialMonodromy_iff F N A).mpr
  intro n hn y
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut F) x y
  have hconj : g⁻¹ * n * g ∈ N := by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem n hn g⁻¹
  have hfix : (g⁻¹ * n * g) • x = x := hx hconj
  calc
    n • y = g • ((g⁻¹ * n * g) • x) := by
      rw [← hg, smul_smul, smul_smul]
      congr 1
      group
    _ = g • x := congrArg (g • ·) hfix
    _ = y := hg

end CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Original relative monodromy and original lower monodromy compose to
trivial monodromy of the literal total finite etale covering map. -/
theorem trivialMonodromy_total_of_relative
    {S : Scheme.{u}} [ConnectedSpace S]
    (B : FiniteEtale S) [ConnectedSpace B.left]
    (A : FiniteEtale B.left) [ConnectedSpace A.left]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ A.left) (y : Spec (.of Ω) ⟶ B.left)
    (z : Spec (.of Ω) ⟶ S) (hxy : x ≫ A.hom = y) (hyz : y ≫ B.hom = z)
    (N : Subgroup π₁ᵉᵗ(z)) [N.Normal]
    (hB : trivialMonodromy (fiber z) N B)
    (hA : trivialMonodromy (fiber y)
      (N.comap (pointedFundamentalGroupHom B.hom y z hyz).toMonoidHom) A) :
    let _ : IsFiniteEtale A.hom := A.prop
    let _ : IsFiniteEtale B.hom := B.prop
    trivialMonodromy (fiber z) N (FiniteEtale.mk (A.hom ≫ B.hom)) := by
  intro instA instB
  let p := pointedFundamentalGroupHom B.hom y z hyz
  let q := pointedFundamentalGroupHom A.hom x y hxy
  let T : FiniteEtale S := FiniteEtale.mk (A.hom ≫ B.hom)
  have : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace A.left)
  have : IsConnected T := isConnected_of_connectedSpace_left T
  have hxz : x ≫ T.hom = z := by
    change x ≫ (A.hom ≫ B.hom) = z
    rw [← Category.assoc, hxy, hyz]
  let xt := (fiberObjEquivHom z T).symm (Over.homMk x hxz)
  apply trivialMonodromy_of_normal_le_stabilizer (fiber z) N T xt
  intro n hn
  have hnp : n ∈ p.toMonoidHom.range := by
    rw [pointedFundamentalGroupHom_range_eq_stabilizer B y z hyz]
    exact (trivialMonodromy_iff (fiber z) N B).mp hB n hn _
  obtain ⟨b, hb⟩ := hnp
  change p b = n at hb
  have hbN : b ∈ N.comap p.toMonoidHom := by
    change p b ∈ N
    rw [hb]
    exact hn
  have hbq : b ∈ q.toMonoidHom.range := by
    rw [pointedFundamentalGroupHom_range_eq_stabilizer A x y hxy]
    exact (trivialMonodromy_iff (fiber y) (N.comap p.toMonoidHom) A).mp hA b hbN _
  obtain ⟨a, ha⟩ := hbq
  change q a = b at ha
  rw [← pointedFundamentalGroupHom_range_eq_stabilizer T x z hxz]
  refine ⟨a, ?_⟩
  have hcomp := pointedFundamentalGroupHom_comp A.hom B.hom x y z hxy hyz
  have heq := DFunLike.congr_fun hcomp a
  change p (q a) = pointedFundamentalGroupHom T.hom x z hxz a at heq
  exact heq.symm.trans ((congrArg p ha).trans hb)

end AlgebraicGeometry.FiniteEtale
