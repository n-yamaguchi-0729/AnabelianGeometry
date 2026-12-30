/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FixedPrimeIntermediate
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent
public import Mathlib.Algebra.Group.Subgroup.MulOpposite

/-!
# A normal intermediate for a joint cohomology kernel

Using the whole joint kernel instead of a cyclic subgroup keeps the intermediate cover
Galois over the original curve. Its actual relative deck group still acts trivially at every
coefficient level.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups.Cohomology

/-- The kernel of the actual finite-coefficient H1 action is normal in the
original deck group, by functoriality of the original derived pullback. -/
theorem finiteH1DeckKernel_normal {S : Scheme} (A : FiniteEtale S)
    [ConnectedSpace A.left] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) (C : AddCommGrpCat.{0}) [Finite C] :
    (finiteH1DeckKernel A geom C).Normal := by
  constructor
  intro n hn g c
  change constantCohomologyPullback
    (g.asIso.inv.left ≫ (n.asIso.hom.left ≫ g.asIso.hom.left)) C 1 c = c
  rw [constantFiniteH1Pullback_comp _ _ geom C c,
    constantFiniteH1Pullback_comp _ _ geom C c, hn]
  have hcancel : g.asIso.inv.left ≫ g.asIso.hom.left = 𝟙 A.left :=
    congrArg (fun f : A ⟶ A => f.left) g.asIso.inv_hom_id
  rw [← constantFiniteH1Pullback_comp _ _ geom C c,
    hcancel, constantFiniteH1Pullback_id geom C c]

end EtaleFundamentalGroups.Cohomology

namespace AlgebraicGeometry.FiniteEtale

/-- A normal subgroup of the original Galois deck group has an actual
intermediate cover that is Galois over both the original base and relatively. -/
theorem exists_galois_intermediate_finiteEtale_of_normal_deckSubgroup
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left)
    (H : Subgroup (Aut A)ᵐᵒᵖ) [H.Normal] :
    ∃ (B : FiniteEtale S) (_ : IsGalois B) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∀ σ : Aut A, σ.asIso.hom ≫ f = f ↔ MulOpposite.op σ ∈ H) ∧
      (∀ τ : Aut (FiniteEtale.mk f.left), ∃ σ : Aut A,
        σ.asIso.hom.left = τ.asIso.hom.left ∧ MulOpposite.op σ ∈ H) := by
  let geomBase : Spec (.of Ω) ⟶ S := geom ≫ A.hom
  let F : FiniteEtale S ⥤ FintypeCat := fiber (X := S) geomBase
  let x : F.obj A := (fiberObjEquivHom geomBase A).symm (Over.homMk geom rfl)
  let q := galoisObjectQuotientMonoidHom F (Aut F) A x
  let U := deckSubgroupOpenPreimage F A x H
  have hU : MulAction.stabilizer (Aut F) x ≤ U.toSubgroup := by
    intro g hg
    change q g ∈ H
    have hk : g ∈ q.ker := by
      rw [galoisObjectQuotientMonoidHom_ker]
      exact hg
    rw [MonoidHom.mem_ker.mp hk]
    exact H.one_mem
  have hnormal : U.toSubgroup.Normal :=
    Subgroup.Normal.comap inferInstance q
  obtain ⟨B, hB, y, f, _, hy, hdeck⟩ := exists_pointedIntermediateObject F A x U hU
  have : IsGalois B := isGalois_of_stabilizer_normal F B y (by rw [hy]; exact hnormal)
  have : ConnectedSpace B.left := connectedSpace_left_of_isConnected B
  have hdeck' (σ : Aut A) : σ.asIso.hom ≫ f = f ↔ MulOpposite.op σ ∈ H := by
    obtain ⟨g, hg⟩ :=
      galoisObjectQuotientMonoidHom_surjective F (Aut F) A x (MulOpposite.op σ)
    have heval : F.map σ.asIso.hom x = g • x := by
      have he := galoisObjectQuotientMonoidHom_evaluation F (Aut F) A x g
      rw [hg] at he
      exact he
    have hiff := hdeck σ g heval
    change σ.asIso.hom ≫ f = f ↔ q g ∈ H at hiff
    rw [hg] at hiff
    exact hiff
  refine ⟨B, inferInstance, inferInstance, f, isGalois_over_intermediate A B f geom,
    hdeck', ?_⟩
  intro τ
  let e : A.left ≅ A.left :=
    (FiniteEtale.forget B.left ⋙ Over.forget B.left).mapIso τ.asIso
  have herel : e.hom ≫ f.left = f.left := τ.asIso.hom.w
  have hebase : e.hom ≫ A.hom = A.hom := by
    rw [← MorphismProperty.Over.w f, ← Category.assoc, herel]
  let σ : Aut A := Aut.of (MorphismProperty.Over.isoMk e hebase)
  have hσ : σ.asIso.hom ≫ f = f := by
    apply MorphismProperty.Over.Hom.ext
    exact herel
  exact ⟨σ, rfl, (hdeck' σ).mp hσ⟩

end AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.Cohomology

/-- A nonidentity element in the joint coefficient-family kernel gives a
nontrivial relative cover, with a Galois intermediate over the original base. -/
theorem exists_normalIntermediate_of_finiteH1FamilyTrivial
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    [ConnectedSpace A.left] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left) (σ : Aut A) (hσne : σ ≠ 1)
    {ι : Type*} (C : ι → AddCommGrpCat.{0}) [∀ i, Finite (C i)]
    (hσ : ∀ i c, constantCohomologyPullback σ.asIso.hom.left (C i) 1 c = c) :
    ∃ (B : FiniteEtale S) (_ : IsGalois B) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∃ ρ : Aut (FiniteEtale.mk f.left), ρ ≠ 1) ∧
      (∀ i (τ : Aut (FiniteEtale.mk f.left)) c,
        constantCohomologyPullback τ.asIso.hom.left (C i) 1 c = c) := by
  let J : Subgroup (Aut A) := ⨅ i, finiteH1DeckKernel A geom (C i)
  have hJ : J.Normal := by
    constructor
    intro n hn g
    exact Subgroup.mem_iInf.mpr fun i =>
      (finiteH1DeckKernel_normal A geom (C i)).conj_mem n
        (Subgroup.mem_iInf.mp hn i) g
  have : J.op.Normal := by
    constructor
    intro n hn g
    simpa only [Subgroup.mem_op, MulOpposite.unop_mul, MulOpposite.unop_inv,
      inv_inv, mul_assoc] using hJ.conj_mem n.unop hn g.unop⁻¹
  have hσJ : MulOpposite.op σ ∈ J.op := Subgroup.mem_iInf.mpr hσ
  obtain ⟨B, hB, hBc, f, hG, hdeck, hrel⟩ :=
    FiniteEtale.exists_galois_intermediate_finiteEtale_of_normal_deckSubgroup A geom J.op
  have hf : σ.asIso.hom ≫ f = f := (hdeck σ).mpr hσJ
  let e : A.left ≅ A.left :=
    (FiniteEtale.forget S ⋙ Over.forget S).mapIso σ.asIso
  have hef : e.hom ≫ f.left = f.left := congrArg (fun k : A ⟶ B => k.left) hf
  let ρ : Aut (FiniteEtale.mk f.left) := Aut.of (MorphismProperty.Over.isoMk e hef)
  have hρ : ρ ≠ 1 := by
    intro h
    apply hσne
    apply Aut.ext
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact congrArg (fun t : Aut (FiniteEtale.mk f.left) => t.asIso.hom.left) h
  refine ⟨B, hB, hBc, f, hG, ⟨ρ, hρ⟩, ?_⟩
  intro i τ c
  obtain ⟨τ', heq, hτ'⟩ := hrel τ
  rw [← heq]
  exact (Subgroup.mem_iInf.mp hτ' i) c

end EtaleFundamentalGroups.Cohomology
