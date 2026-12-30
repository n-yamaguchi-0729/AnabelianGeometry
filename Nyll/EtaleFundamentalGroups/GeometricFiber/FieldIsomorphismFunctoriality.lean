/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFundamentalGroup
public import Nyll.ProCGroups.Topologies.Conjugation
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# Composition and deck monodromy of native scheme maps

Composition of the specified generic field and closure maps gives the
literal composite of the original fundamental-group maps. For an actual
cover automorphism, the native pointing and the deck pointing differ by
inner conjugation inside the covering group. Its ambient image is therefore
the original deck monodromy, up to the explicitly obtained inner correction.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

private theorem map_kernel_eq_of_injective_marking
    {G H C D : Type*} [Group G] [Group H] [Group C] [Group D]
    (e : G ≃* H) (π : G →* C) (ρ : H →* D) (r : C →* D)
    (hr : Function.Injective r) (hmark : ∀ x, ρ (e x) = r (π x)) :
    π.ker.map e.toMonoidHom = ρ.ker := by
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmark x).trans ((congrArg r hx).trans r.map_one)
  · intro hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    apply hr
    change r (π (e.symm z)) = r 1
    rw [← hmark, e.apply_symm_apply, map_one]
    exact hz

section Composition

variable {F₁ F₂ F₃ : Type} [Field F₁] [Field F₂] [Field F₃]
  {U₁ U₂ U₃ : Scheme} [IsIntegral U₁] [IsIntegral U₂] [IsIntegral U₃]
  (Φ : F₁ ≃+* F₂) (Ψ : F₂ ≃+* F₃)
  (a : SeparableClosure F₁ ≃+* SeparableClosure F₂)
  (b : SeparableClosure F₂ ≃+* SeparableClosure F₃)
  (ha : ∀ x, a (algebraMap F₁ (SeparableClosure F₁) x) =
    algebraMap F₂ (SeparableClosure F₂) (Φ x))
  (hb : ∀ x, b (algebraMap F₂ (SeparableClosure F₂) x) =
    algebraMap F₃ (SeparableClosure F₃) (Ψ x))
  (p₁ : Spec (.of F₁) ⟶ U₁) (p₂ : Spec (.of F₂) ⟶ U₂)
  (p₃ : Spec (.of F₃) ⟶ U₃) (u : U₁ ≅ U₂) (v : U₂ ≅ U₃)
  (hu : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
  (hv : p₂ ≫ v.hom = Spec.map (CommRingCat.ofHom Ψ.symm.toRingHom) ≫ p₃)

include hu hv in
omit [IsIntegral U₁] [IsIntegral U₂] [IsIntegral U₃] in
/-- The actual generic-source square is preserved by composition. -/
theorem schemeIsoFieldSource_comp_source :
    p₁ ≫ (u ≪≫ v).hom =
      Spec.map (CommRingCat.ofHom (Φ.trans Ψ).symm.toRingHom) ≫ p₃ := by
  change p₁ ≫ (u.hom ≫ v.hom) = _
  rw [← Category.assoc, hu, Category.assoc, hv, ← Category.assoc, ← Spec.map_comp]
  rfl

include ha hb in
/-- Composing native closure extensions preserves the original field square. -/
theorem schemeIsoFieldSource_comp_closure (x : F₁) :
    (a.trans b) (algebraMap F₁ (SeparableClosure F₁) x) =
      algebraMap F₃ (SeparableClosure F₃) ((Φ.trans Ψ) x) := by
  change b (a (algebraMap F₁ (SeparableClosure F₁) x)) = _
  rw [ha, hb]
  rfl

/-- Composition of actual scheme isomorphisms, with the composite native
closure extension, composes their original group maps exactly. -/
theorem schemeIsoFieldSourceGroupEquiv_comp
    [IsNormalIntegral U₁] [IsDominant p₁] [IsPreimmersion p₁] [QuasiCompact p₁]
    (g : π₁ᵉᵗ(ξ F₁(SeparableClosure F₁) ≫ p₁)) :
    schemeIsoFieldSourceGroupEquiv (Φ.trans Ψ) (a.trans b)
        (schemeIsoFieldSource_comp_closure Φ Ψ a b ha hb) p₁ p₃ (u ≪≫ v)
        (schemeIsoFieldSource_comp_source Φ Ψ p₁ p₂ p₃ u v hu hv) g =
      schemeIsoFieldSourceGroupEquiv Ψ b hb p₂ p₃ v hv
        (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hu g) := by
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective
    F₁ (SeparableClosure F₁) p₁ g
  rw [schemeIsoFieldSourceGroupEquiv_galois,
    schemeIsoFieldSourceGroupEquiv_galois, schemeIsoFieldSourceGroupEquiv_galois]
  apply congrArg (fieldSourceAbsoluteGaloisHom F₃ (SeparableClosure F₃) p₃)
  apply AlgEquiv.ext
  intro x
  simp only [FunctionField.nativeFieldIsoGaloisEquiv_apply,
    RingEquiv.trans_apply, RingEquiv.symm_trans_apply]

end Composition

section Deck

variable {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsIntegral A.left]
  {F : Type} [Field F] (p : Spec (.of F) ⟶ A.left)
  (σ : Aut A) (Φ : F ≃+* F)
  (a : SeparableClosure F ≃+* SeparableClosure F)
  (ha : ∀ x, a (algebraMap F (SeparableClosure F) x) =
    algebraMap F (SeparableClosure F) (Φ x))
  (hsource : p ≫ (deckSchemeIso A σ).hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p)

local notation "xi" => ξ F (SeparableClosure F) ≫ p

/-- For an actual deck transformation, its native scheme group map has
ambient deck conjugation, up to an inner automorphism of the covering group.
The correction is constructed from the two actual fiber comparisons. -/
theorem schemeIsoFieldSourceGroupEquiv_deck_inner
    (g : π₁ᵉᵗ(xi ≫ A.hom))
    (h : (fiber (xi ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A xi) =
      g • liftedFiberPoint A xi) :
    ∃ δ : π₁ᵉᵗ(xi), ∀ x : π₁ᵉᵗ(xi),
      fundamentalGroupHom A.hom xi
          (schemeIsoFieldSourceGroupEquiv Φ a ha p p (deckSchemeIso A σ) hsource x) =
        fundamentalGroupHom A.hom xi δ *
          (g⁻¹ * fundamentalGroupHom A.hom xi x * g) *
          (fundamentalGroupHom A.hom xi δ)⁻¹ := by
  obtain ⟨δ, hδ⟩ := schemeIsoFieldSourceGroupEquiv_inner_of_comparison
    Φ a ha p p (deckSchemeIso A σ) hsource
    (deckPointedGeometricFiberIso A xi σ g h)
  refine ⟨δ, ?_⟩
  intro x
  rw [hδ x, map_mul, map_mul, map_inv]
  exact congrArg
    (fun y : π₁ᵉᵗ(xi ≫ A.hom) =>
      fundamentalGroupHom A.hom xi δ * y *
        (fundamentalGroupHom A.hom xi δ)⁻¹)
    (fundamentalGroupHom_deckPointed A xi σ g h x)

section FirstFromAmbient

open ProCGroups.Abelian

/-- A marked automorphism with an ambient inner formula induces the same
inner formula on the actual first quotients of a normal subgroup. -/
private theorem exists_firstEquiv_of_ambient_inner
    {G : Type*} {H : Type*} {Γ : Type*} {Λ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Group Γ] [TopologicalSpace Γ]
    [Group Λ] [TopologicalSpace Λ] [T2Space Λ]
    (i : G →* H) (πS : H →ₜ* Γ) (πA : G →ₜ* Λ)
    (r : Λ →* Γ) (hr : Function.Injective r)
    (hπ : ∀ z : G, πS (i z) = r (πA z))
    (N : Subgroup H) [N.Normal] (e : G ≃ₜ* N)
    (he : ∀ z : G, (e z : H) = i z)
    (T : G ≃ₜ* G) (g : H) (d : G)
    (hd : ∀ z : G, i (T z) = i d * (g⁻¹ * i z * g) * (i d)⁻¹) :
    let ρ := πS.comp (ProCGroups.ContinuousMonoidHom.subtype N)
    ∃ D : ArithmeticFirstQuotient πA.toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient πA.toMonoidHom.ker,
      (∀ z : G, D (arithmeticFirstMk πA.toMonoidHom.ker z) =
        arithmeticFirstMk πA.toMonoidHom.ker (T z)) ∧
      ∃ ι : ArithmeticFirstQuotient πA.toMonoidHom.ker ≃ₜ*
          ArithmeticFirstQuotient ρ.toMonoidHom.ker,
        (∀ z : G, ι (arithmeticFirstMk πA.toMonoidHom.ker z) =
          arithmeticFirstMk ρ.toMonoidHom.ker (e z)) ∧
        ∃ δ : ArithmeticFirstQuotient ρ.toMonoidHom.ker, ∀ x : N,
          ι (D (ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x))) =
            δ * arithmeticFirstMk ρ.toMonoidHom.ker (MulAut.conjNormal g⁻¹ x) * δ⁻¹ := by
  intro ρ
  let c : MulAut Γ := MulAut.conj (πS (i d) * (πS g)⁻¹)
  have hT (z : G) : r (πA (T z)) = c (r (πA z)) := by
    change r (πA (T z)) =
      (πS (i d) * (πS g)⁻¹) * r (πA z) *
        (πS (i d) * (πS g)⁻¹)⁻¹
    rw [← hπ, hd z]
    simp only [map_mul, map_inv, hπ]
    group
  have hkerMarked :
      πA.toMonoidHom.ker.map T.toMonoidHom = (r.comp πA.toMonoidHom).ker :=
    map_kernel_eq_of_injective_marking
      (G := G) (H := G) (C := Λ) (D := Γ)
      T.toMulEquiv πA.toMonoidHom (r.comp πA.toMonoidHom)
      (c.toMonoidHom.comp r) (c.injective.comp hr) hT
  have hkerCancel := MonoidHom.ker_comp_of_injective
    (G := G) (N := Λ) (P := Γ) πA.toMonoidHom r hr
  have hkerT : πA.toMonoidHom.ker.map T.toMonoidHom = πA.toMonoidHom.ker :=
    hkerMarked.trans hkerCancel
  let D := arithmeticFirstCongr πA.toMonoidHom.ker πA.toMonoidHom.ker T hkerT
  have hD (z : G) : D (arithmeticFirstMk πA.toMonoidHom.ker z) =
      arithmeticFirstMk πA.toMonoidHom.ker (T z) := rfl
  have hρ (z : G) : ρ (e z) = r (πA z) := by
    change πS (e z : H) = r (πA z)
    have hez := he z
    have hπz := hπ z
    have hmarked := congrArg πS hez
    exact hmarked.trans hπz
  have hkerE : πA.toMonoidHom.ker.map e.toMonoidHom = ρ.toMonoidHom.ker :=
    map_kernel_eq_of_injective_marking e.toMulEquiv πA.toMonoidHom ρ.toMonoidHom r hr hρ
  let ι := arithmeticFirstCongr πA.toMonoidHom.ker ρ.toMonoidHom.ker e hkerE
  have hι (z : G) : ι (arithmeticFirstMk πA.toMonoidHom.ker z) =
      arithmeticFirstMk ρ.toMonoidHom.ker (e z) := rfl
  have hback (x : N) : ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x) =
      arithmeticFirstMk πA.toMonoidHom.ker (e.symm x) := by
    apply ι.injective
    rw [ι.apply_symm_apply, hι, e.apply_symm_apply]
  have hsub (z : G) : e (T z) =
      e d * MulAut.conjNormal g⁻¹ (e z) * (e d)⁻¹ := by
    apply Subtype.ext
    change (e (T z) : H) =
      (e d : H) *
        (g⁻¹ * (e z : H) * (g⁻¹)⁻¹) *
        (e d : H)⁻¹
    simpa only [he, inv_inv] using hd z
  refine ⟨D, hD, ι, hι, arithmeticFirstMk ρ.toMonoidHom.ker (e d), ?_⟩
  intro x
  simp only [hback, hD, hι, hsub, map_mul, map_inv, e.apply_symm_apply]

/-- An actual first map with its original representative formula transports
an injectively marked normal subgroup by the same ambient inner correction. -/
private theorem exists_firstSubgroup_inner_of_marked_equiv
    {G : Type*} {H : Type*} {Γ : Type*} {Λ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [Group Γ] [TopologicalSpace Γ]
    [Group Λ] [TopologicalSpace Λ] [T2Space Λ]
    (i : G →* H) (πA : G →ₜ* Λ) (N : Subgroup H) [N.Normal]
    (ρ : N →ₜ* Γ) (e : G ≃ₜ* N) (he : ∀ z : G, (e z : H) = i z)
    (r : Λ →* Γ) (hr : Function.Injective r)
    (hρ : ∀ z : G, ρ (e z) = r (πA z))
    (T : G ≃ₜ* G)
    (D : ArithmeticFirstQuotient πA.toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient πA.toMonoidHom.ker)
    (hD : ∀ z : G, D (arithmeticFirstMk πA.toMonoidHom.ker z) =
      arithmeticFirstMk πA.toMonoidHom.ker (T z))
    (g : H) (d : G)
    (hd : ∀ z : G, i (T z) = i d * (g⁻¹ * i z * g) * (i d)⁻¹) :
    ∃ ι : ArithmeticFirstQuotient πA.toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient ρ.toMonoidHom.ker,
      (∀ z : G, ι (arithmeticFirstMk πA.toMonoidHom.ker z) =
        arithmeticFirstMk ρ.toMonoidHom.ker (e z)) ∧
      ∃ δ : ArithmeticFirstQuotient ρ.toMonoidHom.ker, ∀ x : N,
        ι (D (ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x))) =
          δ * arithmeticFirstMk ρ.toMonoidHom.ker (MulAut.conjNormal g⁻¹ x) * δ⁻¹ := by
  have hker : πA.toMonoidHom.ker.map e.toMonoidHom = ρ.toMonoidHom.ker :=
    map_kernel_eq_of_injective_marking e.toMulEquiv πA.toMonoidHom ρ.toMonoidHom r hr hρ
  let ι := arithmeticFirstCongr πA.toMonoidHom.ker ρ.toMonoidHom.ker e hker
  have hι (z : G) : ι (arithmeticFirstMk πA.toMonoidHom.ker z) =
      arithmeticFirstMk ρ.toMonoidHom.ker (e z) := rfl
  have hback (x : N) : ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x) =
      arithmeticFirstMk πA.toMonoidHom.ker (e.symm x) := by
    apply ι.injective
    rw [ι.apply_symm_apply, hι, e.apply_symm_apply]
  have hsub (z : G) : e (T z) =
      e d * MulAut.conjNormal g⁻¹ (e z) * (e d)⁻¹ := by
    apply Subtype.ext
    change (e (T z) : H) =
      (e d : H) * (g⁻¹ * (e z : H) * (g⁻¹)⁻¹) * (e d : H)⁻¹
    simpa only [he, inv_inv] using hd z
  refine ⟨ι, hι, arithmeticFirstMk ρ.toMonoidHom.ker (e d), ?_⟩
  intro x
  simp only [hback, hD, hι, hsub, map_mul, map_inv, e.apply_symm_apply]

/-- The native map of an actual deck transformation preserves the geometric
kernel because its ambient action is conjugation. This constructs its first
map and its original subgroup formula without a scalar automorphism or a
native geometric-kernel comparison as an additional premise. -/
theorem exists_nativeDeckFirstEquiv_of_ambient_marking
    {Γ Λ : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group Λ] [TopologicalSpace Λ] [T2Space Λ]
    (πS : π₁ᵉᵗ(xi ≫ A.hom) →ₜ* Γ) (πA : π₁ᵉᵗ(xi) →ₜ* Λ)
    (r : Λ →* Γ) (hr : Function.Injective r)
    (hπ : ∀ z : π₁ᵉᵗ(xi), πS (fundamentalGroupHom A.hom xi z) = r (πA z))
    (N : Subgroup π₁ᵉᵗ(xi ≫ A.hom)) [N.Normal]
    (e : π₁ᵉᵗ(xi) ≃ₜ* N)
    (he : ∀ z : π₁ᵉᵗ(xi), (e z : π₁ᵉᵗ(xi ≫ A.hom)) =
      fundamentalGroupHom A.hom xi z)
    (g : π₁ᵉᵗ(xi ≫ A.hom))
    (hg : (fiber (xi ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A xi) =
      g • liftedFiberPoint A xi) :
    let ρ := πS.comp (ProCGroups.ContinuousMonoidHom.subtype N)
    ∃ D : ArithmeticFirstQuotient πA.toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient πA.toMonoidHom.ker,
      (∀ z : π₁ᵉᵗ(xi), D (arithmeticFirstMk πA.toMonoidHom.ker z) =
        arithmeticFirstMk πA.toMonoidHom.ker
          (schemeIsoFieldSourceGroupEquiv Φ a ha p p (deckSchemeIso A σ) hsource z)) ∧
      ∃ ι : ArithmeticFirstQuotient πA.toMonoidHom.ker ≃ₜ*
          ArithmeticFirstQuotient ρ.toMonoidHom.ker,
        (∀ z : π₁ᵉᵗ(xi), ι (arithmeticFirstMk πA.toMonoidHom.ker z) =
          arithmeticFirstMk ρ.toMonoidHom.ker (e z)) ∧
        ∃ δ : ArithmeticFirstQuotient ρ.toMonoidHom.ker, ∀ x : N,
          ι (D (ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x))) =
            δ * arithmeticFirstMk ρ.toMonoidHom.ker (MulAut.conjNormal g⁻¹ x) * δ⁻¹ := by
  obtain ⟨d, hd⟩ := schemeIsoFieldSourceGroupEquiv_deck_inner A p σ Φ a ha hsource g hg
  have hfirst := exists_firstEquiv_of_ambient_inner
    (fundamentalGroupHom A.hom xi).toMonoidHom πS πA r hr hπ N e he
    (schemeIsoFieldSourceGroupEquiv Φ a ha p p (deckSchemeIso A σ) hsource) g d hd
  exact hfirst

end FirstFromAmbient

section FirstDeck

open ProCGroups.Abelian

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
  [Algebra k F] [IsNormalIntegral A.left]
  [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
  (c : A.left ⟶ Spec (.of k))
  (hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)))
  (η : k ≃+* k) (hΦ : ∀ z, Φ (algebraMap k F z) = algebraMap k F (η z))
  (N : Subgroup π₁ᵉᵗ((ξ F(SeparableClosure F) ≫ p) ≫ A.hom)) [N.Normal]
  (e : π₁ᵉᵗ(ξ F(SeparableClosure F) ≫ p) ≃ₜ* N)
  (he : ∀ z : π₁ᵉᵗ(ξ F(SeparableClosure F) ≫ p),
    (e z : π₁ᵉᵗ((ξ F(SeparableClosure F) ≫ p) ≫ A.hom)) =
      fundamentalGroupHom A.hom (ξ F(SeparableClosure F) ≫ p) z)
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  (ρ : N →ₜ* Γ) (r : (κ ≃ₐ[k] κ) →* Γ) (hr : Function.Injective r)
  (hρ : ∀ z : π₁ᵉᵗ(ξ F(SeparableClosure F) ≫ p),
    ρ (e z) = r (arithmeticFundamentalGroupHom k κ c (ξ F(SeparableClosure F) ≫ p) z))

local notation "π" => arithmeticFundamentalGroupHom k κ c xi
local notation "D" => schemeIsoFieldSourceFirstEquiv Φ a ha p p (deckSchemeIso A σ) hsource
  k κ c c hp hp η hΦ

include he hr hρ in
omit [QuasiCompact p] in
/-- The actual native first map of an arithmetic deck transformation,
transported to its original normal covering subgroup, is ambient conjugation
up to a constructed inner correction. The original marking square constructs
the first-subgroup identification. An injective change of arithmetic base,
such as restriction from the full constant field, preserves that construction.
Neither the correction nor a first deck comparison is supplied as a hypothesis. -/
theorem schemeIsoFieldSourceFirstEquiv_deck_subgroup_inner
    (g : π₁ᵉᵗ(xi ≫ A.hom))
    (h : (fiber (xi ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A xi) =
      g • liftedFiberPoint A xi) :
    ∃ ι : ArithmeticFirstQuotient (π).toMonoidHom.ker ≃ₜ*
        ArithmeticFirstQuotient ρ.toMonoidHom.ker,
      (∀ z : π₁ᵉᵗ(xi), ι (arithmeticFirstMk (π).toMonoidHom.ker z) =
        arithmeticFirstMk ρ.toMonoidHom.ker (e z)) ∧
      ∃ δ : ArithmeticFirstQuotient ρ.toMonoidHom.ker, ∀ x : N,
        ι (D (ι.symm (arithmeticFirstMk ρ.toMonoidHom.ker x))) =
          δ * arithmeticFirstMk ρ.toMonoidHom.ker (MulAut.conjNormal g⁻¹ x) * δ⁻¹ := by
  have hdeck := schemeIsoFieldSourceGroupEquiv_deck_inner A p σ Φ a ha hsource g h
  obtain ⟨d, hd⟩ := hdeck
  have hfirst := exists_firstSubgroup_inner_of_marked_equiv
    (fundamentalGroupHom A.hom xi).toMonoidHom (π) N ρ e he r hr hρ
    (schemeIsoFieldSourceGroupEquiv Φ a ha p p (deckSchemeIso A σ) hsource) D
    (schemeIsoFieldSourceFirstEquiv_mk Φ a ha p p (deckSchemeIso A σ) hsource
      k κ c c hp hp η hΦ) g d hd
  exact hfirst

end FirstDeck

end Deck

end AlgebraicGeometry.FiniteEtale
