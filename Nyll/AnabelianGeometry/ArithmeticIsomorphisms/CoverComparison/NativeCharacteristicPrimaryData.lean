/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.TameOpenCoverCharacteristicPrimary
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeTameCoverArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGeometricSquare
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverInjectivity

/-! # Characteristic-primary data of a native tame cover -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve ProCGroups ProCGroups.Abelian

namespace EtaleFundamentalGroups.Tame

private theorem exists_openSubgroupKernelEquiv_of_geometric
    {P G Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group Γ] [TopologicalSpace Γ] (π : G →ₜ* Γ)
    (E : P ≃ₜ* π.toMonoidHom.ker) (U : OpenSubgroup G) :
    let m := (ContinuousMonoidHom.subtype π.toMonoidHom.ker).comp
      (ContinuousMonoidHom.toContinuousMonoidHom E)
    let H := U.comap m.toMonoidHom m.continuous
    let σ := π.comp (ContinuousMonoidHom.subtype U.toSubgroup)
    ∃ e : H.toSubgroup ≃ₜ* σ.toMonoidHom.ker, ∀ a, (e a).val.val = (E a.val).val := by
  intro m H σ
  let f : H.toSubgroup →ₜ* σ.toMonoidHom.ker :=
    { toFun := fun a => ⟨⟨(E a.val).val, a.property⟩, (E a.val).property⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun x : π.toMonoidHom.ker => x.val) (map_one E)
      map_mul' := by
        intro a b
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun x : π.toMonoidHom.ker => x.val) (map_mul E a.val b.val)
      continuous_toFun := ((m.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (E.injective (Subtype.ext (congrArg (fun x => x.val.val) h)))
    · intro b
      obtain ⟨a, ha⟩ := E.surjective ⟨b.val.val, b.property⟩
      have ha' : a ∈ H.toSubgroup := by
        change (E a).val ∈ U
        rw [ha]
        exact b.val.property
      refine ⟨⟨a, ha'⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : π.toMonoidHom.ker => x.val) ha
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous hf, fun _ => rfl⟩

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section GeometricCover

variable (k κ F E : Type) [Field k] [Field κ] [Field F] [Field E] [Algebra k κ]
    [IsAlgClosed κ] [IsAlgClosure k κ] [IsSepClosure k κ] [Algebra κ F] [Algebra κ E]
    {C C' X V Xg Vg : Scheme} [IsIntegral C] [IsIntegral X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j] (d : C' ⟶ Spec (.of k))
    (i : V ⟶ C') (a : V ⟶ X)
    (M : CurveModel κ F) (N : CurveModel κ E)
    [IsIntegral Xg] [IsNormalIntegral Xg] [IsLocallyNoetherian Xg] [QuasiSeparatedSpace Xg]
    [IsIntegral Vg] [IsNormalIntegral Vg] [IsLocallyNoetherian Vg]
    (a₀ : Vg ⟶ Xg) [IsFiniteEtale a₀] (pX : Xg ⟶ X) (pV : Vg ⟶ V)
    (ha₀ : a₀ ≫ pX = pV ≫ a)
    (j₀ : Xg ⟶ M.C) [IsOpenImmersion j₀]
    (i₀ : Vg ⟶ N.C) [IsOpenImmersion i₀] [QuasiCompact i₀] [QuasiSeparated i₀]
    (d₀ : N.C ⟶ M.C) [IsFinite d₀] (hd₀ : d₀ ≫ M.toBase = N.toBase)
    (hdSurj : Function.Surjective d₀) (hc₀ : i₀ ≫ d₀ = a₀ ≫ j₀)
    (hboundary : ∀ w : N.C, w ∉ Set.range i₀ ↔ d₀ w ∉ Set.range j₀)

variable (η : Spec (.of (SeparableClosure Xg.functionField)) ⟶ Xg)
    (hη : η = Xg.genericExtensionMorphism (SeparableClosure Xg.functionField))
    (z : Spec (.of (SeparableClosure Xg.functionField)) ⟶ Vg) (hz : z ≫ a₀ = η)
    (x : Spec (.of (SeparableClosure Xg.functionField)) ⟶ X) (hx : η ≫ pX = x)
    (y : Spec (.of (SeparableClosure Xg.functionField)) ⟶ V) (hv : z ≫ pV = y)
    (hy : y ≫ a = x) (U : OpenSubgroup π₁ᵗ(c, j, x))
    (e : π₁ᵉᵗ(y) ≃ₜ* U.toSubgroup.comap (tameProjection c j x).toMonoidHom)
    (he : ∀ g, (e g).val = pointedFundamentalGroupHom a y x hy g)

local notation "t" => tameProjection c j x
local notation "π" => arithmeticFundamentalGroupHom k κ (i ≫ d) y
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "σ" => ContinuousMonoidHom.comp πt
  (ContinuousMonoidHom.subtype (OpenSubgroup.toSubgroup U))
local notation "f" => nativeTameCoverMap k c j y x U e

variable (EX : π₁ᵗ(M.toBase, j₀, η) ≃ₜ* (tameArithmeticProjection k κ c j x).toMonoidHom.ker)
    (Efull : π₁ᵉᵗ(z) ≃ₜ* (arithmeticFundamentalGroupHom k κ (i ≫ d) y).toMonoidHom.ker)
    (hX : ∀ g, (EX (tameProjection M.toBase j₀ η g)).val =
      tameProjection c j x (pointedFundamentalGroupHom pX η x hx g))
    (hEfull : ∀ g, (Efull g).val = pointedFundamentalGroupHom pV z y hv g)
    (hgRange : (pointedFundamentalGroupHom a₀ z η hz).toMonoidHom.range =
      (U.toSubgroup.comap (tameProjection c j x).toMonoidHom).comap
        (pointedFundamentalGroupHom pX η x hx).toMonoidHom)

include ha₀ hη he hX hEfull hgRange hd₀ hdSurj hc₀ hboundary in
/-- The geometric part of the selected arithmetic tame subgroup has the
characteristic-primary quotient of the actual proper cover model, using the
specified geometric point and the original pointed representatives. -/
theorem exists_nativeTameCoverCharacteristicPrimaryData
    (p : ℕ) [Fact p.Prime] [CharP κ p] (hσ : ∀ g, σ (f g) = π g) :
    ∃ (H : OpenSubgroup π₁ᵗ(M.toBase, j₀, η))
      (J : H.toSubgroup ≃ₜ* (σ).toMonoidHom.ker)
      (q : π₁ᵉᵗ(z) → H.toSubgroup),
      let : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
      ∃ K : AbelianProPQuotient p H.toSubgroup ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(z ≫ i₀)),
        (∀ g, arithmeticPrimaryGeometricMap π σ f hσ (Efull g) = J (q g)) ∧
        ∀ g, K (AbelianProPQuotient.mk p H.toSubgroup (q g)) =
          AbelianProPQuotient.mk p _ (fundamentalGroupHom i₀ z g) := by
  subst η
  let η := Xg.genericExtensionMorphism (SeparableClosure Xg.functionField)
  let t₀ := tameProjection M.toBase j₀ η
  let m := (ContinuousMonoidHom.subtype (πt).toMonoidHom.ker).comp
    (ContinuousMonoidHom.toContinuousMonoidHom EX)
  let H := U.comap m.toMonoidHom m.continuous
  let : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  obtain ⟨J, hJ⟩ := exists_openSubgroupKernelEquiv_of_geometric πt EX U
  let Bg : FiniteEtale Xg := FiniteEtale.mk a₀
  let : ConnectedSpace Bg.left := inferInstanceAs (ConnectedSpace Vg)
  let : IsIntegral Bg.left := inferInstanceAs (IsIntegral Vg)
  let : IsNormalIntegral Bg.left := inferInstanceAs (IsNormalIntegral Vg)
  let : IsLocallyNoetherian Bg.left := inferInstanceAs (IsLocallyNoetherian Vg)
  let : IsConnected Bg := isConnected_of_connectedSpace_left Bg
  let A₀ := pointedFundamentalGroupHom a₀ z η hz
  have hrange :
      A₀.toMonoidHom.range = H.toSubgroup.comap (ContinuousMonoidHom.toMonoidHom t₀) := by
    refine hgRange.trans ?_
    ext g
    change t (pointedFundamentalGroupHom pX η x hx g) ∈ U ↔ (EX (t₀ g)).val ∈ U
    exact Iff.of_eq (congrArg (fun q : π₁ᵗ(c, j, x) => q ∈ U) (hX g).symm)
  let k₀ : π₁ᵉᵗ(z) →ₜ* H.toSubgroup.comap (ContinuousMonoidHom.toMonoidHom t₀) :=
    { toMonoidHom := A₀.toMonoidHom.codRestrict _ (fun g => hrange ▸ ⟨g, rfl⟩)
      continuous_toFun := A₀.continuous.subtype_mk _ }
  have hk₀ : Function.Bijective k₀ := by
    constructor
    · intro g g' h
      exact pointedFundamentalGroupHom_injective Bg z η hz (congrArg Subtype.val h)
    · intro q
      have hq : q.val ∈ A₀.toMonoidHom.range := by
        rw [hrange]
        exact q.property
      obtain ⟨g, hg⟩ := hq
      exact ⟨g, Subtype.ext hg⟩
  let e₀ := ContinuousMulEquiv.ofBijectiveCompactToT2 k₀.toMonoidHom k₀.continuous hk₀
  have he₀ (g : π₁ᵉᵗ(z)) : (e₀ g).val = A₀ g := rfl
  let iB : Bg.left ⟶ N.C := i₀
  let : IsOpenImmersion iB := inferInstanceAs (IsOpenImmersion i₀)
  let : QuasiCompact iB := inferInstanceAs (QuasiCompact i₀)
  let : QuasiSeparated iB := inferInstanceAs (QuasiSeparated i₀)
  obtain ⟨K, hK⟩ := exists_tameOpenCoverCharacteristicPrimaryEquiv
    M N j₀ H Bg z hz e₀ he₀ d₀ hd₀ hdSurj iB hc₀ hboundary p
  let q₀ := ContinuousMonoidHom.restrictPreimage t₀ H.toSubgroup
  let gH (g₀ : π₁ᵉᵗ(z)) := q₀ (e₀ g₀)
  refine ⟨H, J, gH, K, ?_, fun g₀ => hK g₀⟩
  intro g₀
  symm
  have hgH : (gH g₀).val = t₀ (A₀ g₀) := congrArg t₀ (he₀ g₀)
  apply Subtype.ext
  apply Subtype.ext
  calc
    (J (gH g₀)).val.val = (EX (gH g₀).val).val := hJ (gH g₀)
    _ = (EX (t₀ (A₀ g₀))).val := congrArg (fun b => (EX b).val) hgH
    _ = t (pointedFundamentalGroupHom pX η x hx (A₀ g₀)) := hX _
    _ = t (pointedFundamentalGroupHom a y x hy (pointedFundamentalGroupHom pV z y hv g₀)) := by
      apply congrArg t
      exact DFunLike.congr_fun
        (pointedFundamentalGroupHom_cover_commutes a a₀ pV pX ha₀ z y η x hv hz hx hy) g₀
    _ = t (pointedFundamentalGroupHom a y x hy (Efull g₀).val) :=
      congrArg (fun b => t (pointedFundamentalGroupHom a y x hy b)) (hEfull g₀).symm
    _ = (f (Efull g₀).val).val := (nativeTameCoverMap_apply k c j a y x hy U e he _).symm

end GeometricCover

end EtaleFundamentalGroups.Tame
