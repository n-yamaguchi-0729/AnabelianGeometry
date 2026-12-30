/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Inertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierLocalFractionField
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationSquare
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponentEquivariance
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Boundary-unramifiedness on an actual local Galois component

A normalized geometric point of a component over the fraction stalk maps to
the original cover's normalization. Equivariance and injectivity of the
canonical component quotient transfer the original boundary condition to
this point. No normality assumption on the ambient scheme is used.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Inertia

open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
  (D : X.EffectiveCartierDivisor) (E : Component D)
  [IsDomain (X.presheaf.stalk (componentPoint D E))]
  [ConnectedSpace D.val.supportComplement]

local notation "R" => X.presheaf.stalk (componentPoint D E)
local notation "K" => FractionRing R
local notation "c" =>
  Scheme.IdealSheafData.IsEffectiveCartier.fractionStalkToSupportComplement
    (Subtype.property D) (componentPoint D E)
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- The original boundary-unramified condition forces the actual normalized
fixed-point stabilizers of every pointed local Galois component to be trivial. -/
theorem boundaryUnramified_localComponent_fixed_eq_one
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Spec (.of K))
    (W : FiniteEtale D.val.supportComplement) (hW : IsGalois W)
    (hU : IsBoundaryUnramified D W)
    (w : (fiber (xi ≫ c)).obj W)
    (Z : FiniteEtale (Spec (.of K))) (i : Z ⟶ (FiniteEtale.pullback c).obj W)
    (v : (fiber xi).obj Z)
    (hiv : (fiber xi).map i v =
      transportedPointOfCompIso (FiniteEtale.pullback c)
        (pullbackFiberIso c xi) W w)
    (hZ : IsGalois Z) (hi : Mono i)
    (z : Spec (.of (AlgebraicClosure (X.residueField (componentPoint D E)))) ⟶
      ((show Z.left ⟶ Spec (.of K) from Z.hom) ≫ a₀).normalization)
    (hz : z ≫ ((show Z.left ⟶ Spec (.of K) from Z.hom) ≫ a₀).fromNormalization =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (X.residueField (componentPoint D E))
          (AlgebraicClosure (X.residueField (componentPoint D E)))).comp
            (IsLocalRing.residue R))))
    (τ : Aut Z)
    (hτ : z ≫ normalizationEndomorphism
      ((show Z.left ⟶ Spec (.of K) from Z.hom) ≫ a₀) τ.asIso.hom.left
      (by
        have hw : τ.asIso.hom.left ≫ (show Z.left ⟶ Spec (.of K) from Z.hom) =
            (show Z.left ⟶ Spec (.of K) from Z.hom) := τ.asIso.hom.w
        exact (Category.assoc τ.asIso.hom.left
          (show Z.left ⟶ Spec (.of K) from Z.hom) a₀).symm.trans
          (congrArg (fun k => k ≫ a₀) hw)) = z) :
    τ = 1 := by
  let f : Z.left ⟶ Spec (.of R) := (show Z.left ⟶ Spec (.of K) from Z.hom) ≫ a₀
  let g : W.left ⟶ X := W.hom ≫ D.val.supportComplement.ι
  let a : Z.left ⟶ W.left := i.left ≫ Limits.pullback.fst W.hom c
  let b : Spec (.of R) ⟶ X := X.fromSpecStalk (componentPoint D E)
  have hiw : i.left ≫ Limits.pullback.snd W.hom c =
      (show Z.left ⟶ Spec (.of K) from Z.hom) := i.w
  have hsquare : a ≫ g = f ≫ b := by
    calc
      a ≫ g = i.left ≫ (Limits.pullback.fst W.hom c ≫ W.hom) ≫
          D.val.supportComplement.ι :=
        (Category.assoc i.left (Limits.pullback.fst W.hom c)
          (W.hom ≫ D.val.supportComplement.ι)).trans
          (congrArg (fun k => i.left ≫ k)
            (Category.assoc (Limits.pullback.fst W.hom c) W.hom
              D.val.supportComplement.ι).symm)
      _ = i.left ≫ (Limits.pullback.snd W.hom c ≫ c) ≫
          D.val.supportComplement.ι :=
        congrArg (fun k => i.left ≫ k ≫ D.val.supportComplement.ι)
          (Limits.pullback.condition (f := W.hom) (g := c))
      _ = (i.left ≫ Limits.pullback.snd W.hom c) ≫
          (c ≫ D.val.supportComplement.ι) :=
        (congrArg (fun k => i.left ≫ k)
          (Category.assoc (Limits.pullback.snd W.hom c) c D.val.supportComplement.ι)).trans
          (Category.assoc i.left (Limits.pullback.snd W.hom c)
            (c ≫ D.val.supportComplement.ι)).symm
      _ = (show Z.left ⟶ Spec (.of K) from Z.hom) ≫
          (c ≫ D.val.supportComplement.ι) :=
        congrArg (fun k => k ≫ (c ≫ D.val.supportComplement.ι)) hiw
      _ = (show Z.left ⟶ Spec (.of K) from Z.hom) ≫ (a₀ ≫ b) :=
        congrArg (fun k => (show Z.left ⟶ Spec (.of K) from Z.hom) ≫ k)
          (D.property.fractionStalkToSupportComplement_comp_ι (componentPoint D E))
      _ = f ≫ b := (Category.assoc _ _ _).symm
  let q := galoisPullbackComponentQuotientMonoidHom c xi W hW w Z i v hiv hZ hi
  let σ : Aut W := (q (MulOpposite.op τ)).unop
  have hσ : σ.asIso.hom.left ≫ g = g := by
    have hw : σ.asIso.hom.left ≫ (show W.left ⟶ D.val.supportComplement from W.hom) =
        (show W.left ⟶ D.val.supportComplement from W.hom) := σ.asIso.hom.w
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun k => k ≫ D.val.supportComplement.ι) hw)
  have hequiv : τ.asIso.hom.left ≫ a = a ≫ σ.asIso.hom.left := by
    have hh := congrArg (fun k : Z ⟶ (FiniteEtale.pullback c).obj W => k.left)
      (galoisPullbackComponentQuotientMonoidHom_equivariant
        c xi W hW w Z i v hiv hZ hi (MulOpposite.op τ))
    change τ.asIso.hom.left ≫ i.left =
      i.left ≫ ((FiniteEtale.pullback c).map σ.asIso.hom).left at hh
    have hmap : ((FiniteEtale.pullback c).map σ.asIso.hom).left ≫
        Limits.pullback.fst W.hom c = Limits.pullback.fst W.hom c ≫ σ.asIso.hom.left :=
      Limits.pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ Limits.pullback.fst W.hom c) hh).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun k => i.left ≫ k) hmap).trans (Category.assoc _ _ _).symm)))
  let n := normalizationMapOfSquare f g a b hsquare
  have hnbase : (z ≫ n) ≫ g.fromNormalization = componentGeometricPoint D E := by
    rw [Category.assoc, normalizationMapOfSquare_base, ← Category.assoc, hz]
    dsimp only [componentGeometricPoint, Scheme.fromSpecResidueField,
      Scheme.residue, b]
    exact (congrArg (fun k => k ≫ X.fromSpecStalk (componentPoint D E))
      (Spec.map_comp (CommRingCat.ofHom (IsLocalRing.residue R))
        (CommRingCat.ofHom (algebraMap (X.residueField (componentPoint D E))
          (AlgebraicClosure (X.residueField (componentPoint D E))))))).trans
      (Category.assoc _ _ _)
  have hτf : τ.asIso.hom.left ≫ f = f := by
    have hw : τ.asIso.hom.left ≫ (show Z.left ⟶ Spec (.of K) from Z.hom) =
        (show Z.left ⟶ Spec (.of K) from Z.hom) := τ.asIso.hom.w
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ a₀) hw)
  have hnfix : (z ≫ n) ≫ normalizationDeck D W σ = z ≫ n := by
    change (z ≫ n) ≫ normalizationEndomorphism g σ.asIso.hom.left hσ = z ≫ n
    rw [Category.assoc, ← normalizationMapOfSquare_endomorphism
      f g a b hsquare τ.asIso.hom.left hτf
      σ.asIso.hom.left hσ hequiv, ← Category.assoc, hτ]
  have hσone : σ = 1 := by
    have hm : σ ∈ finiteCoverInertia D W E (z ≫ n) := hnfix
    rw [hU E (z ≫ n) hnbase] at hm
    exact Subgroup.mem_bot.mp hm
  apply MulOpposite.op_injective
  apply galoisPullbackComponentQuotientMonoidHom_injective c xi W hW w Z i v hiv hZ hi
  change q (MulOpposite.op τ) = q 1
  rw [map_one]
  exact MulOpposite.unop_injective hσone

end EtaleFundamentalGroups.CartierBoundary
