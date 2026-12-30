module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameTopDeckPrimaryAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.PointedTameGeometricProjection

/-! # Actual inverse deck operators at specified finite labels -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u v w

variable {X : Scheme.{u}} [ConnectedSpace X] [IsIntegral X] [IsNormalIntegral X]
  [IsLocallyNoetherian X] (W : FiniteEtale X) (hW : IsGalois W)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ W.left)

local instance : IsIntegral ((Functor.fromPUnit X).obj W.right : Scheme) :=
  inferInstanceAs (IsIntegral X)

variable (sigma sigma' : Set ℕ) {P : Type w}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [TotallyDisconnectedSpace P]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
  (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma' π))
  (f : π₁ᵉᵗ(z ≫ W.hom) →* π.toMonoidHom.ker) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "B" => TwoPrimeSet.abelianFirstTopCoverGeometric sigma sigma' π U
local notation "D" => TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π U
local notation "L" => AbelianProPQuotient ℓ (π₁ᵉᵗ(z))
local notation "q" => TwoPrimeSet.abelianFirstTopDeckClass sigma sigma' π U
local notation "a" => TwoPrimeSet.abelianFirstTopCoverPrimaryAction sigma sigma' π U ℓ

/-- At a specified finite label, the genuine inverse deck pullback has
the primary conjugation of a representative of that label. -/
theorem exists_pointedTopDeckAction_at_class
    (A : L ≃ₜ* AbelianProPQuotient ℓ B)
    (hA : ∀ u : π₁ᵉᵗ(z), ∃ e : B, e.val = f (fundamentalGroupHom W.hom z u) ∧
      A (AbelianProPQuotient.mk ℓ _ u) = AbelianProPQuotient.mk ℓ B e)
    (hf : Function.Surjective (fun g : π₁ᵉᵗ(z ≫ W.hom) => q (f g))) :
    let : IsGalois W := hW
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ (e : D ≃* Gal(W.left.functionField/X.functionField))
      (_he : ∀ g, e (q (f g)) = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := X)
        (z ≫ W.hom) W hW (liftedFiberPoint W z) g)
      (d : D),
      let σ := (finiteEtaleAutOpFunctionFieldMulEquiv (X := X) W hW).symm (e d)
      let b : W.left ⟶ W.left := σ.unop.asIso.inv.left
      ∃ r : π.toMonoidHom.ker, q r = d ∧
        ∃ s : FiniteEtale.pullback b ⋙ fiber z ≅ fiber z,
          ∀ u : L, A (AbelianProPQuotient.map ℓ
              (autHomOfCompIso (FiniteEtale.pullback b) s) u) = a r.val (A u) := by
  intro hG hI alg e he d σ b
  let : ConnectedSpace ((Functor.fromPUnit X).obj W.right : Scheme) :=
    inferInstanceAs (ConnectedSpace X)
  obtain ⟨g, hg⟩ := hf d
  let ψ : π₁ᵉᵗ(z ≫ W.hom) →* (Aut W)ᵐᵒᵖ :=
    finiteEtaleGaloisCoverQuotientMonoidHom (X := X) (z ≫ W.hom) W hW (liftedFiberPoint W z)
  have hσ : σ = ψ g := by
    apply (finiteEtaleAutOpFunctionFieldMulEquiv (X := X) W hW).injective
    change (finiteEtaleAutOpFunctionFieldMulEquiv (X := X) W hW)
      ((finiteEtaleAutOpFunctionFieldMulEquiv (X := X) W hW).symm (e d)) = _
    rw [MulEquiv.apply_symm_apply, ← hg]
    exact he g
  refine ⟨f g, hg, ?_⟩
  change ∃ s : FiniteEtale.pullback σ.unop.asIso.inv.left ⋙ fiber z ≅ fiber z,
    ∀ u : L, A (AbelianProPQuotient.map ℓ
      (autHomOfCompIso (FiniteEtale.pullback σ.unop.asIso.inv.left) s) u) =
      a (f g).val (A u)
  rw [hσ]
  exact exists_topCoverPrimary_inverseDeckAction (X := X) (P := P) (Γ := Γ)
    W hW z sigma sigma' π U f ℓ A hA g

section OriginalPoint

open CategoryTheory.Limits

/-- Restate the finite field deck evaluation at the composite geometric point
while keeping the same original arithmetic point. -/
theorem topCoverDeckFieldFormula_at_lift
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    [IsNormalIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (sigma sigma' : Set ℕ)
    (U : OpenNormalSubgroup (TwoPrimeSet.ArithmeticAbelianQuotient sigma sigma'
      (tameArithmeticProjection k κ c j x))) :
    let Xg : Scheme := Limits.pullback (Spec.algebraMap k κ) (j ≫ c)
    let p := Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
    let π := tameArithmeticProjection k κ c j x
    ∀ (W : FiniteEtale Xg) (hW : IsGalois W) (z : Spec (.of Ω) ⟶ W.left)
      (y : Spec (.of Ω) ⟶ Xg) (hy : z ≫ W.hom = y) (hx : y ≫ p = x),
      let : IsGalois W := hW
      let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
      let : Algebra Xg.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
      ∀ (d : TwoPrimeSet.AbelianFirstOpenDeck sigma sigma' π U ≃*
          Gal(W.left.functionField/Xg.functionField)),
        (∀ g, d (pointedTopCoverDeckProjection k κ c j y x hx sigma sigma' U g) =
          finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := Xg) y W hW
            ((fiberObjEquivHom y W).symm (Over.homMk z hy)) g) →
        ∀ g, d (pointedTopCoverDeckProjection k κ c j (z ≫ W.hom) x
          ((congrArg (fun t => t ≫ p) hy).trans hx) sigma sigma' U g) =
          finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom (X := Xg) (z ≫ W.hom) W hW
            (liftedFiberPoint W z) g := by
  intro Xg p π W hW z y hy hx hG hI alg d hd
  subst y
  exact hd

end OriginalPoint

end EtaleFundamentalGroups.Tame
