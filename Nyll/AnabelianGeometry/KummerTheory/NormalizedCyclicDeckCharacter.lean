module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.CyclicCoverFunctionFieldChart
public import Nyll.EtaleFundamentalGroups.Inertia.NativeCyclicCoverDeck
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedCyclicCoverRootDeck

/-! # Actual deck scaling for the normalized rational cyclic cover -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups.Cohomology AnabelianGeometry.WeightFiltration
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

/-- When the actual covering-field inclusion is the power map in the given
rational charts, the deck quotient scales the actual rational coordinate by
the rational root specified by the arithmetic character on the same fiber. -/
theorem normalizedCyclicDeckCharacter_root
    {k κ Ω : Type} [Field k] [CharZero k] [Field κ] [CharZero κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosed Ω]
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
    (W : FiniteEtale X) [IsConnected W]
    (x : Spec (.of Ω) ⟶ X) (n : ℕ+) [HasEnoughRootsOfUnity k (n : ℕ)]
    (c : RatFunc k ≃+* X.functionField) (ι : κ →+* Ω)
    (hι : ∀ z : k, algebraMap X.functionField Ω (c (algebraMap k (RatFunc k) z)) =
      ι (algebraMap k κ z))
    (t : Torsor (rootsOfUnity (n : ℕ) κ) ((fiber x).obj W))
    (χ : π₁ᵉᵗ(x) → rootsOfUnity (n : ℕ) κ)
    (hact : ∀ γ y, γ • y = t.toMulAction.toSMul.smul (χ γ) y)
    (hcoord : ArithmeticFiberRootCoordinate κ X Ω (n : ℕ) W x
      (algebraMap X.functionField Ω (c RatFunc.X)) ι t) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    ∀ C : RatFunc k ≃+* W.left.functionField,
      (∀ f, C.symm (algebraMap X.functionField W.left.functionField (c f)) =
        ratFuncPowerHom k n n.pos f) →
      ∃ hG : IsGalois W,
        let : IsGalois W := hG
        ∃ hx : x = X.genericExtensionMorphism Ω,
          ∃ s : rootsOfUnity (n : ℕ) κ ≃* rootsOfUnity (n : ℕ) k,
            (∀ ζ, algebraMap k κ (s ζ).val = (ζ.val : κ)) ∧
            ∀ (w : (fiber (X.genericExtensionMorphism Ω)).obj W) γ,
              C.symm (finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
                (X.genericExtensionMorphism Ω) W hG w γ (C RatFunc.X)) =
                algebraMap k (RatFunc k) (s (χ (hx.symm ▸ γ))).val * RatFunc.X := by
  intro integral algebra C hC
  let := t
  let : TopologicalSpace (rootsOfUnity (n : ℕ) κ) := ⊥
  let : SMulCommClass π₁ᵉᵗ(x) (rootsOfUnity (n : ℕ) κ) ((fiber x).obj W) := by
    constructor
    intro γ a y
    rw [hact γ (a • y), hact γ y]
    change (χ γ) • (a • y) = a • ((χ γ) • y)
    rw [← mul_smul, ← mul_smul, mul_comm (χ γ) a]
  obtain ⟨hG, -⟩ := exists_functionFieldDeckEquiv_of_torsor
    x W (rootsOfUnity (n : ℕ) κ) (Classical.choice t.nonempty)
  let : IsGalois W := hG
  have hnκ : IsUnit ((n : ℕ) : κ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨b, hb⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (n : ℕ)
  have hb' : (primitiveRoots (n : ℕ) k).Nonempty := ⟨b, (mem_primitiveRoots n.pos).mpr hb⟩
  let s := (rootsOfUnityEquivOfPrimitiveRoots (algebraMap k κ).injective hb').symm
  have hs (ζ : rootsOfUnity (n : ℕ) κ) : algebraMap k κ (s ζ).val = (ζ.val : κ) :=
    rootsOfUnityEquivOfPrimitiveRoots_symm_apply (algebraMap k κ).injective hb' ζ
  let a (ζ : rootsOfUnity (n : ℕ) κ) := c (algebraMap k (RatFunc k) (s ζ).val)
  have ha (ζ : rootsOfUnity (n : ℕ) κ) : algebraMap X.functionField Ω (a ζ) = ι (ζ.val : κ) :=
    (hι (s ζ).val).trans (congrArg ι (hs ζ))
  have hz : algebraMap X.functionField Ω (c RatFunc.X) ≠ 0 :=
    (map_ne_zero (algebraMap X.functionField Ω)).mpr ((map_ne_zero c).mpr RatFunc.X_ne_zero)
  obtain ⟨hx, hroot⟩ := pointedCoverQuotient_root_scale_of_coordinate
    W x n hnκ ι _ hz a ha t χ hact hcoord
  refine ⟨hG, hx, s, hs, ?_⟩
  intro w γ
  have hX : C RatFunc.X ^ (n : ℕ) =
      algebraMap X.functionField W.left.functionField (c RatFunc.X) := by
    apply C.symm.injective
    rw [map_pow, C.symm_apply_apply, hC, ratFuncPowerHom_X]
  let β := finiteEtaleFiberPointFunctionFieldAlgHom W w
  have hβ : β (C RatFunc.X) ^ (n : ℕ) = algebraMap X.functionField Ω (c RatFunc.X) := by
    rw [← map_pow, hX, β.commutes]
  have h := congrArg C.symm (hroot w (C RatFunc.X) hβ γ)
  rwa [map_mul, C.symm_apply_apply, show a (χ (hx.symm ▸ γ)) =
    c (algebraMap k (RatFunc k) (s (χ (hx.symm ▸ γ))).val) from rfl,
    hC, (ratFuncPowerHom k n n.pos).commutes] at h

end AnabelianGeometry.KummerTheory
