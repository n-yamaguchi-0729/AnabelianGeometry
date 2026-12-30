module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticCoverKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction

/-! # The geometric kernel of a chosen model over a finite constant field -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ProCGroups

namespace AlgebraicGeometry.FiniteEtale

universe u

variable (k E κ : Type u) [Field k] [Field E] [Field κ]
  [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
  [IsSepClosure k κ] [IsSepClosure E κ]
  {X W : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace W] [QuasiSeparatedSpace W]
  (c : X ⟶ Spec (.of k)) (d : W ⟶ Spec (.of E)) (a : W ⟶ X)

local notation "bX" => Spec.algebraMap k κ
local notation "bW" => Spec.algebraMap E κ
local notation "Xbar" => Limits.pullback bX c
local notation "Wbar" => Limits.pullback bW d
local notation "pX" => Limits.pullback.snd bX c
local notation "pW" => Limits.pullback.snd bW d

variable [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) c)]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap E κ) d)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap E κ) d)

/-- For the literal base change of a cover, the geometric covering subgroup
is exactly the geometric part of its original arithmetic subgroup. -/
theorem geometricCover_range_eq_original_preimage
    (ha : a ≫ c = d ≫ Spec.algebraMap k E)
    (b : Wbar ⟶ Xbar) (hb : b ≫ pX = pW ≫ a) :
    let y := z ≫ pW
    let x := (z ≫ b) ≫ pX
    let hpoint : y ≫ a = x := by
      change (z ≫ pW) ≫ a = (z ≫ b) ≫ pX
      rw [Category.assoc, Category.assoc, hb]
    ∀ (U : Subgroup π₁ᵉᵗ(x)) (e : π₁ᵉᵗ(y) ≃ₜ* U),
      (∀ g, (e g).val = pointedFundamentalGroupHom a y x hpoint g) →
      (fundamentalGroupHom b z).toMonoidHom.range =
        U.comap (fundamentalGroupHom pX (z ≫ b)).toMonoidHom := by
  intro y x hpoint U e he
  let v := z ≫ b
  let I := fundamentalGroupHom pX v
  let J := fundamentalGroupHom pW z
  let A := pointedFundamentalGroupHom a y x hpoint
  let K := fundamentalGroupHom b z
  have hcomm (s : π₁ᵉᵗ(z)) : I (K s) = A (J s) := by
    have hi := DFunLike.congr_fun (pointedFundamentalGroupHom_comp b pX z v x rfl rfl) s
    have hj := DFunLike.congr_fun (pointedFundamentalGroupHom_comp pW a z y x rfl hpoint) s
    have hcong (a₁ a₂ : Wbar ⟶ X) (h₁ : z ≫ a₁ = x) (h₂ : z ≫ a₂ = x)
        (h : a₁ = a₂) : pointedFundamentalGroupHom a₁ z x h₁ s =
          pointedFundamentalGroupHom a₂ z x h₂ s := by
      subst a₂
      rfl
    calc
      I (K s) = (pointedFundamentalGroupHom (b ≫ pX) z x _) s := hi
      _ = (pointedFundamentalGroupHom (pW ≫ a) z x _) s := hcong _ _ _ _ hb
      _ = A (J s) := hj.symm
  let EX := geometricFundamentalGroupKernelEquiv k κ X c v
  let EW := geometricFundamentalGroupKernelEquiv E κ W d z
  have hX (s : π₁ᵉᵗ(v)) : (EX s).val = I s :=
    geometricFundamentalGroupKernelEquiv_apply k κ X c v s
  have hW (s : π₁ᵉᵗ(z)) : (EW s).val = J s :=
    geometricFundamentalGroupKernelEquiv_apply E κ W d z s
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    change I (K t) ∈ U
    rw [hcomm, ← he]
    exact (e (J t)).property
  · intro hs
    let g := e.symm ⟨I s, hs⟩
    have hg : A g = I s := (he g).symm.trans
      (congrArg (fun t : U => t.val) (e.apply_symm_apply ⟨I s, hs⟩))
    have hpg : arithmeticFundamentalGroupHom E κ d y g = 1 := by
      apply (arithmeticCover_pointed_ker_iff k E κ c d a ha y x hpoint g).mpr
      change arithmeticFundamentalGroupHom k κ c x (A g) = 1
      rw [hg, ← hX]
      exact (EX s).property
    obtain ⟨t, ht⟩ := EW.surjective ⟨g, hpg⟩
    have hJt : J t = g := (hW t).symm.trans (congrArg Subtype.val ht)
    refine ⟨t, EX.injective (Subtype.ext ?_)⟩
    change (EX (K t)).val = (EX s).val
    rw [hX, hX, hcomm, hJt, hg]

/-- The same image formula at the specified original arithmetic and
geometric points of the selected cover. -/
theorem pointedGeometricCover_range_eq_original_preimage
    (ha : a ≫ c = d ≫ Spec.algebraMap k E)
    (b : Wbar ⟶ Xbar) (hb : b ≫ pX = pW ≫ a)
    (y : Spec (.of Ω) ⟶ W) (xg : Spec (.of Ω) ⟶ Xbar) (x : Spec (.of Ω) ⟶ X)
    (hy : z ≫ pW = y) (hg : z ≫ b = xg) (hx : xg ≫ pX = x) (ha₀ : y ≫ a = x)
    (U : Subgroup π₁ᵉᵗ(x)) (e : π₁ᵉᵗ(y) ≃ₜ* U)
    (he : ∀ g, (e g).val = pointedFundamentalGroupHom a y x ha₀ g) :
    (pointedFundamentalGroupHom b z xg hg).toMonoidHom.range =
      U.comap (pointedFundamentalGroupHom pX xg x hx).toMonoidHom := by
  subst y
  subst xg
  cases hx
  exact geometricCover_range_eq_original_preimage k E κ c d a z ha b hb U e he

end AlgebraicGeometry.FiniteEtale
