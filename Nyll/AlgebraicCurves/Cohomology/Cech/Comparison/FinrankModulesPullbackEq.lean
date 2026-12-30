/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesOrderEmbedding
import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
import Nyll.SchemeTheory.Modules.OpenImmersionUnit
import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

/-!
# Čech cohomology ranks along a scheme isomorphism
-/

public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf pullbackLocalSection)

universe u

namespace AlgebraicGeometry.OModulePresheaf

noncomputable section

section PullbackSections

variable {R : Type u} [CommRing R] {P P' : Scheme.{u}}
  (π : P' ⟶ Spec (.of R)) (Φ : P ⟶ P') [IsIso Φ] (N : P'.Modules)

local notation "F" => toOModulePresheaf π N
local notation "G" => toOModulePresheaf (Φ ≫ π) (Functor.obj (Scheme.Modules.pullback Φ) N)

/-- Pulling back sections along a scheme isomorphism is linear over the base ring. -/
def pullbackSectionsEquiv (U : P'.Opens) :
    (F).obj U ≃ₗ[R] (G).obj (Φ ⁻¹ᵁ U) := LinearEquiv.ofBijective
  { toFun := fun x : (F).obj U => (show (G).obj (Φ ⁻¹ᵁ U) from pullbackLocalSection Φ x)
    map_add' := Scheme.Modules.pullbackLocalSection_add Φ
    map_smul' := by
      intro a x
      let τ : Γ(P', U) := (Scheme.TwoAffineOpenCover.algebraOfHom π U).algebraMap a
      let τ' : Γ(P, Φ ⁻¹ᵁ U) :=
        (Scheme.TwoAffineOpenCover.algebraOfHom (Φ ≫ π) (Φ ⁻¹ᵁ U)).algebraMap a
      let y : Γ(N, U) := x
      change pullbackLocalSection Φ (τ • y) = τ' • pullbackLocalSection Φ y
      have h := OModulePresheaf.appLE_algebraMap (π := π) Φ U a
      have hcoeff : Φ.app U τ = τ' := by
        rw [← Scheme.Hom.appLE_eq_app]
        exact h
      rw [Scheme.Modules.pullbackLocalSection_smul, hcoeff] }
  (Scheme.Modules.bijective_unit_app_of_le_opensRange Φ N U (by
    rw [Scheme.Hom.opensRange_of_isIso]
    exact le_top))

/-- The pullback equivalences commute with restriction to a smaller open. -/
theorem pullbackSectionsEquiv_res {U V : P'.Opens} (h : U ≤ V) (x : (F).obj V) :
    pullbackSectionsEquiv π Φ N U ((F).res h x) =
      (G).res ((Opens.map Φ.base).monotone h) (pullbackSectionsEquiv π Φ N V x) :=
  (Scheme.Modules.map_homOfLE_pullbackLocalSection Φ h x).symm



variable (K : P'.OrderedAffineCover)

private def restrictionEquiv {U V : P.Opens} (h : U = V) :
    (G).obj U ≃ₗ[R] (G).obj V where
  toFun := (G).res h.ge
  invFun := (G).res h.le
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := ((G).res_res h.le h.ge x).trans ((G).res_refl_apply U x)
  right_inv x := ((G).res_res h.ge h.le x).trans ((G).res_refl_apply V x)

private def chartSectionsEquiv {q : ℕ} (s : K.Idx q) :
    (F).obj (K.inter s) ≃ₗ[R] (G).obj ((K.preimage Φ).inter s) :=
  (pullbackSectionsEquiv π Φ N (K.inter s)).trans (restrictionEquiv π Φ N
    (K.preimage_inter Φ s).symm)

private def pullbackSectionsCochainEquiv (q : ℕ) :
    (F).cochain K q ≃ₗ[R] (G).cochain (K.preimage Φ) q where
  toFun x s := chartSectionsEquiv π Φ N K s (x s)
  invFun x s := (chartSectionsEquiv π Φ N K s).symm (x s)
  left_inv x := funext fun s => (chartSectionsEquiv π Φ N K s).symm_apply_apply (x s)
  right_inv x := funext fun s => (chartSectionsEquiv π Φ N K s).apply_symm_apply (x s)
  map_add' x y := funext fun s => map_add (chartSectionsEquiv π Φ N K s) (x s) (y s)
  map_smul' a x := funext fun s => map_smul (chartSectionsEquiv π Φ N K s) a (x s)

private theorem pullbackSectionsCochainEquiv_d (q : ℕ) (x : (F).cochain K q) :
    pullbackSectionsCochainEquiv π Φ N K (q + 1) ((F).d K q x) =
      (G).d (K.preimage Φ) q (pullbackSectionsCochainEquiv π Φ N K q x) := by
  funext s
  change (G).res (K.preimage_inter Φ s).le
      (pullbackSectionsEquiv π Φ N (K.inter s) ((F).d K q x s)) =
    (G).d (K.preimage Φ) q (pullbackSectionsCochainEquiv π Φ N K q x) s
  erw [OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul, map_zsmul, pullbackSectionsEquiv_res, OModulePresheaf.res_res]
  congr 1
  change _ = (G).res _ ((G).res _ (pullbackSectionsEquiv π Φ N _ (x (K.face s j))))
  erw [OModulePresheaf.res_res]
  rfl

end PullbackSections

/-- Pulling back an invertible module sheaf along a scheme isomorphism preserves its
Čech cohomology ranks. -/
theorem cechFinrank_ofModules_pullback_eq_of_isIso
    {R : Type u} [CommRing R] {P P' : Scheme.{u}}
    (π' : P' ⟶ Spec (CommRingCat.of R)) [IsSeparated π']
    (Φ : P ⟶ P') [IsIso Φ]
    (N : P'.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝔚 : P.OrderedAffineCover) (𝔚' : P'.OrderedAffineCover) (n : ℕ) :
    (toOModulePresheaf (Φ ≫ π') ((Scheme.Modules.pullback Φ).obj N)).cechFinrank 𝔚 n =
      (toOModulePresheaf π' N).cechFinrank 𝔚' n := by
  let G := toOModulePresheaf (Φ ≫ π') ((Scheme.Modules.pullback Φ).obj N)
  let F := toOModulePresheaf π' N
  let W := 𝔚'.preimage Φ
  have hq := isQuasicoherent_ofModules_of_locallyTrivial (Φ ≫ π')
    ((Scheme.Modules.pullback Φ).obj N) (hN.pullback Φ).exists_trivialization
  obtain ⟨⟨coverH0⟩, coverHSucc⟩ :=
    nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated (Φ ≫ π')
      ((Scheme.Modules.pullback Φ).obj N) hq 𝔚 W
  cases n with
  | zero =>
    rw [cechFinrank_zero, cechFinrank_zero]
    exact coverH0.finrank_eq.trans
      (LinearEquiv.cochainKernelEquiv (F.d 𝔚') (G.d W) (pullbackSectionsCochainEquiv π' Φ N 𝔚')
        (pullbackSectionsCochainEquiv_d π' Φ N 𝔚') 0).finrank_eq.symm
  | succ i =>
    rw [cechFinrank_succ, cechFinrank_succ]
    obtain ⟨coverEquiv⟩ := coverHSucc i
    exact coverEquiv.finrank_eq.trans
      (LinearEquiv.cochainQuotientEquiv (F.d 𝔚') (G.d W) (pullbackSectionsCochainEquiv π' Φ N 𝔚')
        (pullbackSectionsCochainEquiv_d π' Φ N 𝔚') i).finrank_eq.symm

end

end AlgebraicGeometry.OModulePresheaf
