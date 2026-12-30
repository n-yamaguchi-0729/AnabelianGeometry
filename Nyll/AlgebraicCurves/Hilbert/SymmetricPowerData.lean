/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Reindexing fibre powers and quotients by finite groups

Reindexing a limiting cone gives a second limiting cone on the same
diagram. Uniqueness supplies the automorphism, including its inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (c : X ⟶ S) (r : ℕ)

/-- Fibre power indexed by the first r natural numbers. -/
noncomputable abbrev finFibrePow :=
  widePullback S (fun _ : Fin r => X) (fun _ => c)

namespace finFibrePow

/-- Projection to the indicated factor. -/
noncomputable abbrev proj (i : Fin r) := WidePullback.π (fun _ : Fin r => c) i

/-- Structure morphism of the fibre power. -/
noncomputable abbrev toBase := WidePullback.base (fun _ : Fin r => c)

@[reassoc]
theorem proj_comp (i : Fin r) : proj c r i ≫ c = toBase c r := WidePullback.π_arrow _ _

/-- Cone formed by the coordinate projections. -/
noncomputable abbrev powerCone : WidePullbackCone (fun _ : Fin r => c) :=
  limit.cone (WidePullbackShape.wideCospan S (fun _ : Fin r => X) (fun _ => c))

/-- Cone obtained by permuting the factors. -/
noncomputable def reindexed (σ : Equiv.Perm (Fin r)) :
    IsLimit (WidePullbackCone.reindex (powerCone c r) σ.symm) :=
  (WidePullbackCone.reindexIsLimitEquiv (powerCone c r) σ.symm).symm (limit.isLimit _)

/-- Automorphism induced by reindexing. -/
noncomputable def permAut (σ : Equiv.Perm (Fin r)) : Aut (finFibrePow c r) :=
  ⟨(reindexed c r σ).conePointUniqueUpToIso
    (limit.isLimit (WidePullbackShape.wideCospan S (fun _ : Fin r => X) (fun _ => c)))⟩

/-- Underlying map of the permutation automorphism. -/
noncomputable abbrev permHom (σ : Equiv.Perm (Fin r)) := (permAut c r σ).asIso.hom

@[reassoc]
theorem permHom_proj (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    permHom c r σ ≫ proj c r i = proj c r (σ⁻¹ i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (reindexed c r σ)
    (limit.isLimit (WidePullbackShape.wideCospan S (fun _ : Fin r => X) (fun _ => c))) (some i)

@[reassoc]
theorem permHom_toBase (σ : Equiv.Perm (Fin r)) :
    permHom c r σ ≫ toBase c r = toBase c r :=
  IsLimit.conePointUniqueUpToIso_hom_comp (reindexed c r σ)
    (limit.isLimit (WidePullbackShape.wideCospan S (fun _ : Fin r => X) (fun _ => c))) none

/-- Permutation action on the fibre power. -/
noncomputable def permAct : Equiv.Perm (Fin r) →* Aut (finFibrePow c r) :=
  MonoidHom.mk' (permAut c r) fun σ τ => by
    refine Aut.ext (Iso.ext ?_)
    change permHom c r (σ * τ) = permHom c r τ ≫ permHom c r σ
    apply WidePullback.hom_ext
    · intro i
      change permHom c r (σ * τ) ≫ proj c r i = (permHom c r τ ≫ permHom c r σ) ≫ proj c r i
      simp only [Category.assoc, permHom_proj, mul_inv_rev, Equiv.Perm.mul_apply]
    · change permHom c r (σ * τ) ≫ toBase c r = (permHom c r τ ≫ permHom c r σ) ≫ toBase c r
      simp only [Category.assoc, permHom_toBase]

theorem permAct_hom (σ : Equiv.Perm (Fin r)) : (permAct c r σ).asIso.hom = permHom c r σ := rfl

theorem permAct_inv (σ : Equiv.Perm (Fin r)) : (permAct c r σ).asIso.inv = permHom c r σ⁻¹ := by
  exact congrArg (fun f : Aut (finFibrePow c r) => f.asIso.hom) (map_inv (permAct c r) σ).symm

theorem permHom_one : permHom c r 1 = 𝟙 _ := by
  exact congrArg (fun f : Aut (finFibrePow c r) => f.asIso.hom) (map_one (permAct c r))

theorem permHom_mul (σ τ : Equiv.Perm (Fin r)) :
    permHom c r (σ * τ) = permHom c r τ ≫ permHom c r σ := by
  exact congrArg (fun f : Aut (finFibrePow c r) => f.asIso.hom) (map_mul (permAct c r) σ τ)

@[reassoc]
theorem permAct_hom_proj (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (permAct c r σ).asIso.hom ≫ proj c r (σ i) = proj c r i :=
  (permHom_proj c r σ (σ i)).trans (congrArg (proj c r) (σ.symm_apply_apply i))

@[reassoc]
theorem permAct_hom_toBase (σ : Equiv.Perm (Fin r)) :
    (permAct c r σ).asIso.hom ≫ toBase c r = toBase c r := permHom_toBase c r σ

end finFibrePow

theorem le_preimage_of_comp_eq (g : X ⟶ X) (q : X ⟶ S) (h : g ≫ q = q)
    (V : S.Opens) : q ⁻¹ᵁ V ≤ g ⁻¹ᵁ (q ⁻¹ᵁ V) :=
  le_of_eq ((congrArg (fun f : X ⟶ S => f ⁻¹ᵁ V) h).symm)

/-- Point orbits and invariant functions characterize the quotient. -/
structure FiniteOrbitQuotient {G : Type*} [Group G] (ρ : G →* Aut X) where
  /-- Scheme representing the orbit space. -/
  Csym : Scheme.{u}
  /-- Quotient morphism. -/
  π : X ⟶ Csym
  /-- Finiteness of the quotient map. -/
  isFinite_π : IsFinite π
  /-- Every point has a representative. -/
  surjective_π : Surjective π
  /-- The action preserves the quotient map. -/
  permAct_comp_π : ∀ g, (ρ g).asIso.hom ≫ π = π
  /-- Fibres are precisely the orbits. -/
  π_apply_eq_iff : ∀ x y : X, π x = π y ↔ ∃ g, (ρ g).asIso.hom x = y
  /-- Pullback of sections detects equality. -/
  app_injective : ∀ U, Function.Injective (π.app U)
  /-- Exactly the invariant sections descend. -/
  range_app : ∀ U, Set.range (π.app U) =
    {s | ∀ g, (ρ g).asIso.hom.appLE (π ⁻¹ᵁ U) (π ⁻¹ᵁ U)
      (le_preimage_of_comp_eq _ π (permAct_comp_π g) U) s = s}

end AlgebraicGeometry

namespace AlgebraicCurve

open AlgebraicGeometry

/-- The orbit quotient together with its curve-specific chart and smoothness conditions. -/
structure SymmetricPowerPackage {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of k)) (r : ℕ)
    extends FiniteOrbitQuotient (finFibrePow.permAct c r) where
  /-- Structure morphism of the symmetric power. -/
  csym : Csym ⟶ Spec (CommRingCat.of k)
  /-- The quotient map is defined over the base. -/
  π_comp_csym : π ≫ csym = finFibrePow.toBase c r
  /-- Integrality of the symmetric power. -/
  integral : IsIntegral Csym
  /-- Smoothness in the expected relative dimension. -/
  smooth : SmoothOfRelativeDimension r csym
  /-- Properness over the base field. -/
  proper : IsProper csym
  /-- Affine chart induced by a common affine neighbourhood of all coordinates. -/
  exists_affine_chart : ∀ U : C.Opens, IsAffineOpen U →
    ∃ V : Csym.Opens, IsAffineOpen V ∧ π ⁻¹ᵁ V = ⨅ i, (finFibrePow.proj c r i) ⁻¹ᵁ U

end AlgebraicCurve
