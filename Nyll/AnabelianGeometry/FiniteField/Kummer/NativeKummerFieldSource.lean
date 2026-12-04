/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Kummer.NativeKummerFirstQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource
public import Nyll.EtaleCohomology.Classical.KummerRootCover

/-!
# The original field-source action on native Kummer roots

The affine geometric point is the same one used by the original root cover.
The scalar-tower equality identifies the composite field source with that
point, and the canonical pointed fundamental-group map retains its literal
action on roots. Consequently equality in the original first quotient gives
equality on every actual root of the original unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.NativeKummer

variable (R F Ω : Type) [CommRing R] [Field F] [Field Ω]
  [Algebra R F] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
  [IsSepClosure F Ω] [IsSepClosed Ω]

variable (n : ℕ+) (a : Rˣ) (hn : IsUnit ((n : ℕ) : R))

/-- The actual field-source element acts on the native root coordinate by
the original field automorphism, including for disconnected covers. -/
theorem coordinate_affineFieldSource
    (σ : Gal(Ω/F))
    (z : (FiniteEtale.fiber (Spec.algebraMap R Ω)).obj (cover n a hn)) :
    coordinate n a hn Ω (affineFieldSourceHom R F Ω σ • z) =
      σ (coordinate n a hn Ω z) := by
  have hl := affineFieldSource_fiberLift R F Ω (cover n a hn) σ z
  have h := congrArg
    (fun t : Spec (.of Ω) ⟶ Spec (.of (EtaleCohomology.kummerRootAlgebra (n : ℕ) a)) =>
      (Spec.preimage t).hom (AdjoinRoot.root _)) hl
  change coordinate n a hn Ω (affineFieldSourceHom R F Ω σ • z) =
    (Spec.preimage (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (FiniteEtale.fiberObjEquivHom (Spec.algebraMap R Ω) (cover n a hn) z).left)).hom
        (AdjoinRoot.root _) at h
  let t := (FiniteEtale.fiberObjEquivHom (Spec.algebraMap R Ω) (cover n a hn) z).left
  have ht := Spec.preimage_comp (Spec.map (CommRingCat.ofHom σ.toRingHom)) t
  have hv := congrArg
    (fun f : CommRingCat.of (EtaleCohomology.kummerRootAlgebra (n : ℕ) a) ⟶
        CommRingCat.of Ω => f.hom (AdjoinRoot.root _)) ht
  have hm := congrArg
    (fun f : CommRingCat.of Ω ⟶ CommRingCat.of Ω =>
      f.hom ((Spec.preimage t).hom (AdjoinRoot.root _)))
    (Spec.preimage_map (CommRingCat.ofHom σ.toRingHom))
  exact h.trans (hv.trans hm)

variable (k : Type) [Field k] [Finite k] [Algebra k R] [Algebra k Ω]
  [IsScalarTower k R Ω]

/-- Matching original first-quotient images makes the two original field
automorphisms agree on each root; no comparison of root actions is assumed. -/
theorem root_eq_of_affineFieldSource_firstMk_eq
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (π : π₁ᵉᵗ(Spec.algebraMap R Ω) →ₜ* Γ)
    (σ τ : Gal(Ω/F))
    (heq : arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom R F Ω σ) =
      arithmeticFirstMk π.toMonoidHom.ker (affineFieldSourceHom R F Ω τ))
    (r : Ω) (hr : r ^ Nat.card kˣ = algebraMap R Ω (a : R)) : σ r = τ r := by
  let z := (rootEquiv (finiteDegree k) a (finiteDegree_isUnit k R) Ω).symm ⟨r, hr⟩
  have hz : coordinate (finiteDegree k) a (finiteDegree_isUnit k R) Ω z = r :=
    congrArg Subtype.val
      ((rootEquiv (finiteDegree k) a (finiteDegree_isUnit k R) Ω).apply_symm_apply ⟨r, hr⟩)
  have h := congrArg (coordinate (finiteDegree k) a (finiteDegree_isUnit k R) Ω)
    (smul_eq_of_arithmeticFirstMk_eq k R a Ω π
      (affineFieldSourceHom R F Ω σ) (affineFieldSourceHom R F Ω τ) heq z)
  rw [coordinate_affineFieldSource, coordinate_affineFieldSource, hz] at h
  exact h

end AnabelianGeometry.FiniteField.NativeKummer
