/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.CartierCycleClass
public import Nyll.EtaleCohomology.Classical.CartierGenericUnitLocalSections
public import Nyll.EtaleCohomology.Classical.CartierGenericUnitSections
public import Nyll.EtaleCohomology.Classical.ZariskiH0Ext
public import Nyll.SchemeTheory.Divisors.CartierProducts
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Additivity of the original Cartier cycle class

The product ideal of two effective Cartier divisors has the product of
their actual local equations. Its section in the original generic-unit
quotient is their sum. Applying the original connecting homomorphisms
therefore proves additivity in H¹(Gm) and H²(μₙ), in any dimension.
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory Opposite

namespace EtaleCohomology

/-- Multiplication of actual nonzero regular equations is multiplication
of their original function-field units. -/
theorem openSectionRationalUnit_mul
    (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U]
    (f g : Γ(X, U)) (hf : f ≠ 0) (hg : g ≠ 0) :
    openSectionRationalUnit X U (f * g) (mul_ne_zero hf hg) =
      openSectionRationalUnit X U f hf * openSectionRationalUnit X U g hg := by
  apply Units.ext
  exact map_mul (X.germToFunctionField U).hom f g

/-- The original generic-unit quotient sends a product of local
equations to the sum of their actual classes. -/
theorem openSectionGenericUnitQuotient_mul
    (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U]
    (f g : Γ(X, U)) (hf : f ≠ 0) (hg : g ≠ 0) :
    openSectionGenericUnitQuotient X U (f * g) (mul_ne_zero hf hg) =
      openSectionGenericUnitQuotient X U f hf +
        openSectionGenericUnitQuotient X U g hg := by
  unfold openSectionGenericUnitQuotient
  rw [openSectionRationalUnit_mul X U f g hf hg]
  exact map_add (genericPointRationalUnitQuotientHom X ((opensToEtale X).obj U))
    (Additive.ofMul (openSectionRationalUnit X U f hf))
    (Additive.ofMul (openSectionRationalUnit X U g hg))

/-- The actual section attached to the product ideal is the sum of the
two original H⁰ classes. All local compatibility is proved from the
actual ideal-sheaf restriction maps. -/
theorem effectiveCartierGenericUnitH0_mul
    {X : Scheme.{u}} [IsIntegral X] (D E : Scheme.EffectiveCartierDivisor X) :
    effectiveCartierGenericUnitH0 ⟨D.val * E.val, D.property.mul E.property⟩ =
      effectiveCartierGenericUnitH0 D + effectiveCartierGenericUnitH0 E := by
  apply etaleAbelianH0_ext_zariski X (etaleGenericUnitQuotient X)
  intro x
  obtain ⟨U, hxU, f, hf, hD⟩ := D.property x
  obtain ⟨V, hxV, g, hg, hE⟩ := E.property x
  obtain ⟨W, hW, hxW, hWUV⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := U.val ⊓ V.val)
      (x := x) ⟨hxU, hxV⟩
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  have : Nonempty V.val := ⟨⟨x, hxV⟩⟩
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  have hf0 : f ≠ 0 := hf.ne_zero
  have hg0 : g ≠ 0 := hg.ne_zero
  let a : W ≤ U.val := hWUV.trans inf_le_left
  let b : W ≤ V.val := hWUV.trans inf_le_right
  let fW : Γ(X, W) := X.presheaf.map (homOfLE a).op f
  let gW : Γ(X, W) := X.presheaf.map (homOfLE b).op g
  have hfW : fW ≠ 0 := openSectionRestriction_ne_zero X a f hf0
  have hgW : gW ≠ 0 := openSectionRestriction_ne_zero X b g hg0
  have hDW : D.val.ideal ⟨W, hW⟩ = Ideal.span {fW} := by
    rw [← D.val.map_ideal (U := ⟨W, hW⟩) (V := U) a, hD,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hEW : E.val.ideal ⟨W, hW⟩ = Ideal.span {gW} := by
    rw [← E.val.map_ideal (U := ⟨W, hW⟩) (V := V) b, hE,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hDEW : (D.val * E.val).ideal ⟨W, hW⟩ = Ideal.span {fW * gW} := by
    change D.val.ideal ⟨W, hW⟩ * E.val.ideal ⟨W, hW⟩ = _
    rw [hDW, hEW, Ideal.span_singleton_mul_span_singleton]
  refine ⟨W, hxW, ?_⟩
  let hT := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  let ev : Sheaf.H.{u} (etaleGenericUnitQuotient X) 0 →+
      (etaleGenericUnitQuotient X).obj.obj (op ((opensToEtale X).obj W)) :=
    ((etaleGenericUnitQuotient X).obj.map
      (hT.from ((opensToEtale X).obj W)).op).hom.comp
        (Sheaf.H.equiv₀.{u} (etaleGenericUnitQuotient X) hT).toAddMonoidHom
  change ev (effectiveCartierGenericUnitH0 ⟨D.val * E.val, D.property.mul E.property⟩) =
    ev (effectiveCartierGenericUnitH0 D + effectiveCartierGenericUnitH0 E)
  have hprod : ev (effectiveCartierGenericUnitH0 ⟨D.val * E.val, D.property.mul E.property⟩) =
      openSectionGenericUnitQuotient X W (fW * gW) (mul_ne_zero hfW hgW) :=
    effectiveCartierGenericUnitH0_section
      ⟨D.val * E.val, D.property.mul E.property⟩ ⟨W, hW⟩ (fW * gW) (mul_ne_zero hfW hgW) hDEW
  have hsecD : ev (effectiveCartierGenericUnitH0 D) =
      openSectionGenericUnitQuotient X W fW hfW :=
    effectiveCartierGenericUnitH0_section D ⟨W, hW⟩ fW hfW hDW
  have hsecE : ev (effectiveCartierGenericUnitH0 E) =
      openSectionGenericUnitQuotient X W gW hgW :=
    effectiveCartierGenericUnitH0_section E ⟨W, hW⟩ gW hgW hEW
  exact hprod.trans
    ((openSectionGenericUnitQuotient_mul X W fW gW hfW hgW).trans
      ((congrArg₂
        (fun q r : (etaleGenericUnitQuotient X).obj.obj
          (op ((opensToEtale X).obj W)) => q + r) hsecD.symm hsecE.symm).trans
        (ev.map_add (effectiveCartierGenericUnitH0 D)
          (effectiveCartierGenericUnitH0 E)).symm))

/-- Additivity of the native generic-unit connecting class. -/
theorem effectiveCartierMultiplicativeGroupH1_mul
    {X : Scheme.{u}} [IsIntegral X] (D E : Scheme.EffectiveCartierDivisor X) :
    effectiveCartierMultiplicativeGroupH1 ⟨D.val * E.val, D.property.mul E.property⟩ =
      effectiveCartierMultiplicativeGroupH1 D +
        effectiveCartierMultiplicativeGroupH1 E := by
  let δ : Sheaf.H.{u} (etaleGenericUnitQuotient X) 0 →+
      Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 :=
    Sheaf.H.δ (etaleGenericUnitShortComplex_shortExact X) 0 1 rfl
  exact (congrArg δ (effectiveCartierGenericUnitH0_mul D E)).trans
    (δ.map_add (effectiveCartierGenericUnitH0 D) (effectiveCartierGenericUnitH0 E))

/-- Additivity of the original roots-of-unity Cartier class. -/
theorem effectiveCartierCycleClass_mul
    {X : Scheme.{u}} [IsIntegral X] (D E : Scheme.EffectiveCartierDivisor X)
    {n : ℕ} (hn : 0 < n) (hnX : IsUnit (n : Γ(X, ⊤))) :
    effectiveCartierCycleClass ⟨D.val * E.val, D.property.mul E.property⟩ hn hnX =
      effectiveCartierCycleClass D hn hnX + effectiveCartierCycleClass E hn hnX := by
  let δ : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+
      Sheaf.H.{u} (etaleRootsOfUnitySheaf X n) 2 :=
    Sheaf.H.δ (etaleKummerComplex_shortExact X hn hnX) 1 2 rfl
  exact (congrArg δ (effectiveCartierMultiplicativeGroupH1_mul D E)).trans
    (δ.map_add (effectiveCartierMultiplicativeGroupH1 D)
      (effectiveCartierMultiplicativeGroupH1 E))

end EtaleCohomology
