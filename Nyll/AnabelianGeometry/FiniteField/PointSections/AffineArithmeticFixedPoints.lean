/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Frobenius.ArithmeticPrimeToFrobenius
public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittFrobenius
public import Nyll.ProCGroups.Abelian.PrimaryFixedDetection
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
public import Nyll.ProCGroups.Topologies.Conjugation
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Full Frobenius fixed vanishing for an actual affine curve

The native Artin–Schreier–Witt and finite Kummer arguments give fixed
vanishing on the two canonical residual quotients of the original geometric
abelianization. Their original quotient maps jointly detect every element,
so all primes are retained in the resulting fixed-vanishing theorem.

The final statement is on the actual geometric kernel of the first
arithmetic quotient. It accepts every lift with the specified original
Frobenius label. Both the abelianization comparison and its conjugation
compatibility are proved using the original quotient representatives.
-/

@[expose] public section

universe u v

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open CategoryTheory.Limits AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups.Cohomology ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.FiniteField

variable {k L : Type u} {F : Type v} [Field k] [Fintype k] [Field L] [Algebra k L]
  [IsSepClosure k L] [IsAlgClosed L] [Field F] [Algebra L F]
  [Algebra.EssFiniteType L F] [IsCurveOver L F]
  {C U : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : U ⟶ C) [IsIntegral U] [IsNormalIntegral U]
  [CompactSpace U] [QuasiSeparatedSpace U]
  [QuasiCompact (i ≫ c)] [QuasiSeparated (i ≫ c)]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "Y" => (Limits.pullback b (i ≫ c) : Scheme)

variable
  [IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) : Scheme)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) : Scheme)]
  [IsNormalIntegral
    (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) : Scheme)]
  [CompactSpace (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) : Scheme)]
  (M : CurveModel L F) (eC : M.C ≅ Limits.pullback c (specMap k L))
  (heC : eC.hom ≫ Limits.pullback.snd c (specMap k L) = M.toBase)
  (j : (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) : Scheme) ⟶ M.C)
  [IsOpenImmersion j] (hj : DenseRange j)
  (hproj : j ≫ eC.hom ≫ Limits.pullback.fst c (specMap k L) =
    Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) ≫ i)
  (hbase : j ≫ M.toBase =
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c))
  {Ω : Type u} [Field Ω]
  [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶
    (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) : Scheme))
  (p : ℕ) [Fact p.Prime]
  [CharP L p]
  (F₀ : Type u) [Field F₀]
  [Algebra k F₀]
  [Algebra F₀ Ω]
  [Algebra k Ω]
  [IsScalarTower k F₀ Ω]
  [Algebra L Ω]
  [IsScalarTower k L Ω]
  [IsSepClosure F₀ Ω]
  (j₀ : Spec (.of F₀) ⟶ U) [IsPreimmersion j₀]
  [IsDominant j₀]
  [QuasiCompact j₀]
  (hU : x ≫ Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) =
    Spec.map (CommRingCat.ofHom (algebraMap F₀ Ω)) ≫ j₀)
  (hL : x ≫ Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) =
    Spec.map (CommRingCat.ofHom (algebraMap L Ω)))

include heC hj hproj hbase p hU hL

/-- Every native positive Frobenius lift has trivial fixed subgroup on the
full topological abelianization of the actual affine geometric kernel.
The primary and prime-to-primary projections are the original canonical
ones, and the section-ring characteristic is derived from the structure map. -/
theorem affineGeometricAbelian_frobenius_fixed_eq_one
    (n : ℕ) (hn : n ≠ 0)
    (g : Aut (fiber (x ≫ Limits.pullback.snd b (i ≫ c))))
    (hg : arithmeticFundamentalGroupHom k L (i ≫ c) (x ≫ Limits.pullback.snd b (i ≫ c)) g =
      FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n) :
    let π := arithmeticFundamentalGroupHom k L (i ≫ c) (x ≫ Limits.pullback.snd b (i ≫ c))
    ∀ a : TopologicalAbelianization π.toMonoidHom.ker,
      TopologicalAbelianization.congr
        (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g) a = a →
      a = 1 := by
  intro π a ha
  let eval : Γ(Y, ⊤) →+* Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom.comp x.appTop.hom
  have : Nontrivial Γ(Y, ⊤) := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h
    exact zero_ne_one ((map_zero eval).symm.trans ((congrArg eval h).trans (map_one eval)))
  let coeff : L →+* Γ(Y, ⊤) := (Limits.pullback.fst b (i ≫ c)).appTop.hom.comp
    (Scheme.ΓSpecIso (.of L)).inv.hom
  have : CharP Γ(Y, ⊤) p := charP_of_injective_ringHom coeff.injective p
  have : TotallyDisconnectedSpace (TopologicalAbelianization π.toMonoidHom.ker) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π.toMonoidHom.ker)
      (Subgroup.isClosed_closedCommutator π.toMonoidHom.ker)
  let Cg := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g
  let Fg := TopologicalAbelianization.congr Cg
  apply fixed_eq_one_of_primary_primeTo_fixed_vanishing p
    (TopologicalAbelianization π.toMonoidHom.ker) Fg ?_ ?_ ha
  · intro q hq
    apply affineGeometricAbelianProP_frobenius_fixed_eq_one
      k L F₀ Ω U (i ≫ c) j₀ x p hU hL n hn g hg q
    have hmap : AbelianProPQuotient.map p
        (ContinuousMonoidHom.ofClass Cg) q =
        residualQuotientContinuousMulEquiv
          (ProCGroups.FiniteGroupClass.pGroup_hereditary p) Fg q := by
      obtain ⟨v, rfl⟩ := AbelianProPQuotient.surjective_mk p π.toMonoidHom.ker q
      rfl
    exact hmap.trans hq
  · exact arithmeticPrimeToAbelian_frobenius_fixed_eq_one
      c i M eC heC j hj hproj hbase x p F₀ j₀ hU hL n hn g hg

/-- On the actual first arithmetic quotient of an affine curve, every
element with a positive Frobenius label fixes only the identity in the
actual geometric kernel. The lift to the original arithmetic group and
the original conjugation comparison are constructed in the proof. -/
theorem affineArithmeticFirstKernel_frobenius_fixed_eq_one
    (n : ℕ) (hn : n ≠ 0) :
    let π := arithmeticFundamentalGroupHom k L (i ≫ c) (x ≫ Limits.pullback.snd b (i ≫ c))
    ∀ (g₁ : ArithmeticFirstQuotient π.toMonoidHom.ker),
      arithmeticFirstProjection π g₁ = FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n →
    ∀ a : (arithmeticFirstProjection π).toMonoidHom.ker,
      MulAut.conjNormal g₁ a = a → a = 1 := by
  intro π g₁ hg₁ a ha
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (arithmeticFirstKernel π.toMonoidHom.ker) g₁
  have hg : π g = FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n := hg₁
  let E := arithmeticFirstGeometricEquiv π
  let Fg := TopologicalAbelianization.congr
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g)
  have hE (v : TopologicalAbelianization π.toMonoidHom.ker) :
      E (Fg v) = MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker g) (E v) := by
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk π.toMonoidHom.ker v
    change arithmeticFirstGeometricEquiv π
        (TopologicalAbelianization.congr
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g)
            (TopologicalAbelianization.mk π.toMonoidHom.ker w)) = _
    rw [TopologicalAbelianization.congr_apply_mk,
      arithmeticFirstGeometricEquiv_apply_mk, arithmeticFirstGeometricEquiv_apply_mk]
    apply Subtype.ext
    change arithmeticFirstMk π.toMonoidHom.ker (g * w.val * g⁻¹) =
      arithmeticFirstMk π.toMonoidHom.ker g * arithmeticFirstMk π.toMonoidHom.ker w.val *
        (arithmeticFirstMk π.toMonoidHom.ker g)⁻¹
    rw [map_mul, map_mul, map_inv]
  have hfixed : Fg (E.symm a) = E.symm a := by
    apply E.injective
    rw [hE, E.apply_symm_apply]
    exact ha
  have htrivial := affineGeometricAbelian_frobenius_fixed_eq_one
    c i M eC heC j hj hproj hbase x p F₀ j₀ hU hL n hn g hg (E.symm a) hfixed
  have h := congrArg E htrivial
  rw [E.apply_symm_apply, map_one] at h
  exact h

end AnabelianGeometry.FiniteField
