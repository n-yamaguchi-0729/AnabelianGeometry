/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.OpenPrimeToFrobenius
public import Nyll.EtaleFundamentalGroups.Cohomology.GroupCharacterTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusSourceLift
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Prime-to-characteristic fixed vanishing on the actual arithmetic kernel

The source comparison identifies the actual scheme pullback with inverse
conjugation by its native arithmetic lift. Original finite characters then
transfer the constructed geometric H¹ bound to the literal arithmetic
kernel. The final statement uses the actual residual quotient of its full
topological abelianization and the induced original conjugation action.

Every native lift of every positive Frobenius power is allowed. Its source
square is supplied from its original arithmetic label. The compactification
may have empty boundary, so the same theorem covers proper and open curves.
-/

@[expose] public section

universe u v

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open CategoryTheory.Limits AlgebraicCurve AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Cohomology
open AnabelianGeometry.WeightFiltration ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.FiniteField

variable {k L : Type u} {F : Type v} [Field k] [Fintype k] [Field L] [Algebra k L]
  [IsSepClosure k L] [IsAlgClosed L] [Field F] [Algebra L F]
  [Algebra.EssFiniteType L F] [IsCurveOver L F]
  {C U : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (i : U ⟶ C) [CompactSpace U] [QuasiSeparatedSpace U]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "Y" => pullback b (i ≫ c)

variable [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c))]
  [CompactSpace ((pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c)) : Scheme)]
  (M : CurveModel L F) (eC : M.C ≅ pullback c (specMap k L))
  (heC : eC.hom ≫ pullback.snd c (specMap k L) = M.toBase)
  (j : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c)) ⟶ M.C)
  [IsOpenImmersion j] (hj : DenseRange j)
  (hproj : j ≫ eC.hom ≫ pullback.fst c (specMap k L) =
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c) ≫ i)
  (hbase : j ≫ M.toBase = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) (i ≫ c))
  (p : ℕ) [Fact p.Prime] [CharP L p]

include heC hj hproj hbase

/-- A genuine source square gives fixed vanishing on the original
arithmetic kernel's canonical prime-to-p abelian quotient. The geometric
comparison and every finite H¹ supplier are constructed in the proof. -/
theorem arithmeticPrimeToAbelian_sourceFrobenius_fixed_eq_one
    (n : ℕ) (hn : n ≠ 0)
    (e : Spec (.of Ω) ≅ Spec (.of Ω))
    (hpoint : e.hom ≫ x = x ≫
      (coefficientBaseChangeIso k L (i ≫ c)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)).hom) :
    let π := arithmeticFundamentalGroupHom k L (i ≫ c) (x ≫ pullback.snd b (i ≫ c))
    let hz : e.hom ≫ (x ≫ pullback.snd b (i ≫ c)) = x ≫ pullback.snd b (i ≫ c) := by
      rw [← Category.assoc, hpoint, Category.assoc, coefficientBaseChangeIso_hom_snd]
    let g : Aut (fiber (x ≫ pullback.snd b (i ≫ c))) :=
      ⟨fiberSourceIso (x ≫ pullback.snd b (i ≫ c)) e ≪≫ eqToIso (congrArg fiber hz)⟩
    ∀ a : TopologicalAbelianization π.toMonoidHom.ker ⧸
        proCResidualCore (ProCGroups.FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ))
          (TopologicalAbelianization π.toMonoidHom.ker),
      residualQuotientContinuousMulEquiv
        (ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).hereditary
        (TopologicalAbelianization.congr
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g)) a = a →
      a = 1 := by
  intro π hz g a ha
  let θ := (coefficientBaseChangeIso k L (i ≫ c)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)).hom
  obtain ⟨v, rfl⟩ := primeToAbelianMk_surjective p π.toMonoidHom.ker a
  let E := geometricFundamentalGroupKernelEquiv k L U (i ≫ c) x
  let z := E.symm v
  let s := fiberSourceIso x e
  let t := pullbackFiberIso θ x ≪≫ eqToIso (congrArg fiber hpoint.symm) ≪≫ s.symm
  let Cθ := autHomOfCompIso (FiniteEtale.pullback θ) t
  let Cpos := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g
  let Cneg := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹
  change primeToAbelianMk p π.toMonoidHom.ker (Cpos v) =
    primeToAbelianMk p π.toMonoidHom.ker v at ha
  have hcancel : Cneg (Cpos v) = v := by
    apply Subtype.ext
    change g⁻¹ * (g * v.val * g⁻¹) * (g⁻¹)⁻¹ = v.val
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have hE (w : π.toMonoidHom.ker) : Cθ (E.symm w) = E.symm (Cneg w) :=
    geometricKernelEquiv_sourcePullback k L U (i ≫ c) x e θ
      (coefficientBaseChangeIso_hom_snd k L (i ≫ c)
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)) hpoint w
  obtain ⟨N, hN, hbound⟩ := exists_openFiniteKummerH1_invariant_annihilator
    c i M eC heC j hj hproj hbase n hn
  have hpow : primeToAbelianMk p (Aut (fiber x)) z ^ N = 1 := by
    rw [← map_pow]
    apply (primeToAbelianMk_eq_one_iff_unit_roots_characters p L (z ^ N)).mpr
    intro m hm top disc χ
    let A := AddCommGrpCat.of (Additive (rootsOfUnity (m : ℕ) L))
    have hinvariant (a : FiniteKummerH1 L Y m) :
        finiteKummerH1UnitEvaluation L m x z (constantCohomologyPullback θ A 1 a) =
          finiteKummerH1UnitEvaluation L m x z a := by
      let ψ : Aut (fiber x) →ₜ* rootsOfUnity (m : ℕ) L := h1Character A x a
      let δ := ψ.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm)
      let δ' := δ.comp (ContinuousMonoidHom.toContinuousMonoidHom Cneg)
      have hδ' := unit_roots_character_eq_of_primeToAbelianMk_eq p L m hm δ' ha
      change δ (Cneg (Cpos v)) = δ (Cneg v) at hδ'
      have hδ : δ (Cneg v) = δ v := hδ'.symm.trans (congrArg δ hcancel)
      have hnat := DFunLike.congr_fun (h1Character_pointedSchemePullback θ A x x t a) z
      change ψ (Cθ z) = h1Character A x (constantCohomologyPullback θ A 1 a) z at hnat
      exact congrArg (fun w : rootsOfUnity (m : ℕ) L => Additive.ofMul w.val)
        (hnat.symm.trans ((congrArg ψ (hE v)).trans hδ))
    obtain ⟨a, hχ⟩ := h1Character_surjective A x χ
    have hu := hbound m hm (finiteKummerH1UnitEvaluation L m x z) hinvariant a
    change (h1Character A x a z : rootsOfUnity (m : ℕ) L).val ^ N = 1 at hu
    rw [hχ] at hu
    apply Subtype.ext
    change (χ (z ^ N) : rootsOfUnity (m : ℕ) L).val = 1
    rw [map_pow]
    exact hu
  have hzgeom : primeToAbelianMk p (Aut (fiber x)) z = 1 := by
    let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
    apply primeToAbelianMk_eq_one_of_pow_of_kummer_reductions L p x ?_ z N hN hpow
    intro m d hm hd
    apply openFiniteKummerH1Reduce_surjective M m d j hj hm ?_ x
    simpa only [PNat.mul_coe, Nat.cast_mul] using hm.mul hd
  let QE := residualQuotientContinuousMulEquiv
    (ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).hereditary
    (TopologicalAbelianization.congr E)
  have hq := congrArg QE hzgeom
  rw [map_one] at hq
  change primeToAbelianMk p π.toMonoidHom.ker (E (E.symm v)) = 1 at hq
  rw [E.apply_symm_apply] at hq
  exact hq

/-- For the literal arithmetic projection, every native positive Frobenius
lift has trivial fixed subgroup on the canonical prime-to-p quotient of its
full geometric abelianization. No source-action or comparison is assumed. -/
theorem arithmeticPrimeToAbelian_frobenius_fixed_eq_one
    (F₀ : Type u) [Field F₀] [Algebra k F₀]
    [Algebra F₀ Ω] [Algebra k Ω] [IsScalarTower k F₀ Ω]
    [Algebra L Ω] [IsScalarTower k L Ω] [IsSepClosure F₀ Ω]
    [IsIntegral U] [IsNormalIntegral U]
    (j₀ : Spec (.of F₀) ⟶ U) [IsPreimmersion j₀] [IsDominant j₀] [QuasiCompact j₀]
    (hU : x ≫ pullback.snd b (i ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap F₀ Ω)) ≫ j₀)
    (hL : x ≫ pullback.fst b (i ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (n : ℕ) (hn : n ≠ 0)
    (g : Aut (fiber (x ≫ pullback.snd b (i ≫ c))))
    (hg : arithmeticFundamentalGroupHom k L (i ≫ c) (x ≫ pullback.snd b (i ≫ c)) g =
      FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n) :
    let π := arithmeticFundamentalGroupHom k L (i ≫ c) (x ≫ pullback.snd b (i ≫ c))
    ∀ a : TopologicalAbelianization π.toMonoidHom.ker ⧸
        proCResidualCore (ProCGroups.FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ))
          (TopologicalAbelianization π.toMonoidHom.ker),
      residualQuotientContinuousMulEquiv
        (ProCGroups.FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).hereditary
        (TopologicalAbelianization.congr
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g)) a = a →
      a = 1 := by
  intro π
  obtain ⟨ρ, hpoint, hρg⟩ := exists_nativeFrobeniusPowerSourceSquare
    k L F₀ Ω (i ≫ c) j₀ x hU hL n g hg
  let e := Scheme.Spec.mapIso ρ.toRingEquiv.toCommRingCatIso.op
  have h := arithmeticPrimeToAbelian_sourceFrobenius_fixed_eq_one
    c i M eC heC j hj hproj hbase x p n hn e hpoint
  exact hρg ▸ h

end AnabelianGeometry.FiniteField
