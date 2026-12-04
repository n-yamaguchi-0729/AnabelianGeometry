/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.AffineWittUniverseCohomology
public import Nyll.EtaleFundamentalGroups.Cohomology.GroupCharacterTransport
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusSourceLift
public import Nyll.ProCGroups.Abelian.CharacterFixedQuotients
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP
public import Nyll.ProCGroups.Topologies.Conjugation

/-!
# Frobenius differences on the original affine geometric kernel

Every positive coefficient Frobenius difference is surjective on the actual
finite prime-power H¹ of the geometric affine scheme. The original pointed
source square identifies this with inverse arithmetic conjugation on the
literal geometric kernel. Generic-source surjectivity realizes every native
arithmetic Frobenius lift, so the final statement is independent of lift
choices and contains no character-action comparison hypothesis.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace EtaleFundamentalGroups.Cohomology

section Cohomology

variable (k L : Type) [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L] [IsAlgClosed L]
  {X : Scheme} (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "Y" => (Limits.pullback b f : Scheme)

variable [IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  (p : ℕ) [Fact p.Prime]
  [Nontrivial Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤)]
  [CharP Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤) p]

/-- On the actual affine geometric base change, every positive Frobenius
pullback minus identity is surjective on every finite prime-power H¹. -/
theorem affineWittCohomology_frobenius_sub_id_surjective
    (n : ℕ) (hn : n ≠ 0) (m : ℕ) :
    Function.Surjective (fun c : Sheaf.H.{0}
        ((constantSheaf (Y).smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of.{0} (ZMod (p ^ m)))) 1 =>
      constantCohomologyPullback (coefficientBaseChangeIso k L f
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)).hom
          (AddCommGrpCat.of.{0} (ZMod (p ^ m))) 1 c - c) := by
  let Ω := SeparableClosure (Y).functionField
  let r : Γ(Y, ⊤) →+* (Y).functionField :=
    (Scheme.ΓSpecIso (Y).functionField).hom.hom.comp
      ((Y).fromSpecStalk (genericPoint Y)).appTop.hom
  have : CharP (Y).functionField p :=
    charP_of_injective_ringHom
      (r.comp (ZMod.castHom (dvd_refl p) Γ(Y, ⊤))).injective p
  have : CharP Ω p :=
    charP_of_injective_algebraMap (algebraMap (Y).functionField Ω).injective p
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  exact affineWittCohomology_pullback_sub_id_surjective Y Ω p m
    (coefficientBaseChangeIso k L f (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n))
    (coefficientBaseChangeFrobenius_witt_sub_id_surjective k L f p n hn m)

end Cohomology

section LiftedCohomology

variable (k L : Type u) [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L] [IsAlgClosed L]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))
local notation "Y" => (Limits.pullback b f : Scheme)

variable [IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  (p : ℕ) [Fact p.Prime]
  [Nontrivial Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤)]
  [CharP Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤) p]

/-- On the actual affine geometric base change, every positive Frobenius
pullback minus identity is surjective on every finite prime-power H¹. -/
theorem affineWittLiftedCohomology_frobenius_sub_id_surjective
    (n : ℕ) (hn : n ≠ 0) (m : ℕ) :
    Function.Surjective (fun c : affineWittLiftedH1 Y p m =>
      constantCohomologyPullback (coefficientBaseChangeIso k L f
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)).hom
          (affineWittLiftedCoefficient p m) 1 c - c) := by
  let Ω := SeparableClosure (Y).functionField
  let r : Γ(Y, ⊤) →+* (Y).functionField :=
    (Scheme.ΓSpecIso (Y).functionField).hom.hom.comp
      ((Y).fromSpecStalk (genericPoint Y)).appTop.hom
  have : CharP (Y).functionField p :=
    charP_of_injective_ringHom
      (r.comp (ZMod.castHom (dvd_refl p) Γ(Y, ⊤))).injective p
  have : CharP Ω p :=
    charP_of_injective_algebraMap (algebraMap (Y).functionField Ω).injective p
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  exact affineWittLiftedCohomology_pullback_sub_id_surjective Y Ω p m
    (coefficientBaseChangeIso k L f (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n))
    (coefficientBaseChangeFrobenius_witt_sub_id_surjective k L f p n hn m)

end LiftedCohomology

section SourceAction

variable (k L : Type u) [Field k] [Fintype k] [Field L] [Algebra k L]
  [IsSepClosure k L] [IsAlgClosed L]
  (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable [IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))
  (p : ℕ) [Fact p.Prime]
  [Nontrivial Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤)]
  [CharP Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤) p]

/-- The original source-induced positive coefficient Frobenius has a
surjective character difference on the literal arithmetic geometric kernel.
The inverse conjugation convention is forced by actual scheme pullback. -/
theorem affineWittCharacter_sourceFrobeniusDifference_surjective
    (n : ℕ) (hn : n ≠ 0) (m : ℕ)
    (e : Spec (.of Ω) ≅ Spec (.of Ω))
    (hpoint : e.hom ≫ x = x ≫
      (coefficientBaseChangeIso k L f (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)).hom) :
    let π := arithmeticFundamentalGroupHom k L f (x ≫ Limits.pullback.snd b f)
    let hz : e.hom ≫ (x ≫ Limits.pullback.snd b f) = x ≫ Limits.pullback.snd b f := by
      rw [← Category.assoc, hpoint, Category.assoc,
        coefficientBaseChangeIso_hom_snd]
    let g : Aut (fiber (x ≫ Limits.pullback.snd b f)) :=
      ⟨fiberSourceIso (x ≫ Limits.pullback.snd b f) e ≪≫ eqToIso (congrArg fiber hz)⟩
    Function.Surjective
      (fun χ : π.toMonoidHom.ker →ₜ* Multiplicative (ZMod (p ^ m)) =>
        χ.comp (ContinuousMonoidHom.toContinuousMonoidHom
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹)) / χ) := by
  intro π hz g
  let θ := (coefficientBaseChangeIso k L f
    (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)).hom
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  let A := affineWittLiftedCoefficient.{u} p m
  let E := geometricFundamentalGroupKernelEquiv k L X f x
  let s := fiberSourceIso x e
  let t := pullbackFiberIso θ x ≪≫ eqToIso (congrArg fiber hpoint.symm) ≪≫ s.symm
  let C := autHomOfCompIso (FiniteEtale.pullback θ) t
  let F := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹
  have hE (v : π.toMonoidHom.ker) : C (E.symm v) = E.symm (F v) :=
    geometricKernelEquiv_sourcePullback k L X f x e θ
      (coefficientBaseChangeIso_hom_snd k L f
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)) hpoint v
  intro χ
  let δ := χ.comp (ContinuousMonoidHom.toContinuousMonoidHom E)
  obtain ⟨c, hc⟩ := (affineWittH1NativeCharacterEquiv x p m).surjective (Additive.ofMul δ)
  obtain ⟨d, hd⟩ := affineWittLiftedCohomology_frobenius_sub_id_surjective k L f p n hn m c
  let ψ := (affineWittH1NativeCharacterEquiv x p m d).toMul
  refine ⟨ψ.comp (ContinuousMonoidHom.toContinuousMonoidHom E.symm), ?_⟩
  apply ContinuousMonoidHom.ext
  intro v
  have hnaturality := affineWittH1NativeCharacterEquiv_pointedPullback
    x p m θ t d (E.symm v)
  change ψ (C (E.symm v)) =
    (affineWittH1NativeCharacterEquiv x p m (constantCohomologyPullback θ A 1 d)).toMul
      (E.symm v) at hnaturality
  have hdiff := congrArg (affineWittH1NativeCharacterEquiv x p m) hd
  rw [map_sub] at hdiff
  have heval := congrArg
    (fun z : Additive (Aut (fiber x) →ₜ* Multiplicative (ZMod (p ^ m))) =>
      z.toMul (E.symm v)) hdiff
  change (affineWittH1NativeCharacterEquiv x p m
      (constantCohomologyPullback θ A 1 d)).toMul (E.symm v) /
    ψ (E.symm v) = (affineWittH1NativeCharacterEquiv x p m c).toMul (E.symm v) at heval
  change ψ (E.symm (F v)) / ψ (E.symm v) = χ v
  rw [← hE]
  exact (congrArg (fun z : Multiplicative (ZMod (p ^ m)) => z / ψ (E.symm v))
    hnaturality).trans (heval.trans
      ((congrArg (fun z : Additive (Aut (fiber x) →ₜ* Multiplicative (ZMod (p ^ m))) =>
        z.toMul (E.symm v)) hc).trans (congrArg χ (E.apply_symm_apply v))))

end SourceAction

section NativeFrobenius

variable (k L F Ω : Type u) [Field k] [Fintype k] [Field L] [Field F] [Field Ω]
  [Algebra k L] [IsSepClosure k L] [IsAlgClosed L]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]
  [IsSepClosure F Ω] [IsSepClosed Ω]
  (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X]
  [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k L))

variable [IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  [IsNormalIntegral (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)]
  (j : Spec (.of F) ⟶ X) [IsPreimmersion j] [IsDominant j] [QuasiCompact j]
  (x : Spec (.of Ω) ⟶ (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f))
  (p : ℕ) [Fact p.Prime]
  [Nontrivial Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤)]
  [CharP Γ((Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k L))) f), ⊤) p]

/-- Every native lift of every positive Frobenius power has surjective
inverse-conjugation difference on all actual geometric p-power characters.
The generic and coefficient equalities only identify the original point;
the source lift and action square are proved from its native arithmetic label. -/
theorem affineWittCharacter_frobeniusDifference_surjective
    (hX : x ≫ Limits.pullback.snd b f =
      Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ j)
    (hL : x ≫ Limits.pullback.fst b f =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (n : ℕ) (hn : n ≠ 0)
    (g : Aut (fiber (x ≫ Limits.pullback.snd b f)))
    (hg : arithmeticFundamentalGroupHom k L f (x ≫ Limits.pullback.snd b f) g =
      FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n)
    (m : ℕ) :
    let π := arithmeticFundamentalGroupHom k L f (x ≫ Limits.pullback.snd b f)
    Function.Surjective
      (fun χ : π.toMonoidHom.ker →ₜ* Multiplicative (ZMod (p ^ m)) =>
        χ.comp (ContinuousMonoidHom.toContinuousMonoidHom
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹)) / χ) := by
  intro π
  obtain ⟨ρ, hpoint, hρg⟩ := exists_nativeFrobeniusPowerSourceSquare
    k L F Ω f j x hX hL n g hg
  let e := Scheme.Spec.mapIso ρ.toRingEquiv.toCommRingCatIso.op
  have h := affineWittCharacter_sourceFrobeniusDifference_surjective
    k L X f x p n hn m e hpoint
  exact hρg ▸ h

/-- The actual maximal abelian pro-p geometric quotient has no nonidentity
fixed point under any native positive arithmetic Frobenius power. -/
theorem affineGeometricAbelianProP_frobenius_fixed_eq_one
    (hX : x ≫ Limits.pullback.snd b f =
      Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ≫ j)
    (hL : x ≫ Limits.pullback.fst b f =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (n : ℕ) (hn : n ≠ 0)
    (g : Aut (fiber (x ≫ Limits.pullback.snd b f)))
    (hg : arithmeticFundamentalGroupHom k L f (x ≫ Limits.pullback.snd b f) g =
      FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ n) :
    let π := arithmeticFundamentalGroupHom k L f (x ≫ Limits.pullback.snd b f)
    ∀ a : ProCGroups.Abelian.AbelianProPQuotient p π.toMonoidHom.ker,
      ProCGroups.Abelian.AbelianProPQuotient.map p
        (ContinuousMonoidHom.toContinuousMonoidHom
          (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g)) a = a →
        a = 1 := by
  intro π a ha
  let C := ContinuousMonoidHom.toContinuousMonoidHom
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g)
  let C' := ContinuousMonoidHom.toContinuousMonoidHom
    (ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker g⁻¹)
  have hcomp : C'.comp C = ContinuousMonoidHom.id π.toMonoidHom.ker := by
    apply ContinuousMonoidHom.ext
    intro v
    apply Subtype.ext
    change g⁻¹ * (g * v.val * g⁻¹) * (g⁻¹)⁻¹ = v.val
    simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  have ha' : ProCGroups.Abelian.AbelianProPQuotient.map p C' a = a := by
    calc
      ProCGroups.Abelian.AbelianProPQuotient.map p C' a =
          ProCGroups.Abelian.AbelianProPQuotient.map p C'
            (ProCGroups.Abelian.AbelianProPQuotient.map p C a) :=
        congrArg (ProCGroups.Abelian.AbelianProPQuotient.map p C') ha.symm
      _ = ProCGroups.Abelian.AbelianProPQuotient.map p (C'.comp C) a :=
        (DFunLike.congr_fun
          (ProCGroups.Abelian.AbelianProPQuotient.map_comp p C' C) a).symm
      _ = a := by rw [hcomp, ProCGroups.Abelian.AbelianProPQuotient.map_id]; rfl
  apply AbelianProPQuotient.fixed_eq_one_of_native_primePower_character_difference_surjective
    p C' ?_ ha'
  intro m _hm
  exact affineWittCharacter_frobeniusDifference_surjective
    k L F Ω X f j x p hX hL n hn g hg m

end NativeFrobenius

end EtaleFundamentalGroups.Cohomology
