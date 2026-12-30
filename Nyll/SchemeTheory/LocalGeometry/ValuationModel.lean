/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import Nyll.SchemeTheory.LocalGeometry.PointDimension
import Nyll.SchemeTheory.Morphisms.AffineCompactification
import Mathlib.AlgebraicGeometry.SpreadingOut
import StacksFrontier.AlgebraicGeometry.NagataCompactification.HasCompactification
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Variety
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Making the centre of a valuation a divisor

The polynomial coordinates define a point over the valuation ring whose
closed point maps to the generic point of affine space. Compactify this
space and take the proper graph over the original scheme. Projection of
the centre bounds its residue transcendence degree from below, and strict
specialization from the generic point gives the matching upper bound.
-/

@[expose] public section

open CategoryTheory Algebra TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry

private theorem genericDegree {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsIntegral X] {n : ℕ}
    (dim : topologicalKrullDim X = n) :
    let : Algebra k (X.residueField (genericPoint X)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
    trdeg k (X.residueField (genericPoint X)) = n := by
  intro alg
  have : FinTrdeg k (X.residueField (genericPoint X)) := residueField_finTrdeg k p _
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (X.residueField (genericPoint X)))
  have eq := (topologicalKrullDim_eq_trdeg_residueField k X p (genericPoint X)
    (genericPoint_spec X)).symm.trans dim
  rw [hm, Cardinal.toENat_nat, ← WithBot.coe_natCast] at eq
  have mn : m = n := Nat.cast_injective (R := ℕ∞) (WithBot.coe_injective eq)
  exact mn ▸ hm

private theorem divisorOfGenericImage {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (g : X ⟶ Y) [LocallyOfFiniteType (g ≫ q)] (x : X) (hx : genericPoint X ≠ x)
    (over : g x = genericPoint Y) (d : ℕ) (dy : topologicalKrullDim Y = d)
    (dx : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (X.presheaf.stalk x) = 1 := by
  let γ := (Scheme.ΓSpecIso (.of k)).inv
  let : Algebra k (X.residueField x) := (γ ≫ (g ≫ q).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra k (X.residueField (genericPoint X)) :=
    (γ ≫ (g ≫ q).appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  let : Algebra k (Y.residueField (g x)) := (γ ≫ q.appTop ≫ Y.Γevaluation (g x)).hom.toAlgebra
  let : Algebra (Y.residueField (g x)) (X.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (g x)) (X.residueField x) := by
    apply IsScalarTower.of_algebraMap_eq'
    have comm : (γ ≫ q.appTop ≫ Y.Γevaluation (g x)) ≫ g.residueFieldMap x =
        γ ≫ (g ≫ q).appTop ≫ X.Γevaluation x := by
      rw [Category.assoc, Category.assoc, Scheme.Γevaluation_naturality,
        ← Category.assoc q.appTop, ← Scheme.Hom.comp_appTop]
    exact (congrArg CommRingCat.Hom.hom comm).symm
  have lo : (d : Cardinal.{u}) ≤ trdeg k (X.residueField x) := by
    have deg : trdeg k (Y.residueField (g x)) = d := by
      suffices ∀ y : Y, y = genericPoint Y →
          let : Algebra k (Y.residueField y) := (γ ≫ q.appTop ≫ Y.Γevaluation y).hom.toAlgebra
          trdeg k (Y.residueField y) = d from this (g x) over
      rintro _ rfl
      exact genericDegree q dy
    rw [← trdeg_add_eq k (Y.residueField (g x)) (A := X.residueField x), deg]
    exact le_add_of_nonneg_right zero_le
  have hi : trdeg k (X.residueField x) < trdeg k (X.residueField (genericPoint X)) :=
    trdeg_residueField_lt_of_specialization k X (g ≫ q) (genericPoint_specializes x) hx
  have : FinTrdeg k (X.residueField x) := residueField_finTrdeg k (g ≫ q) x
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (X.residueField x))
  rw [hm, genericDegree (g ≫ q) dx] at hi
  rw [hm] at lo
  have md : m = d := le_antisymm (Nat.le_of_lt_succ (Nat.cast_lt.mp hi)) (Nat.cast_le.mp lo)
  have add : ringKrullDim (X.presheaf.stalk x) +
      (Cardinal.toENat (trdeg k (X.residueField x)) : WithBot ℕ∞) = topologicalKrullDim X :=
    ringKrullDim_stalk_add_residueTrdeg (g ≫ q) x
  rw [hm, md, Cardinal.toENat_nat, WithBot.coe_natCast, dx, Nat.cast_add, Nat.cast_one,
    add_comm (d : WithBot ℕ∞)] at add
  exact ENat.WithBot.add_natCast_cancel.mp add

private theorem centreNotGeneric {P : Scheme.{u}} [IsIntegral P]
    (O : ValuationSubring P.functionField) (hne : O ≠ ⊤) (c : Spec (.of O) ⟶ P)
    (hc : Spec.map (CommRingCat.ofHom (algebraMap O P.functionField)) ≫ c =
      P.fromSpecStalk (genericPoint P)) : genericPoint P ≠ c (closedPoint O) := by
  intro eq
  have factor : ∃ a : P.functionField ⟶ CommRingCat.of O,
      Spec.map a ≫ P.fromSpecStalk (genericPoint P) = c := by
    change ∃ a : P.presheaf.stalk (genericPoint P) ⟶ CommRingCat.of O,
      Spec.map a ≫ P.fromSpecStalk (genericPoint P) = c
    rw [eq]
    exact ⟨Scheme.stalkClosedPointTo c, Scheme.Spec_stalkClosedPointTo_fromSpecStalk c⟩
  obtain ⟨a, ha⟩ := factor
  have retract : a ≫ CommRingCat.ofHom (algebraMap O P.functionField) = 𝟙 P.functionField := by
    apply Spec.map_injective
    apply (cancel_mono (P.fromSpecStalk (genericPoint P))).mp
    erw [Spec.map_comp, Category.assoc, ha, hc, Spec.map_id, Category.id_comp]
  apply hne
  refine top_unique fun t _ => ?_
  have repr : (a t : P.functionField) = t :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom retract) t
  exact repr ▸ (a t).property

private theorem properGraphCentre {k : Type u} [Field k] {P Y : Scheme.{u}}
    [IsIntegral P] [IsIntegral Y] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (.of k)) [IsProper q]
    (O : ValuationSubring P.functionField) (hO : O ≠ ⊤)
    (c : Spec (.of O) ⟶ P) (hc : Spec.map (CommRingCat.ofHom (algebraMap O P.functionField)) ≫ c =
      P.fromSpecStalk (genericPoint P))
    (a : Spec (.of O) ⟶ Y) (ha : a ≫ q = c ≫ p) (gen : a (closedPoint O) = genericPoint Y)
    (d : ℕ) (dy : topologicalKrullDim Y = d)
    (dp : topologicalKrullDim P = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ (P' : Scheme.{u}) (β : P' ⟶ P) (U : P.Opens) (s : U.toScheme ⟶ P')
      (ℓ : Spec (.of O) ⟶ P') (y' : P'),
      IsIntegral P' ∧ IsProper β ∧ (U : Set P).Nonempty ∧ IsOpenImmersion s ∧ s ≫ β = U.ι ∧
      Set.range s.base = β.base ⁻¹' (U : Set P) ∧
      ℓ ≫ β = c ∧ ℓ (closedPoint O) = y' ∧ ringKrullDim (P'.presheaf.stalk y') = 1 := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap O P.functionField))
  have factor : (i ≫ a) ≫ q = P.fromSpecStalk (genericPoint P) ≫ p := by
    unfold i
    rw [Category.assoc, ha, ← Category.assoc, hc]
  obtain ⟨U, mem, v, germ, proj⟩ := spread_out_of_isGermInjective' p q (i ≫ a) factor
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have ne : (U : Set P).Nonempty := ⟨_, mem⟩
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  obtain ⟨Z, b, s, g, integral, proper, immersion, sb, image, sg, gq⟩ :=
    exists_isProper_isOpenImmersion_range_eq_preimage_comp_eq_of_isProper p q U ne v proj
  let r := U.fromSpecStalkOfMem (genericPoint P) mem
  have rb : (r ≫ s) ≫ b = i ≫ c := by
    unfold r i
    rw [Category.assoc, sb, Scheme.Opens.fromSpecStalkOfMem_ι, hc]
  let test : ValuativeCommSq b :=
    { R := O, K := P.functionField, i₁ := r ≫ s, i₂ := c, commSq := ⟨rb⟩ }
  have good : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) b :=
    by rw [← IsProper.eq_valuativeCriterion]; exact proper
  obtain ⟨⟨l, left, right⟩⟩ := (good.1.1.1.existence test).exists_lift
  change i ≫ l = r ≫ s at left
  change l ≫ b = c at right
  have lg : l ≫ g = a := by
    let t : ValuativeCommSq q :=
      { R := O, K := P.functionField, i₁ := i ≫ a, i₂ := c ≫ p,
        commSq := ⟨by rw [Category.assoc, ha]⟩ }
    have : Subsingleton t.commSq.LiftStruct := IsSeparated.valuativeCriterion q t
    let x : t.commSq.LiftStruct := ⟨a, rfl, ha⟩
    let y : t.commSq.LiftStruct := ⟨l ≫ g, by
      change i ≫ l ≫ g = i ≫ a
      rw [← Category.assoc, left, Category.assoc, sg]
      exact germ.symm, by
      change (l ≫ g) ≫ q = c ≫ p
      rw [Category.assoc, gq, ← Category.assoc, right]⟩
    exact congrArg CommSq.LiftStruct.l (Subsingleton.elim y x)
  have : LocallyOfFiniteType (g ≫ q) := by rw [gq]; infer_instance
  have dz := topologicalKrullDim_eq_of_iso_opens p (g ≫ q) U s.opensRange ne s.isoOpensRange
  refine ⟨Z, b, U, s, l, l (closedPoint O), integral, proper, ne, immersion, sb, image, right, rfl,
    divisorOfGenericImage q g _ ?_ ?_ d dy (dz.symm.trans dp)⟩
  · intro contra
    apply centreNotGeneric O hO c hc
    erw [← right, Scheme.Hom.comp_apply, ← contra, ← genericPoint_eq_of_isOpenImmersion s,
      ← Scheme.Hom.comp_apply, sb]
    exact (genericPoint_eq_of_isOpenImmersion U.ι).symm
  · erw [← Scheme.Hom.comp_apply, lg, gen]

theorem exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField
    (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsIntegral P] [LocallyOfFiniteType p]
    (O : ValuationSubring P.functionField) (hO : O ≠ ⊤)
    (ℓ₀ : Spec (CommRingCat.of O) ⟶ P)
    (hℓ₀ : Spec.map (CommRingCat.ofHom (algebraMap O P.functionField)) ≫ ℓ₀ =
      P.fromSpecStalk (genericPoint P))
    (d : ℕ) (hd : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim P)
    (f : Fin d → P.functionField) (hf : ∀ i, f i ∈ O)
    (hind : ∀ Q : MvPolynomial (Fin d) k,
      O.valuation (Q.eval₂ ((P.presheaf.germ ⊤ (genericPoint P) trivial).hom.comp
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) f) < 1 → Q = 0) :
    ∃ (P' : Scheme.{u}) (β : P' ⟶ P) (U : P.Opens) (s : (U : Scheme.{u}) ⟶ P')
      (ℓ : Spec (CommRingCat.of O) ⟶ P') (y' : P'),
      IsIntegral P' ∧ IsProper β ∧ (U : Set P).Nonempty ∧ IsOpenImmersion s ∧ s ≫ β = U.ι ∧
      Set.range s.base = β.base ⁻¹' (U : Set P) ∧
      ℓ ≫ β = ℓ₀ ∧ ℓ.base (IsLocalRing.closedPoint O) = y' ∧
      ringKrullDim (P'.presheaf.stalk y') = 1 := by
  let A := MvPolynomial (Fin d) k
  let base := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let α := Spec.preimage (ℓ₀ ≫ p)
  let i := CommRingCat.ofHom (algebraMap O P.functionField)
  have coeff : α ≫ i = p.affineCoefficients ≫ P.presheaf.germ ⊤ (genericPoint P) trivial := by
    apply Spec.map_injective
    unfold i
    rw [Spec.map_comp, show Spec.map α = ℓ₀ ≫ p from Spec.map_preimage _,
      ← Category.assoc, hℓ₀]
    exact Scheme.fromSpecStalk_comp_spec p (genericPoint P)
  let lift : Fin d → O := fun j => ⟨f j, hf j⟩
  let ev : A →+* O := MvPolynomial.eval₂Hom α.hom lift
  let a := Spec.map (CommRingCat.ofHom ev)
  have ab : a ≫ base = ℓ₀ ≫ p := by
    refine Eq.trans (Spec.map_comp (CommRingCat.ofHom (algebraMap k A))
       (CommRingCat.ofHom ev)).symm ?_
    refine Eq.trans (congrArg (fun z : CommRingCat.of k ⟶ CommRingCat.of O => Spec.map z) ?_)
      (Spec.map_preimage (ℓ₀ ≫ p))
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z => MvPolynomial.eval₂Hom_C α.hom lift z
  have gen : a (closedPoint O) = genericPoint (Spec (.of A)) := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    refine bot_unique fun Q hQ => ?_
    change ev Q ∈ maximalIdeal O at hQ
    rw [Ideal.mem_bot]
    apply hind Q
    have he : i (ev Q) =
        Q.eval₂ ((P.presheaf.germ ⊤ (genericPoint P) trivial).hom.comp
          (p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)) f := by
      change i.hom (MvPolynomial.eval₂ α.hom lift Q) = _
      rw [MvPolynomial.eval₂_comp_left]
      change Q.eval₂ (α ≫ i).hom f = _
      rw [coeff]
      rfl
    rw [← he]
    exact (O.valuation_lt_one_iff _).mp hQ
  have : LocallyOfFiniteType base := by
    unfold base
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  obtain ⟨c, qc⟩ := HasCompactification.of_isQuasiAffine base
  let j := c.immersion.toImage
  let q := c.immersion.imageι ≫ c.toBase
  have : IsIntegral (Over.mk base).left := by
    change IsIntegral (Spec (.of A))
    infer_instance
  have : IsIntegral c.immersion.image := c.immersion.isIntegral_image
  have : IsProper q := inferInstance
  have : IsOpenImmersion j := inferInstance
  have aq : (a ≫ j) ≫ q = ℓ₀ ≫ p := by
    dsimp only [j, q]
    rw [Category.assoc, ← Category.assoc c.immersion.toImage, Scheme.Hom.toImage_imageι,
      c.immersion_toBase, ab]
  refine properGraphCentre p q O hO ℓ₀ hℓ₀ (a ≫ j) aq ?_ d ?_ hd.symm
  · erw [Scheme.Hom.comp_apply, gen, genericPoint_eq_of_isOpenImmersion]
  · let S := Spec (.of A)
    have ne : ((⊤ : S.Opens) : Set S).Nonempty := ⟨genericPoint S, trivial⟩
    have eq := topologicalKrullDim_eq_of_iso_opens base q ⊤ j.opensRange ne
      (S.topIso ≪≫ j.isoOpensRange)
    rw [← eq, topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral base
      (isAffineOpen_top S) ne, ringKrullDim_eq_of_ringEquiv
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv]
    change ringKrullDim (MvPolynomial (Fin d) k) = d
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin, WithBot.coe_natCast]

end AlgebraicGeometry
