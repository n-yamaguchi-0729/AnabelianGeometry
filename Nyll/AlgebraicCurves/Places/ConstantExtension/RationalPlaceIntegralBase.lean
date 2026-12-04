/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.EqComapToValuationSubringEq
public import Nyll.AlgebraicCurves.Places.ValuationRings.MemIntegralClosureIffPlace
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral constant extension at the same rational place

For a curve field obtained by algebraic extension of constants, the valuation
ring above a rational place is integral over the original valuation ring.
The ambient field embedding and the place are the specified ones. The proof
uses uniqueness of the extension of a rational place and the existing
intersection characterization of integral closure by valuation rings.
-/

@[expose] public section

namespace AlgebraicCurve.Place

/-- Transitivity through opaque ring parameters keeps all three algebra
dictionaries attached to the two specified coefficient maps. -/
private theorem integralElem_trans_of_integral
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (hf : f.IsIntegral)
    (x : C) (hx : g.IsIntegralElem x) : (g.comp f).IsIntegralElem x := by
  let : Algebra A B := f.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp f).toAlgebra
  let : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := C) (fun _ => rfl)
  let : Algebra.IsIntegral A B := ⟨hf⟩
  exact isIntegral_trans (R := A) (A := B) (B := C) x hx

variable {k κ F L : Type*} [Field k] [Field κ] [Field F] [Field L]
  [Algebra k κ] [Algebra k F] [Algebra κ L] [Algebra F L] [Algebra k L]
  [IsScalarTower k κ L] [IsScalarTower k F L]
  [Algebra.IsAlgebraic k κ] [Algebra.IsIntegral F L]
  [PerfectField κ] [IsCurveOver κ L] [Algebra.EssFiniteType κ L]

/-- Every element of the specified geometric valuation ring is integral over
the same rational arithmetic valuation ring under an algebraic constant extension. -/
theorem isIntegral_of_mem_constantExtension
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤)
    (V : Place k F) (hV : V.IsRational) (W : Place κ L)
    (hW : W.toValuationSubring.comap (algebraMap F L) = V.toValuationSubring)
    (x : L) (hx : x ∈ W.toValuationSubring) :
    ((algebraMap F L).comp
      (algebraMap V.toValuationSubring F)).IsIntegralElem x := by
  let A := V.toValuationSubring
  let f : A →+* L := (algebraMap F L).comp (algebraMap A F)
  let : Algebra A L := f.toAlgebra
  have hconstants : f.comp (algebraMap k A) =
      (algebraMap κ L).comp (algebraMap k κ) := by
    apply RingHom.ext
    intro a
    change algebraMap F L (algebraMap k F a) =
      algebraMap κ L (algebraMap k κ a)
    rw [← IsScalarTower.algebraMap_apply k F L,
      IsScalarTower.algebraMap_apply k κ L]
  let T : Subalgebra A L := Algebra.adjoin A (Set.range (algebraMap κ L))
  have hT : T ≤ integralClosure A L := by
    apply Algebra.adjoin_le
    rintro _ ⟨c, rfl⟩
    have hc : (algebraMap k κ).IsIntegralElem c :=
      Algebra.IsIntegral.isIntegral (R := k) c
    have hmap := hc.map (algebraMap κ L)
    rw [← hconstants] at hmap
    exact RingHom.IsIntegralElem.of_comp hmap
  let S : Subalgebra κ L :=
    { toSubsemiring := T.toSubsemiring
      algebraMap_mem' := fun c => Algebra.subset_adjoin ⟨c, rfl⟩ }
  let aS : A →+* S := f.codRestrict S.toSubring (fun a => T.algebraMap_mem a)
  have haS : aS.IsIntegral := by
    intro y
    apply RingHom.IsIntegralElem.of_map (f := aS) (g := S.val.toRingHom)
      Subtype.val_injective
    exact hT y.property
  have hxS : IsIntegral S x := by
    apply (AlgebraicCurve.mem_integralClosure_iff_forall_place S x).mpr
    intro w hw
    have hA : ∀ a : A, algebraMap A L a ∈ w.toValuationSubring :=
      fun a => hw (T.algebraMap_mem a)
    have hle : V.toValuationSubring ≤
        w.toValuationSubring.comap (algebraMap F L) := by
      intro a ha
      exact hA ⟨a, ha⟩
    have hne : w.toValuationSubring.comap (algebraMap F L) ≠ ⊤ := by
      intro htop
      have hF (a : F) : algebraMap F L a ∈ w.toValuationSubring := by
        change a ∈ w.toValuationSubring.comap (algebraMap F L)
        rw [htop]
        trivial
      let cF : F →+* w.toValuationSubring :=
        (algebraMap F L).codRestrict w.toValuationSubring.toSubring hF
      apply w.ne_top'
      apply top_unique
      intro y _
      have hy0 : (algebraMap F L).IsIntegralElem y :=
        Algebra.IsIntegral.isIntegral (R := F) y
      have hy : IsIntegral w.toValuationSubring y :=
        RingHom.IsIntegralElem.of_comp (f := cF)
          (g := w.toValuationSubring.toSubring.subtype) hy0
      obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff
        (R := w.toValuationSubring) (K := L)).mp hy
      rw [← hz]
      exact z.property
    have hwV : w.toValuationSubring.comap (algebraMap F L) =
        V.toValuationSubring :=
      (ValuationSubring.eq_of_le_of_ne_top V.toValuationSubring hle hne).symm
    have hwW : w = W :=
      Place.eq_of_comap_toValuationSubring_eq_of_isRational hgen V hV w W hwV hW
    exact hwW.symm ▸ hx
  exact integralElem_trans_of_integral aS S.val.toRingHom haS x hxS

/-- The specified map between the same two valuation rings is integral.
Only its literal ambient coefficient equality is transported. -/
theorem constantExtensionRingHom_isIntegral
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤)
    (V : Place k F) (hV : V.IsRational) (W : Place κ L)
    (hW : W.toValuationSubring.comap (algebraMap F L) = V.toValuationSubring)
    (f : V.toValuationSubring →+* W.toValuationSubring)
    (hf : ∀ a, (f a : L) = algebraMap F L (a : F)) : f.IsIntegral := by
  intro x
  apply RingHom.IsIntegralElem.of_map
    (f := f) (g := W.toValuationSubring.toSubring.subtype) Subtype.val_injective
  have hcomp : W.toValuationSubring.toSubring.subtype.comp f =
      (algebraMap F L).comp (algebraMap V.toValuationSubring F) :=
    RingHom.ext hf
  rw [hcomp]
  exact isIntegral_of_mem_constantExtension hgen V hV W hW x x.property

end AlgebraicCurve.Place
