module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceConjugation
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeInertiaConjugacy
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SemilinearNormalizationInertia

/-! # The actual Galois action on boundary inertia images -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open SchemeTheory EtaleFundamentalGroups.Inertia KummerTheory ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

/-- The original scheme after extending its constant field. -/
abbrev constantBaseChange (k K : Type) [Field k] [Field K] [Algebra k K]
    {U : Scheme} (f : U ⟶ Spec (.of k)) : Scheme :=
  pullback (Spec.algebraMap k K) f

/-- The function field of the integral constant-field base change. -/
abbrev constantBaseChangeField (k K : Type) [Field k] [Field K] [Algebra k K]
    {U : Scheme} (f : U ⟶ Spec (.of k)) [IsIntegral (constantBaseChange k K f)] :
    CommRingCat :=
  (constantBaseChange k K f).functionField

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  (U : Scheme) [CompactSpace U] [QuasiSeparatedSpace U]
  (f : U ⟶ Spec (.of k))

variable [IsIntegral (constantBaseChange k K f)] [ConnectedSpace (constantBaseChange k K f)]
  [Algebra K (constantBaseChangeField k K f)]
  {Ω : Type} [Field Ω] [Algebra (constantBaseChangeField k K f) Ω]
  [IsSepClosed Ω] [IsSepClosure (constantBaseChangeField k K f) Ω]
  (M : CurveModel K (constantBaseChangeField k K f)) (j : constantBaseChange k K f ⟶ M.C)
  [∀ v : M.openBoundaryPlaces j, Algebra v.val.toValuationSubring Ω]
  [∀ v : M.openBoundaryPlaces j,
    IsScalarTower v.val.toValuationSubring (constantBaseChangeField k K f) Ω]
  (Q : ∀ v : M.openBoundaryPlaces j, Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
  [∀ v, (Q v).IsMaximal]

/-- Actual semilinear arithmetic conjugation transports the full geometric
abelian inertia images to the corresponding places in arbitrary characteristic. -/
theorem boundaryInertia_abelianImage_source_semilinear
    (g : SemilinearAut K (constantBaseChangeField k K f))
    (hS : ∀ p : Place K (constantBaseChangeField k K f),
      p ∈ M.openBoundaryPlaces j ↔ g • p ∈ M.openBoundaryPlaces j)
    (a : Ω ≃+* Ω)
    (ha : ∀ z : constantBaseChangeField k K f,
      a (algebraMap (constantBaseChangeField k K f) Ω z) =
        algebraMap (constantBaseChangeField k K f) Ω (SemilinearAut.toRingAut g z)) :
    let X := constantBaseChange k K f
    let xi := X.genericExtensionMorphism Ω
    let pgeom := pullback.snd (Spec.algebraMap k K) f
    ∀ hsource : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (xi ≫ pgeom) = xi ≫ pgeom,
    let e := Scheme.Spec.mapIso a.toCommRingCatIso.op
    let γ := Aut.of (fiberSourceIso (xi ≫ pgeom) e ≪≫ eqToIso (congrArg fiber hsource))
    let σ := arithmeticFundamentalGroupHom k K f (xi ≫ pgeom) γ
    let A := geometricAbelianGaloisAction k K U f xi σ
    let b := TopologicalAbelianization.mk (Aut (fiber xi))
    ∀ p : M.openBoundaryPlaces j,
      let w : M.openBoundaryPlaces j := ⟨g • p.val, (hS p.val).mp p.property⟩
      ((genericPlaceInertia X p.val (Q p)).map b).map A.toMonoidHom =
        (genericPlaceInertia X w.val (Q w)).map b := by
  intro X xi pgeom hsource e γ σ A b p w
  let F := X.functionField
  let q := X.fromSpecStalk (genericPoint X)
  let J : Gal(Ω/F) →* Aut (fiber xi) := (fieldSourceAbsoluteGaloisHom F Ω q).toMonoidHom
  let c := b.comp J
  let s := semilinearGaloisConjugateEquiv (SemilinearAut.toRingAut g) a ha
  let r : p.val.toValuationSubring ≃+* w.val.toValuationSubring :=
    SemilinearAut.smulValuationSubringEquiv g p.val.toValuationSubring
  have hr (z : p.val.toValuationSubring) :
      SemilinearAut.toRingAut g (algebraMap p.val.toValuationSubring F z) =
        algebraMap w.val.toValuationSubring F (r z) := rfl
  obtain ⟨R, hR, hRI⟩ :=
    exists_inertia_eq_of_semilinear_lift r (SemilinearAut.toRingAut g) a ha hr (Q w)
  let : R.IsMaximal := hR
  have hsame : ((Q p).inertia Gal(Ω/F)).map c = (R.inertia Gal(Ω/F)).map c := by
    obtain ⟨t, _, ht⟩ := @normalizationInertiaImages_conjugate_of_maximal K F Ω
      _ _ _ _ _ _ p.val _ _ (Q p) R (inferInstanceAs (Q p).IsMaximal)
        (inferInstanceAs R.IsMaximal) _ _ c
    have hid : (MulAut.conj (c t)).toMonoidHom = MonoidHom.id _ := by
      ext z
      change c t * z * (c t)⁻¹ = z
      rw [mul_inv_cancel_comm]
    rw [hid, Subgroup.map_id] at ht
    exact ht.symm
  have hI (v : M.openBoundaryPlaces j) :
      (genericPlaceInertia X v.val (Q v)).map b = ((Q v).inertia Gal(Ω/F)).map c := by
    let I := (Q v).inertia Gal(Ω/F)
    have hJ : absoluteGenericGaloisToFundamentalGroup X Ω = J :=
      absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom X Ω
    have hb : genericPlaceInertia X v.val (Q v) = I.map J :=
      (genericPlaceInertia_eq_absoluteInertiaImage X v.val (Q v)).trans
        (congrArg (fun a => I.map a) hJ)
    exact (congrArg (fun H => H.map b) hb).trans (Subgroup.map_map I b J)
  have hcomm : A.toMonoidHom.comp c = c.comp s.toMonoidHom := by
    apply MonoidHom.ext
    intro t
    exact geometricAbelianGaloisAction_fieldSource_conjugate k K U f q
      (SemilinearAut.toRingAut g) a ha hsource t
  rw [hI, hI, hsame, Subgroup.map_map, hcomm, ← Subgroup.map_map, hRI]

end AnabelianGeometry.WeightFiltration
