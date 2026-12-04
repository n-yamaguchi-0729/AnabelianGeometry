/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.OpenCurves.TameFirstCoverGeometry
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverModel
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationBoundaryNonempty
public import Nyll.EtaleFundamentalGroups.GaloisCovers.GeometricOpenCurveModel
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The actual compactification of a tame first-layer cover

The same arbitrary first-layer open subgroup supplies a geometrically
connected full etale cover. Its original normalization is smooth proper
and geometrically integral over the finite field, with nonempty boundary.
The literal geometric model uses the actual coefficient extension of that
normalization. The projection square records the equality with the original
covering structure map; these maps are not identified without that square.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicCurve
open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] CurveModel.isIntegral

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [IsNormalIntegral U]
  [IsLocallyNoetherian U] [CompactSpace U] [QuasiSeparatedSpace U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "b" => Spec.algebraMap k κ
local notation "x" => xi ≫ Limits.pullback.snd b (j ≫ c)
local notation "πt" => tameArithmeticProjection k κ c j x
local notation "t" => tameProjection c j x
local notation "Dt" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)

/-- The original first-layer tame cover has an actual finite compactification
and an actual geometric curve model with nonempty boundary. All geometric
properties are constructed from the same subgroup and original open curve.
The original covering map is retained by the displayed projection square. -/
theorem exists_tameFirstCover_compactification_geometry
    (H : OpenSubgroup (ArithmeticFirstQuotient Dt))
    (hH : Function.Surjective
      ((arithmeticFirstProjection πt).toMonoidHom.comp H.toSubgroup.subtype))
    (hboundary : ((Set.range j)ᶜ).Nonempty) :
    let Nt := firstCoverArithmeticSubgroup Dt H
    let N := Nt.comap (t).toMonoidHom (t).continuous_toFun
    let A := openSubgroupCover (fiber x) N
    ∃ (Cbar : Scheme.{u}) (d : Cbar ⟶ C) (i : A.left ⟶ Cbar),
      IsFinite d ∧ IsProper (d ≫ c) ∧ SmoothOfRelativeDimension 1 (d ≫ c) ∧
        GeometricallyIntegral (d ≫ c) ∧ IsOpenImmersion i ∧
        i ≫ d = A.hom ≫ j ∧
        IsIntegral (Limits.pullback b (i ≫ (d ≫ c))) ∧
        CompactSpace ↑(Limits.pullback b (i ≫ (d ≫ c))) ∧
        ∃ (F : Type u) (_ : Field F) (_ : Algebra κ F)
          (_ : Algebra.EssFiniteType κ F) (_ : IsCurveOver κ F)
          (M : CurveModel κ F) (e : M.C ≅ Limits.pullback (d ≫ c) b)
          (jK : Limits.pullback b (i ≫ (d ≫ c)) ⟶ M.C),
          IsOpenImmersion jK ∧ DenseRange jK ∧
            e.hom ≫ Limits.pullback.snd (d ≫ c) b = M.toBase ∧
            jK ≫ e.hom ≫ Limits.pullback.fst (d ≫ c) b =
              Limits.pullback.snd b (i ≫ (d ≫ c)) ≫ i ∧
            jK ≫ M.toBase = Limits.pullback.fst b (i ≫ (d ≫ c)) ∧
            (M.openBoundaryPlaces jK).Nonempty := by
  intro Nt N A
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : PerfectField κ := inferInstance
  have hgeoconnected : ConnectedSpace ↑(Limits.pullback b (A.hom ≫ (j ≫ c))) :=
    connectedSpace_tameFirstCover k κ c j xi H hH
  have hAIntegral : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
  have : IsIntegral ((Functor.id Scheme.{u}).obj A.left) := hAIntegral
  have : IsIntegral ((Functor.fromPUnit U).obj A.right) := inferInstanceAs (IsIntegral U)
  have : IsFiniteEtale A.hom := A.prop
  have : IsNoetherian U := {}
  have : QuasiCompact j := inferInstance
  have : QuasiSeparated j := inferInstance
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsIntegrallyClosed Γ(Spec (.of k), ⊤) := IsIntegrallyClosed.of_equiv
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNormalIntegral C := IsNormalIntegral.of_stalks C
    (fun z => (Smooth.isDomain_and_isIntegrallyClosed_stalk c z).2)
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  let algC : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let M₀ : CurveModel k C.functionField := CurveModel.ofSmoothProperCurve c
  let jM : U ⟶ M₀.C := j
  have : IsOpenImmersion jM := by
    change IsOpenImmersion j
    infer_instance
  have : QuasiCompact jM := by
    change QuasiCompact j
    infer_instance
  have : QuasiSeparated jM := by
    change QuasiSeparated j
    infer_instance
  have : ConnectedSpace ↑(Limits.pullback b (A.hom ≫ jM ≫ M₀.toBase)) := by
    change ConnectedSpace ↑(Limits.pullback b (A.hom ≫ (j ≫ c)))
    exact hgeoconnected
  let Cbar := (connectedCoverGenericComposite A ≫ j).normalization
  let d : Cbar ⟶ C := (connectedCoverGenericComposite A ≫ j).fromNormalization
  let i : A.left ⟶ Cbar := connectedCoverCompactificationInclusion j A
  have hfinite : IsFinite d := connectedCoverCompactification_isFinite j A
  have hproper : IsProper (d ≫ c) := connectedCoverCompactification_isProper j A c
  have hsmooth : SmoothOfRelativeDimension 1 (d ≫ c) := by
    change SmoothOfRelativeDimension 1
      ((connectedCoverGenericComposite A ≫ jM).fromNormalization ≫ M₀.toBase)
    exact connectedCoverCompactification_smooth_of_perfectField M₀ jM A
  have hgeom : GeometricallyIntegral (d ≫ c) := by
    change GeometricallyIntegral
      ((connectedCoverGenericComposite A ≫ jM).fromNormalization ≫ M₀.toBase)
    exact connectedCoverCompactification_geometricallyIntegral_of_perfectField (L := κ) M₀ jM A
  have hopen : IsOpenImmersion i := inferInstance
  have hsquare : i ≫ d = A.hom ≫ j := connectedCoverCompactificationInclusion_comp j A
  have hboundaryA : ((Set.range i)ᶜ).Nonempty :=
    connectedCoverCompactification_boundary_nonempty j A hboundary
  have : CompactSpace ((Functor.fromPUnit U).obj A.right) :=
    inferInstanceAs (CompactSpace U)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let CK := Limits.pullback (d ≫ c) b
  let cK : CK ⟶ Spec (.of κ) := Limits.pullback.snd (d ≫ c) b
  have hCKIntegral : IsIntegral CK :=
    GeometricallyIntegral.isIntegral_of_subsingleton cK
  let algK : Algebra κ CK.functionField := (baseToFunctionField cK).toAlgebra
  obtain ⟨hft, hcurve, M, e, jK, hopenK, hdenseK, he, hproj, hbase, hboundaryK⟩ :=
    exists_geometricOpenCurveModel k κ (d ≫ c) i hboundaryA
  have hsource : IsIntegral (Limits.pullback b (i ≫ (d ≫ c))) :=
    isIntegral_of_isOpenImmersion jK
  have : QuasiCompact (i ≫ (d ≫ c)) :=
    (quasiCompact_iff_compactSpace (i ≫ (d ≫ c))).mpr inferInstance
  have hcompact : CompactSpace ↑(Limits.pullback b (i ≫ (d ≫ c))) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.fst b (i ≫ (d ≫ c)))
  exact ⟨Cbar, d, i, hfinite, hproper, hsmooth, hgeom, hopen, hsquare, hsource, hcompact,
    CK.functionField, inferInstance, algK, hft, hcurve,
    M, e, jK, hopenK, hdenseK, he, hproj, hbase, hboundaryK⟩

end AnabelianGeometry.FiniteField
