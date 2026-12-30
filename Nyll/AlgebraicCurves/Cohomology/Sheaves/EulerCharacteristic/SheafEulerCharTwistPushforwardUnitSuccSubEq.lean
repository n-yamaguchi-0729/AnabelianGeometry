/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensor
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafConstructions
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerCharEqAdd
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.AffSESTensor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.CoherentQuasicoherentSupportedInPushforwardUnit
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.AffHomH0EquivHSuccEquiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleFunctionFieldPresentation
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealSheafDataTensorLinearEquiv
public import Nyll.SchemeTheory.Modules.Functoriality.AffineSectionsBaseChange
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleBijectiveLiftTensorSectionsBilin
public import Nyll.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteProper
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentCoherentSupportedInTensor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.CoherentModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OModulePresheafTensorComparison
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection

/-! # Euler differences for two ideals related by a line bundle

Extend scalars once on each affine chart, then compare the two restriction
kernels before introducing any higher tensor powers. The same affine
isomorphism can be tensored with every power by functoriality.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf pullbackLocalSection)
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.OModulePresheaf

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k))
  (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))

theorem eulerChar_eq_of_bijective [IsSeparated π] {F G : OModulePresheaf π} (φ : AffHom F G)
    (hφ : ∀ U : V.affineOpens, Function.Bijective (φ.app U)) : F.eulerChar K = G.eulerChar K := by
  have iso := φ.nonempty_H0_equiv_and_HSucc_equiv_of_bijective hφ K
  exact F.eulerChar_eq_of_cech_equiv K iso.1 iso.2

include hL in
theorem eulerChar_twist_add [IsProper π] {G₁ G₂ G₃ : OModulePresheaf π} (S : AffSES G₁ G₂ G₃)
    (h₁c : G₁.IsCoherent) (h₁q : G₁.IsQuasicoherent) (h₂c : G₂.IsCoherent) (h₂q :
      G₂.IsQuasicoherent)
    (h₃c : G₃.IsCoherent) (h₃q : G₃.IsQuasicoherent) (n : ℕ) :
    (G₂.twist (L.tensorPow n)).eulerChar K =
      (G₁.twist (L.tensorPow n)).eulerChar K + (G₃.twist (L.tensorPow n)).eulerChar K := by
  have line : Scheme.Modules.IsInvertible (L.tensorPow n) :=
    (show Scheme.Modules.IsInvertible L from ⟨hL⟩).tensorPow n
  let P := toOModulePresheaf π (L.tensorPow n)
  have finite (F : OModulePresheaf π) (c : F.IsCoherent) (q : F.IsQuasicoherent) :
      (F.tensor P).CechFinite K := by
    obtain ⟨tensorQ, tensorC, -⟩ := F.isQuasicoherent_isCoherent_supportedIn_tensor P
    refine (F.tensor P).cechFinite_of_isProper ?_ ?_ K
    · exact tensorC c (isCoherent_ofModules_of_locallyTrivial π _ line.exists_trivialization)
    · exact tensorQ q (isQuasicoherent_ofModules_of_locallyTrivial π _ line.exists_trivialization)
  have flat (U : V.affineOpens) : Module.Flat Γ(V, U.val) (P.obj U.val) := by
    have := Scheme.Modules.projective_sections_of_locallyTrivial _ line.exists_trivialization U
    change Module.Flat Γ(V, U.val) Γ(L.tensorPow n, U.val)
    exact Module.Flat.of_projective
  obtain ⟨row, -⟩ := exists_affSES_tensor_of_flat S P flat
  exact eulerChar_eq_add_of_affSES row K (finite _ h₁c h₁q) (finite _ h₂c h₂q) (finite _ h₃c h₃q)

namespace CartierDifference

section Products

variable {π} (F A B : OModulePresheaf π)

private def reorder (U : V.Opens) :
    ((F.tensor A).tensor B).obj U ≃ₗ[Γ(V, U)] (F.tensor (B.tensor A)).obj U :=
  (TensorProduct.assoc Γ(V, U) (F.obj U) (A.obj U) (B.obj U)).trans
    (TensorProduct.congr (LinearEquiv.refl _ _) (TensorProduct.comm _ _ _))

private def rearrange : AffHom ((F.tensor A).tensor B) (F.tensor (B.tensor A)) where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U.val
    have := ((F.tensor A).tensor B).isScalarTower U.val
    have := (F.tensor (B.tensor A)).isScalarTower U.val
    (reorder F A B U.val).toLinearMap.restrictScalars k
  app_smul U := (reorder F A B U.val).map_smul
  naturality {U T} h := by
    refine tensorChart_ext (F.tensor A) B T.val _ _ fun x y => ?_
    change reorder F A B U.val ((F.tensor A).res h x ⊗ₜ[Γ(V, U.val)] B.res h y) =
      (F.tensor (B.tensor A)).res h (reorder F A B T.val (x ⊗ₜ[Γ(V, T.val)] y))
    change F.obj T.val ⊗[Γ(V, T.val)] A.obj T.val at x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => erw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul,
        map_add, map_add, map_add, ha, hb]
    | tmul a b =>
      erw [tensor_res_tmul]
      change F.res h a ⊗ₜ[Γ(V, U.val)] (B.res h y ⊗ₜ[Γ(V, U.val)] A.res h b) =
        (F.tensor (B.tensor A)).res h (a ⊗ₜ[Γ(V, T.val)] (y ⊗ₜ[Γ(V, T.val)] b))
      erw [tensor_res_tmul, tensor_res_tmul]
      rfl

end Products

private theorem twist_step [IsSeparated π] (line : Scheme.Modules.IsInvertible L)
    (F G : OModulePresheaf π) (a : AffHom (F.twist L) G)
    (bij : ∀ U, Function.Bijective (a.app U)) (n : ℕ) :
    (F.twist (L.tensorPow (n + 1))).eulerChar K = (G.twist (L.tensorPow n)).eulerChar K := by
  let A := toOModulePresheaf π L
  let B := toOModulePresheaf π (L.tensorPow n)
  let c := (TensorComparison.comparison π (L.tensorPow n) L).toAffHom
  have iso (U : V.affineOpens) : Function.Bijective (c.app U) :=
    (line.tensorPow n).bijective_lift_tensorSectionsBilin line U
  calc
    _ = (F.tensor (B.tensor A)).eulerChar K :=
      (eulerChar_eq_of_bijective π K ((AffHom.id F).tensorMap c)
        (fun U => AffHom.tensorMap_bijective _ _ U Function.bijective_id (iso U))).symm
    _ = ((F.twist L).tensor B).eulerChar K :=
      (eulerChar_eq_of_bijective π K (rearrange F A B)
        (fun U => (reorder F A B U.val).bijective)).symm
    _ = _ := eulerChar_eq_of_bijective π K (a.tensorMap (AffHom.id B))
      (fun U => AffHom.tensorMap_bijective _ _ U (bij U) Function.bijective_id)

variable (Z₀ : Closeds V)

/-- The reduced scheme supported on the closed subset. -/
abbrev ZZ := (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme

/-- Its closed immersion into the ambient scheme. -/
abbrev ι : ZZ Z₀ ⟶ V := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι

/-- The structure sheaf pushed to the ambient scheme. -/
abbrev OZ := pushforwardUnit π (ι Z₀)

/-- Restriction of a module to the reduced closed scheme. -/
abbrev M (Z₀ : Closeds V) (L : V.Modules) : (ZZ Z₀).Modules :=
  (Scheme.Modules.pullback (ι Z₀)).obj L

theorem range_ι : Set.range (ι Z₀).base = (Z₀ : Set V) :=
  (Scheme.IdealSheafData.vanishingIdeal Z₀).range_subschemeι.trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

variable (I : (ZZ Z₀).IdealSheafData)

/-- The pushforward of the structure sheaf of the ideal subscheme. -/
abbrev OZI := pushforwardUnit π (I.subschemeι ≫ ι Z₀)

/-- The image of the ideal subscheme in the ambient scheme. -/
def YI : Closeds V :=
  ⟨Set.range (I.subschemeι ≫ ι Z₀).base, (I.subschemeι ≫ ι Z₀).isClosedEmbedding.isClosed_range⟩

theorem YI_le : YI Z₀ I ≤ Z₀ := by
  rintro _ ⟨w, rfl⟩
  change (ι Z₀).base (I.subschemeι.base w) ∈ (Z₀ : Set V)
  rw [← range_ι]
  exact ⟨I.subschemeι w, rfl⟩

private theorem proper_image [IsIntegral (ZZ Z₀)] (ne : I ≠ ⊥) : YI Z₀ I < Z₀ := by
  refine lt_of_le_not_ge (YI_le Z₀ I) fun cover => ne ?_
  rw [← Scheme.IdealSheafData.support_eq_top_iff, eq_top_iff]
  intro x _
  change x ∈ (I.support : Set (ZZ Z₀))
  rw [← I.range_subschemeι]
  have mem : (ι Z₀).base x ∈ (Z₀ : Set V) := by rw [← range_ι]; exact ⟨x, rfl⟩
  obtain ⟨w, eq⟩ := cover mem
  exact ⟨w, (ι Z₀).isClosedEmbedding.injective eq⟩

private def restriction (U : V.Opens) :
    (OZ π Z₀).obj U →ₗ[Γ(V, U)] (OZI π Z₀ I).obj U where
  toFun := I.subschemeι.app (ι Z₀ ⁻¹ᵁ U)
  map_add' := map_add _
  map_smul' a x := by
    change I.subschemeι.app (ι Z₀ ⁻¹ᵁ U)
      ((ι Z₀).appLE U _ le_rfl a * (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U) from x)) =
      (I.subschemeι ≫ ι Z₀).appLE U _ le_rfl a *
        (show Γ(I.subscheme, (I.subschemeι ≫ ι Z₀) ⁻¹ᵁ U) from I.subschemeι.app (ι Z₀ ⁻¹ᵁ U) x)
    rw [map_mul, ← Scheme.Hom.app_eq_appLE, ← Scheme.Hom.app_eq_appLE]; rfl

/-- Restriction of functions through a second closed immersion. -/
private def quotientMap : Hom (OZ π Z₀) (OZI π Z₀ I) where
  app U :=
    let := Scheme.TwoAffineOpenCover.algebraOfHom π U
    have := (OZ π Z₀).isScalarTower U
    have := (OZI π Z₀ I).isScalarTower U
    (restriction π Z₀ I U).restrictScalars k
  app_smul U := (restriction π Z₀ I U).map_smul
  naturality {_ T} h := LinearMap.ext fun x =>
    ConcreteCategory.congr_hom (I.subschemeι.naturality
      (homOfLE ((Opens.map (ι Z₀).base).monotone h)).op) (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ T) from x)

private abbrev KIdeal := ker (quotientMap π Z₀ I)

private abbrev chart (U : V.affineOpens) : (ZZ Z₀).affineOpens :=
  ⟨ι Z₀ ⁻¹ᵁ U.val, U.property.preimage _⟩

private theorem resolve [IsProper π] (line : Scheme.Modules.IsInvertible L) (r : ℕ) :
    ((OZ π Z₀).twist (L.tensorPow r)).eulerChar K =
      ((KIdeal π Z₀ I).twist (L.tensorPow r)).eulerChar K +
      ((OZI π Z₀ I).twist (L.tensorPow r)).eulerChar K := by
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  let q := quotientMap π Z₀ I
  let row : AffSES (KIdeal π Z₀ I) (OZ π Z₀) (OZI π Z₀ I) :=
    ⟨⟨(kerImSES q).inc.toAffHom, q.toAffHom, fun _ => Subtype.val_injective,
      fun U => I.subschemeι_app_surjective (chart Z₀ U), fun _ => Submodule.range_subtype _⟩⟩
  obtain ⟨c, d, _⟩ := isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (ι Z₀)
  obtain ⟨a, b, _⟩ := isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (I.subschemeι ≫ ι Z₀)
  exact eulerChar_twist_add π K L line.exists_trivialization row (isCoherent_ker q c)
    (isQuasicoherent_ker q d b) c d a b r

private abbrev scalar (U : V.affineOpens) : Algebra Γ(V, U.val) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.val) :=
  ((ι Z₀).app U.val).hom.toAlgebra

attribute [local instance] scalar

private def functions (U : V.affineOpens) :
    (KIdeal π Z₀ I).obj U.val ≃ₗ[Γ(V, U.val)] ↥(I.ideal (chart Z₀ U)) := by
  have mem (x : (OZ π Z₀).obj U.val) :
      x ∈ LinearMap.ker ((quotientMap π Z₀ I).app U.val) ↔
        (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.val) from x) ∈ I.ideal (chart Z₀ U) := by
    rw [← I.ker_subschemeι_app (chart Z₀ U), LinearMap.mem_ker]
    exact Iff.rfl
  let f : (KIdeal π Z₀ I).obj U.val →ₗ[Γ(V, U.val)] ↥(I.ideal (chart Z₀ U)) :=
    { toFun := fun x => ⟨x.val, (mem x.val).mp x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        change (ι Z₀).appLE U.val _ le_rfl r * (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.val) from x.val) =
          (ι Z₀).app U.val r * _
        rw [← Scheme.Hom.app_eq_appLE] }
  exact LinearEquiv.ofBijective f ⟨fun x y h => by
    apply Subtype.ext
    exact congrArg (fun z => z.val) h,
    fun y => ⟨⟨y.val, (mem y.val).mpr y.property⟩, rfl⟩⟩

private theorem transferExists (I J : (ZZ Z₀).IdealSheafData)
    (e : ∀ O : (ZZ Z₀).affineOpens,
      ↥(I.ideal O) ⊗[Γ(ZZ Z₀, O.val)] Γ(M Z₀ L, O.val) ≃ₗ[Γ(ZZ Z₀, O.val)] ↥(J.ideal O))
    (line : Scheme.Modules.IsInvertible L) :
    ∃ transfer : ∀ U : V.affineOpens,
      ((KIdeal π Z₀ I).twist L).obj U.val ≃ₗ[Γ(V, U.val)] (KIdeal π Z₀ J).obj U.val,
      ∀ (U : V.affineOpens) (x : (KIdeal π Z₀ I).obj U.val) (y : Γ(L, U.val)),
        functions π Z₀ J U (transfer U (x ⊗ₜ[Γ(V, U.val)] y)) =
          e (chart Z₀ U) (functions π Z₀ I U x ⊗ₜ pullbackLocalSection (ι Z₀) y) := by
  choose β onPure using fun U : V.affineOpens =>
    line.exists_baseChange_sections_linearEquiv_pullback (ι Z₀) U.val U.property
      (chart Z₀ U).property
  -- The coefficient ring upstairs acts on both the ideal and the restricted line bundle.
  let transfer (U : V.affineOpens) :
      ((KIdeal π Z₀ I).twist L).obj U.val ≃ₗ[Γ(V, U.val)] (KIdeal π Z₀ J).obj U.val :=
    let extend := TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(V, U.val)
      Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.val) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.val) ↥(I.ideal (chart Z₀ U)) Γ(L, U.val)
    (TensorProduct.congr (functions π Z₀ I U) (LinearEquiv.refl _ _)).trans
      ((((extend.symm.trans
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) (β U))).trans
          (e (chart Z₀ U))).restrictScalars Γ(V, U.val)).trans
        (functions π Z₀ J U).symm)
  have formula (U : V.affineOpens) (x : (KIdeal π Z₀ I).obj U.val) (y : Γ(L, U.val)) :
      functions π Z₀ J U (transfer U (x ⊗ₜ[Γ(V, U.val)] y)) =
        e (chart Z₀ U) (functions π Z₀ I U x ⊗ₜ pullbackLocalSection (ι Z₀) y) := by
    change functions π Z₀ J U ((functions π Z₀ J U).symm
      (e (chart Z₀ U) (functions π Z₀ I U x ⊗ₜ
        β U ((1 : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.val)) ⊗ₜ[Γ(V, U.val)] y)))) = _
    rw [LinearEquiv.apply_symm_apply, onPure]
    rfl
  exact ⟨transfer, formula⟩

private theorem twistComparison (I J : (ZZ Z₀).IdealSheafData)
    (e : ∀ O : (ZZ Z₀).affineOpens,
      ↥(I.ideal O) ⊗[Γ(ZZ Z₀, O.val)] Γ(M Z₀ L, O.val) ≃ₗ[Γ(ZZ Z₀, O.val)] ↥(J.ideal O))
    (natural : ∀ (O O' : (ZZ Z₀).affineOpens) (h : O'.val ≤ O.val) (a : ↥(I.ideal O))
        (m : Γ(M Z₀ L, O.val)),
      (ZZ Z₀).presheaf.map (homOfLE h).op (e O (a ⊗ₜ m) : Γ(ZZ Z₀, O.val)) =
        e O' (⟨(ZZ Z₀).presheaf.map (homOfLE h).op a, I.ideal_le_comap_ideal h a.property⟩ ⊗ₜ
          (M Z₀ L).presheaf.map (homOfLE h).op m))
    (line : Scheme.Modules.IsInvertible L) :
    ∃ a : AffHom ((KIdeal π Z₀ I).twist L) (KIdeal π Z₀ J),
      ∀ U, Function.Bijective (a.app U) := by
  obtain ⟨transfer, formula⟩ := transferExists π L Z₀ I J e line
  have restrict (D : (ZZ Z₀).IdealSheafData) (U T : V.affineOpens) (h : U.val ≤ T.val)
      (x : (KIdeal π Z₀ D).obj T.val) :
      (functions π Z₀ D U ((KIdeal π Z₀ D).res h x)).val =
      (ZZ Z₀).presheaf.map (homOfLE ((Opens.map (ι Z₀).base).monotone h)).op
        (functions π Z₀ D T x).val := rfl
  let a : AffHom ((KIdeal π Z₀ I).twist L) (KIdeal π Z₀ J) :=
    { app := fun U =>
        let := Scheme.TwoAffineOpenCover.algebraOfHom π U.val
        have := ((KIdeal π Z₀ I).twist L).isScalarTower U.val
        have := (KIdeal π Z₀ J).isScalarTower U.val
        (transfer U).toLinearMap.restrictScalars k
      app_smul := fun U => (transfer U).map_smul
      naturality := by
        intro U T h
        refine tensorChart_ext (KIdeal π Z₀ I) (toOModulePresheaf π L) T.val _ _ fun x y => ?_
        apply (functions π Z₀ J U).injective
        apply Subtype.ext
        change (functions π Z₀ J U (transfer U
          ((KIdeal π Z₀ I).res h x ⊗ₜ[Γ(V, U.val)] L.presheaf.map (homOfLE h).op y))).val =
          (functions π Z₀ J U ((KIdeal π Z₀ J).res h (transfer T (x ⊗ₜ[Γ(V, T.val)] y)))).val
        have sub := (Opens.map (ι Z₀).base).monotone h
        have first : (⟨(ZZ Z₀).presheaf.map (homOfLE sub).op (functions π Z₀ I T x).val,
            I.ideal_le_comap_ideal sub (functions π Z₀ I T x).property⟩ : ↥(I.ideal (chart Z₀ U))) =
            functions π Z₀ I U ((KIdeal π Z₀ I).res h x) :=
          Subtype.ext (restrict I U T h x).symm
        erw [restrict J U T h, formula U, formula T, natural (chart Z₀ T) (chart Z₀ U) sub,
          Scheme.Modules.map_homOfLE_pullbackLocalSection] <;> rw [first] }
  exact ⟨a, fun U => (transfer U).bijective⟩

variable [IsProper π]

include hL in
theorem euler_difference (I J : (ZZ Z₀).IdealSheafData)
    (e : ∀ O : (ZZ Z₀).affineOpens,
      ↥(I.ideal O) ⊗[Γ(ZZ Z₀, O.val)] Γ(M Z₀ L, O.val) ≃ₗ[Γ(ZZ Z₀, O.val)] ↥(J.ideal O))
    (natural : ∀ (O O' : (ZZ Z₀).affineOpens) (h : O'.val ≤ O.val) (a : ↥(I.ideal O))
        (m : Γ(M Z₀ L, O.val)),
      (ZZ Z₀).presheaf.map (homOfLE h).op (e O (a ⊗ₜ m) : Γ(ZZ Z₀, O.val)) =
        e O' (⟨(ZZ Z₀).presheaf.map (homOfLE h).op a, I.ideal_le_comap_ideal h a.property⟩ ⊗ₜ
          (M Z₀ L).presheaf.map (homOfLE h).op m))
    (n : ℕ) :
    ((OZ π Z₀).twist (L.tensorPow (n + 1))).eulerChar K -
      ((OZ π Z₀).twist (L.tensorPow n)).eulerChar K =
      ((OZI π Z₀ I).twist (L.tensorPow (n + 1))).eulerChar K -
      ((OZI π Z₀ J).twist (L.tensorPow n)).eulerChar K := by
  have line : Scheme.Modules.IsInvertible L := ⟨hL⟩
  obtain ⟨a, bij⟩ := twistComparison π L Z₀ I J e natural line
  rw [resolve π K L Z₀ I line (n + 1), resolve π K L Z₀ J line n,
    twist_step π K L line _ _ a bij n, add_sub_add_left_eq_sub]

end CartierDifference

open CartierDifference in
theorem exists_eulerChar_twist_pushforwardUnit_succ_sub_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme) :
    ∃ (Y₁ Y₂ : Closeds V) (G₁ G₂ : OModulePresheaf π),
      Y₁ < Z₀ ∧ Y₂ < Z₀ ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      G₂.IsCoherent ∧ G₂.IsQuasicoherent ∧ G₂.SupportedIn Y₂ ∧
      ∀ n : ℕ,
        ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
          Z₀).subschemeι).twist
              (L.tensorPow (n + 1))).eulerChar K -
          ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal
            Z₀).subschemeι).twist
              (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K - (G₂.twist (L.tensorPow n)).eulerChar K := by
  have : IsIntegral (ZZ Z₀) := hint
  have line : Scheme.Modules.IsInvertible (M Z₀ L) :=
    (show Scheme.Modules.IsInvertible L from ⟨hL⟩).pullback (ι Z₀)
  obtain ⟨r, hr⟩ := Scheme.Modules.IsInvertible.exists_functionField_presentation _ line
  obtain ⟨I, J, compare, -, nonzero, -, natural⟩ :=
    Scheme.Modules.IsInvertible.exists_idealSheafData_tensor_linearEquiv_of_presentation _ line r hr
  obtain ⟨z, hz⟩ := hZ₀
  rw [← range_ι] at hz
  obtain ⟨x, -⟩ := hz
  obtain ⟨U, affine, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := ZZ Z₀) (U := ⊤) (show x ∈ (⊤ : (ZZ Z₀).Opens) from trivial)
  obtain ⟨left, right⟩ := nonzero ⟨U, affine⟩ ⟨⟨x, hx⟩⟩
  have small (D : (ZZ Z₀).IdealSheafData) (ne : D.ideal ⟨U, affine⟩ ≠ ⊥) : YI Z₀ D < Z₀ :=
    proper_image Z₀ D (by rintro rfl; exact ne rfl)
  have good (D : (ZZ Z₀).IdealSheafData) :=
    isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (D.subschemeι ≫ ι Z₀)
  exact ⟨YI Z₀ I, YI Z₀ J, OZI π Z₀ I, OZI π Z₀ J, small I left, small J right,
    (good I).1, (good I).2.1, (good I).2.2, (good J).1, (good J).2.1, (good J).2.2,
    euler_difference π K L hL Z₀ I J compare natural⟩

end AlgebraicGeometry.OModulePresheaf
