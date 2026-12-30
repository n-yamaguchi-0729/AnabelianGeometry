/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Nyll.SchemeTheory.Cohomology.Sheaves.OModulePresheafCoherence
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Support
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-!
# A generic frame on a closed subscheme

First shrink the affine chart itself, so that its sections admit a basis.
The resulting frame map remains invertible on smaller affine opens because
both its kernel and cokernel vanish there.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.OModulePresheaf

namespace GenericFrame

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

section Expansion

theorem unchanged (F : OModulePresheaf π) {U W : V.Opens} (h : U ≤ W) (e : U = W) :
    Function.Bijective (F.res h) := by
  subst W
  rw [F.res_refl]
  exact Function.bijective_id

variable {Z : Scheme.{u}} (i : Z ⟶ V) (H : OModulePresheaf (i ≫ π))
    {D : V.Opens} {r : ℕ} (v : Fin r → H.obj (i ⁻¹ᵁ D))

/-- Expand a coefficient vector in the chosen sections on a smaller open. -/
def expand (U : V.Opens) (h : U ≤ D) :
    ((pushforwardUnit π i).pow r).obj U →ₗ[R] (pushforward π i H).obj U := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom (i ≫ π) (i ⁻¹ᵁ U)
  let : Module Γ(Z, i ⁻¹ᵁ U) ((pushforward π i H).obj U) := H.moduleSections _
  have : IsScalarTower R Γ(Z, i ⁻¹ᵁ U) ((pushforward π i H).obj U) := H.isScalarTower _
  exact {
    toFun := fun x =>
      ∑ j, (show Γ(Z, i ⁻¹ᵁ U) from x j) • H.res ((Opens.map i.base).monotone h) (v j)
    map_add' := fun x y => by
      erw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => add_smul (show Γ(Z, i ⁻¹ᵁ U) from x j) (y j) _
    map_smul' := fun t x => by
      erw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_assoc t (show Γ(Z, i ⁻¹ᵁ U) from x j) _ }

private theorem expand_res {U U' : V.Opens} (h : U ≤ U') (k : U' ≤ D)
    (m : ((pushforwardUnit π i).pow r).obj U') :
    (pushforward π i H).res h (expand i H v U' k m) =
      expand i H v U (h.trans k) (((pushforwardUnit π i).pow r).res h m) := by
  let j := (Opens.map i.base).monotone h
  change H.res j (∑ a,
     (show Γ(Z, i ⁻¹ᵁ U') from m a) • H.res ((Opens.map i.base).monotone k) (v a)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [H.res_smul, H.res_res]
  rfl

/-- The morphism defined by the chosen family of sections. -/
def frameMap (W : V.Opens) (h : W ≤ D) :
    Hom ((pushforwardUnit π i).pow r) ((pushforward π i H).restrOpen W) where
  app U := (expand i H v (U ⊓ W) (inf_le_right.trans h)).comp
    (((pushforwardUnit π i).pow r).res inf_le_left)
  app_smul U a x := by
    let P := (pushforwardUnit π i).pow r
    let j : U ⊓ W ≤ U := inf_le_left
    let b := (V.presheaf.map (homOfLE j).op).hom a
    change expand i H v (U ⊓ W) (inf_le_right.trans h) (P.res j (a • x)) =
      b • expand i H v (U ⊓ W) (inf_le_right.trans h) (P.res j x)
    rw [P.res_smul]
    let c := (i.appLE (U ⊓ W) _ le_rfl).hom b
    change _ = c • (∑ l, (show Γ(Z, i ⁻¹ᵁ (U ⊓ W)) from P.res j x l) •
      H.res ((Opens.map i.base).monotone ((inf_le_right : U ⊓ W ≤ W).trans h)) (v l))
    erw [Finset.smul_sum]
    change (∑ l, (c * (show Γ(Z, i ⁻¹ᵁ (U ⊓ W)) from P.res j x l)) •
      H.res ((Opens.map i.base).monotone ((inf_le_right : U ⊓ W ≤ W).trans h)) (v l)) = _
    apply Finset.sum_congr rfl
    intro l _
    exact mul_smul c (show Γ(Z, i ⁻¹ᵁ (U ⊓ W)) from P.res j x l)
      (H.res ((Opens.map i.base).monotone ((inf_le_right : U ⊓ W ≤ W).trans h)) (v l))
  naturality {U U'} k := by
    let P := (pushforwardUnit π i).pow r
    apply LinearMap.ext
    intro x
    change expand i H v (U ⊓ W) (inf_le_right.trans h) (P.res inf_le_left (P.res k x)) =
      (pushforward π i H).res (inf_le_inf_right W k)
        (expand i H v (U' ⊓ W) (inf_le_right.trans h) (P.res inf_le_left x))
    rw [expand_res, P.res_res, P.res_res]

end Expansion

private theorem zeroBelow {F : OModulePresheaf π} (q : F.IsQuasicoherent)
    (D W : V.affineOpens) (h : W.val ≤ D.val) (zero : Subsingleton (F.obj D.val)) :
    Subsingleton (F.obj W.val) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  let J : Ideal Γ(V, W.val) := LinearMap.ker (LinearMap.toSpanSingleton Γ(V, W.val) _ x)
  have top : Ideal.span (J.radical : Set Γ(V, W.val)) = ⊤ := by
    rw [← W.property.self_le_iSup_basicOpen_iff]
    intro p hp
    obtain ⟨f, g, eq, mem⟩ := exists_basicOpen_le_affine_inter W.property D.property p ⟨hp, h hp⟩
    have vanishes : Subsingleton (F.obj (V.basicOpen f)) := by
      rw [eq]
      let := chartModule D g F
      have := q.localized D g
      have : Subsingleton (LocalizedModule.Away g (F.obj D.val)) :=
        LocalizedModule.subsingleton_iff_support_subset.mpr
          (by rw [(Module.support_eq_empty_iff (R := Γ(V, D.val)) (M := F.obj D.val)).mpr zero]
              exact Set.empty_subset _)
      exact (IsLocalizedModule.iso (.powers g) (chartRes D g F)).surjective.subsingleton
    have hf : f ∈ J.radical := (q W f).2 x (Subsingleton.elim _ _)
    exact Opens.mem_iSup.mpr ⟨⟨f, hf⟩, mem⟩
  have all : J = ⊤ := Ideal.radical_eq_top.mp
    (top_unique (top.ge.trans (Ideal.span_le.mpr (Set.Subset.refl _))))
  have hx : (1 : Γ(V, W.val)) • x = 0 :=
    show (1 : Γ(V, W.val)) ∈ J from all.ge Submodule.mem_top
  exact (one_smul _ x).symm.trans hx

private theorem isoBelow {F G : OModulePresheaf π} (q : F.IsQuasicoherent)
    (q' : G.IsQuasicoherent) (a : Hom F G) (D W : V.affineOpens) (h : W.val ≤ D.val)
    (e : Function.Bijective (a.app D.val)) : Function.Bijective (a.app W.val) := by
  have kernel := zeroBelow (isQuasicoherent_ker a q q') D W h (by
    change Subsingleton ↥(LinearMap.ker (a.app D.val))
    rw [LinearMap.ker_eq_bot.mpr e.1]
    infer_instance)
  have cokernel := zeroBelow (isQuasicoherent_coker a q' q) D W h (by
    change Subsingleton (G.obj D.val ⧸ LinearMap.range (a.app D.val))
    exact Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr e.2))
  refine ⟨LinearMap.ker_eq_bot.mp (bot_unique ?_),
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp cokernel)⟩
  intro x hx
  exact congrArg Subtype.val (@Subsingleton.elim _ kernel ⟨x, hx⟩ 0)

variable {Z : Scheme.{u}} (i : Z ⟶ V) [IsClosedImmersion i] (H : OModulePresheaf (i ≫ π))

omit [IsClosedImmersion i] in
private theorem finiteOn (hc : (pushforward π i H).IsCoherent) (U : V.affineOpens) :
    Module.Finite Γ(Z, i ⁻¹ᵁ U.val) (H.obj (i ⁻¹ᵁ U.val)) := by
  let : Algebra Γ(V, U.val) Γ(Z, i ⁻¹ᵁ U.val) := (i.appLE U.val _ le_rfl).hom.toAlgebra
  let : Module Γ(V, U.val) (H.obj (i ⁻¹ᵁ U.val)) := (pushforward π i H).moduleSections U.val
  have : IsScalarTower Γ(V, U.val) Γ(Z, i ⁻¹ᵁ U.val) (H.obj (i ⁻¹ᵁ U.val)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Γ(V, U.val) (H.obj (i ⁻¹ᵁ U.val)) := hc U
  exact Module.Finite.of_restrictScalars_finite Γ(V, U.val) _ _

private theorem freeOn (q : (pushforward π i H).IsQuasicoherent)
    (U : V.affineOpens) (f : Γ(V, U.val)) (g : Γ(Z, i ⁻¹ᵁ U.val))
    (lift : (i.app U.val).hom f = g)
    (free : Module.Free (Localization.Away g) (LocalizedModule.Away g (H.obj (i ⁻¹ᵁ U.val)))) :
    Module.Free Γ(Z, i ⁻¹ᵁ V.basicOpen f) (H.obj (i ⁻¹ᵁ V.basicOpen f)) := by
  let A := Γ(Z, i ⁻¹ᵁ U.val)
  let M := H.obj (i ⁻¹ᵁ U.val)
  have eq : i ⁻¹ᵁ V.basicOpen f = Z.basicOpen g :=
    (Scheme.preimage_basicOpen i f).trans (by rw [lift])
  have lifted : (i.appLE U.val _ le_rfl).hom f = g := by
    rw [Scheme.Hom.appLE_eq_app, lift]
  have localize : ∀ x : H.obj (i ⁻¹ᵁ V.basicOpen f), ∃ n : ℕ, ∃ y : M,
      H.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y =
        (Z.presheaf.map (homOfLE ((Opens.map i.base).monotone (V.basicOpen_le f))).op).hom
          (g ^ n) • x := by
    intro x
    obtain ⟨n, y, e⟩ := (q U f).1 x
    refine ⟨n, y, e.trans ?_⟩
    rw [pushforward_smul, ← lifted, ← map_pow,
      ← CommRingCat.comp_apply (f := V.presheaf.map _), ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  have kill (y : M) (e : H.res ((Opens.map i.base).monotone (V.basicOpen_le f)) y = 0) :
      ∃ n : ℕ, (g ^ n : A) • y = 0 := by
    obtain ⟨n, hn⟩ := (q U f).2 y e
    refine ⟨n, ?_⟩
    rw [← lifted, ← map_pow]
    exact hn
  suffices deduce : ∀ (W : Z.Opens) (h : W ≤ i ⁻¹ᵁ U.val), W = Z.basicOpen g →
      (∀ x : H.obj W, ∃ n : ℕ, ∃ y : M, H.res h y =
        (Z.presheaf.map (homOfLE h).op).hom (g ^ n) • x) →
      (∀ y : M, H.res h y = 0 → ∃ n : ℕ, (g ^ n : A) • y = 0) →
      Module.Free Γ(Z, W) (H.obj W) from
    deduce _ ((Opens.map i.base).monotone (V.basicOpen_le f)) eq localize kill
  rintro _ h rfl clearDenom detectZero
  let B := Γ(Z, Z.basicOpen g)
  let := H.moduleRestrict h
  let : Algebra A B := (Z.presheaf.map (homOfLE h).op).hom.toAlgebra
  have : IsScalarTower A B (H.obj (Z.basicOpen g)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsLocalization.Away g B := (U.property.preimage i).isLocalization_basicOpen g
  have : IsLocalizedModule.Away g (H.resₗ h) := by
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ detectZero
    · rw [← (Algebra.lsmul A (A := B) A (H.obj (Z.basicOpen g))).commutes]
      exact (IsLocalization.map_units B (⟨g, 1, pow_one g⟩ : Submonoid.powers g)).map _
    · intro x
      obtain ⟨n, y, e⟩ := clearDenom x
      exact ⟨n, y, e.symm⟩
  let L := Localization.Away g
  have u := IsLocalization.Away.algebraMap_isUnit (S := B) g
  let : Algebra L B := (IsLocalization.Away.lift (S := L) g u).toAlgebra
  have : IsScalarTower A L B := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp (S := L) g u).symm
  have : Module.Free L (TensorProduct A L M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers g) M)
  exact Module.Free.of_equiv ((TensorProduct.AlgebraTensorModule.cancelBaseChange A L B B M).trans
    (IsLocalizedModule.isBaseChange (.powers g) B (H.resₗ h)).equiv)

end GenericFrame

open GenericFrame

theorem exists_basicOpen_sections_free_of_isIntegral
    {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
      [IsProper π]
    {Z₀ : TopologicalSpace.Closeds V} (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (H : OModulePresheaf ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ≫ π))
    (hc : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsCoherent)
    (hq : (OModulePresheaf.pushforward π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
      H).IsQuasicoherent) :
    ∃ (U₀ : V.affineOpens) (f : Γ(V, U₀.val)), ((V.basicOpen f : Set V) ∩ Z₀).Nonempty ∧
      ∃ (r : ℕ) (y : Fin r →
        H.obj ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ⁻¹ᵁ U₀.val)),
        ∀ (W : V.Opens) (hW : W ≤ V.basicOpen f), IsAffineOpen W →
          Function.Bijective (fun m : Fin r →
              Γ((Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme,
                (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ⁻¹ᵁ W) =>
            (∑ i, m i • H.res ((TopologicalSpace.Opens.map
                (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι.base).monotone
                  (hW.trans (V.basicOpen_le f))) (y i) :
              H.obj ((Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι ⁻¹ᵁ W))) := by
  let Z := (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme
  let i := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι
  have : IsIntegral Z := hint
  have : IsNoetherian Z := LocallyOfFiniteType.isNoetherian (i ≫ π)
  have range : Set.range i = (Z₀ : Set V) :=
    (Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal Z₀)
  obtain ⟨p, hp⟩ := hZ₀
  obtain ⟨z, rfl⟩ := (Set.ext_iff.mp range p).mpr hp
  obtain ⟨U, aff, mem, _⟩ := Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
    (show i z ∈ (⊤ : V.Opens) from trivial)
  let C : V.affineOpens := ⟨U, aff⟩
  let A := Γ(Z, i ⁻¹ᵁ U)
  let M := H.obj (i ⁻¹ᵁ U)
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨z, mem⟩⟩
  have : IsDomain A := IsIntegral.component_integral _
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨_, aff.preimage i⟩
  have : Module.Finite A M := finiteOn i H hc C
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  obtain ⟨g, regular, freeness, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (nonZeroDivisors A) (LocalizedModule.mkLinearMap (nonZeroDivisors A) M) (FractionRing A)
  obtain ⟨f, lift⟩ := i.app_surjective U aff g
  let D : V.affineOpens := ⟨V.basicOpen f, aff.basicOpen f⟩
  have meet : (i ⁻¹ᵁ D.val : Set Z).Nonempty := by
    change (i ⁻¹ᵁ V.basicOpen f : Set Z).Nonempty
    rw [Scheme.preimage_basicOpen, lift, ← Set.ne_empty_iff_nonempty]
    exact fun empty => nonZeroDivisors.ne_zero regular
      ((basicOpen_eq_bot_iff g).mp (SetLike.ext' empty))
  obtain ⟨w, hw⟩ := meet
  have : Nonempty (i ⁻¹ᵁ D.val) := ⟨⟨w, hw⟩⟩
  let B := Γ(Z, i ⁻¹ᵁ D.val)
  let N := H.obj (i ⁻¹ᵁ D.val)
  have : IsDomain B := IsIntegral.component_integral _
  have : Module.Finite B N := finiteOn i H hc D
  have : Module.Free B N := freeOn i H hq C f g lift freeness
  let r := Module.finrank B N
  let b := Module.finBasis B N
  have one : V.basicOpen (1 : Γ(V, D.val)) = D.val := V.basicOpen_of_isUnit isUnit_one
  refine ⟨D, 1, ⟨i w, one.symm ▸ (show i w ∈ D.val from hw), range ▸ Set.mem_range_self w⟩,
    r, b, ?_⟩
  let a := frameMap i H (D := D.val) (r := r) b D.val le_rfl
  have affInt (W : V.affineOpens) : IsAffineOpen (W.val ⊓ D.val) :=
    AlgebraicGeometry.isAffineOpen_inf_of_isSeparated π W.property D.property
  have restrict (W : V.Opens) (le : W ≤ D.val) :
      Function.Bijective (a.app W) ↔ Function.Bijective (expand i H b W le) := by
    have e := unchanged (pushforward π i H)
      (show W ⊓ D.val ≤ W from inf_le_left) (inf_eq_left.mpr le)
    have fac : ⇑(a.app W) = ⇑((pushforward π i H).res (inf_le_left : W ⊓ D.val ≤ W)) ∘
        ⇑(expand i H b W le) := funext fun x => (expand_res i H b inf_le_left le x).symm
    rw [fac]
    exact e.of_comp_iff' _
  have bij : Function.Bijective (a.app D.val) := by
    apply (restrict _ le_rfl).mpr
    have eq : ⇑(expand i H b D.val le_rfl) = ⇑b.equivFun.symm := by
      funext m
      change (∑ j, (show B from m j) • H.res (le_refl _) (b j)) = _
      erw [H.res_refl, Module.Basis.equivFun_symm_apply]
      rfl
    rw [eq]
    exact b.equivFun.symm.bijective
  intro W hW affine
  have le : W ≤ D.val := hW.trans (V.basicOpen_le (1 : Γ(V, D.val)))
  have qo : (pushforwardUnit π i).IsQuasicoherent :=
    isQuasicoherent_pushforward i (unit (i ≫ π)) (isQuasicoherent_unit (i ≫ π))
  exact (restrict W le).mp (isoBelow (isQuasicoherent_pow r qo)
    (isQuasicoherent_restrOpen D.val affInt hq) a D ⟨W, affine⟩ le bij)

end AlgebraicGeometry.OModulePresheaf
