/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildGeometricCharacters
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-!
# The original arithmetic marking of the tame fundamental group

Boundary wild inertia acts trivially on constants, so the original arithmetic
map descends along restriction to tame covers at every geometric point.
At a prime invertible in the base field, this restriction also compares the
actual geometric kernels on abelian primary quotients.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

universe u v

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ωη" => SeparableClosure U.functionField
local notation "s" => U.fromSpecStalk (genericPoint U)
local notation "η" => Spec.algebraMap F Ωη ≫ s

private theorem tameProjection_generic_ker_le_arithmetic :
    (tameProjection c j η).toMonoidHom.ker ≤
      (arithmeticFundamentalGroupHom k κ (j ≫ c) η).toMonoidHom.ker := by
  let : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
  let : Algebra k Ωη := ((algebraMap F Ωη).comp (algebraMap k F)).toAlgebra
  let : IsScalarTower k F Ωη := IsScalarTower.of_algebraMap_eq' rfl
  let a : κ →ₐ[k] Ωη := IsSepClosed.lift
  let : Algebra κ Ωη := a.toRingHom.toAlgebra
  let : IsScalarTower k κ Ωη := IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
  have hbase : (s ≫ j) ≫ c = Spec.algebraMap k F :=
    (Category.assoc s j c).trans (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  have h := (boundaryWildKernel_le_ker_iff k F Ωη c j s
    (arithmeticFundamentalGroupHom k κ (j ≫ c) η)).mpr
    (fun x hx _ _ hg =>
      normalizationWildImageAt_le_arithmetic_ker k F Ωη c j s κ hbase x hx hg)
  rw [tameProjection_ker c j]
  exact h

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x

/-- At the specified geometric point, the original tame quotient kills only
elements in the geometric kernel of the arithmetic projection. -/
theorem tameProjection_ker_le_arithmetic :
    (tameProjection c j x).toMonoidHom.ker ≤ (π).toMonoidHom.ker := by
  obtain ⟨t⟩ := nonempty_fiber_iso η x
  obtain ⟨a, ha⟩ := arithmeticFundamentalGroupHom_fiberIso_conjugate k κ (j ≫ c) η x t
  let e := continuousConjAut t
  let et := tameBasepointChange c j t
  intro g hg
  let d := e.symm g
  have hd : tameProjection c j η d = 1 := by
    apply et.injective
    rw [map_one]
    have hs := tameBasepointChange_projection c j t d
    change et (tameProjection c j η d) = tameProjection c j x (e d) at hs
    rw [show e d = g from e.apply_symm_apply g] at hs
    exact hs.trans hg
  have h := ha d
  change π (e d) = a * arithmeticFundamentalGroupHom k κ (j ≫ c) η d * a⁻¹ at h
  have hdarith : arithmeticFundamentalGroupHom k κ (j ≫ c) η d = 1 :=
    tameProjection_generic_ker_le_arithmetic k κ c j hd
  rw [show e d = g from e.apply_symm_apply g, hdarith, mul_one, mul_inv_cancel] at h
  exact h

/-- The actual tame arithmetic projection retains the original arithmetic
marking at an arbitrary chosen geometric point. -/
def tameArithmeticProjection : π₁ᵗ(c, j, x) →ₜ* Gal(κ/k) :=
  (exists_continuous_factor_of_surjective
    (tameProjection c j x) (tameProjection_surjective c j x) π
    (tameProjection_ker_le_arithmetic k κ c j x)).choose

/-- The tame arithmetic map preserves the label of each original representative. -/
theorem tameArithmeticProjection_apply_projection (g : π₁ᵉᵗ(x)) :
    tameArithmeticProjection k κ c j x (tameProjection c j x g) = π g :=
  congrArg (fun q : π₁ᵉᵗ(x) →ₜ* Gal(κ/k) => q g)
    (exists_continuous_factor_of_surjective
      (tameProjection c j x) (tameProjection_surjective c j x) π
      (tameProjection_ker_le_arithmetic k κ c j x)).choose_spec

local notation "πt" => tameArithmeticProjection k κ c j x

/-- Tame restriction on the actual kernel of the original arithmetic map. -/
def tameArithmeticGeometricProjection : (π).toMonoidHom.ker →ₜ* (πt).toMonoidHom.ker :=
  { toMonoidHom := ((tameProjection c j x).toMonoidHom.comp (π).toMonoidHom.ker.subtype).codRestrict
      (πt).toMonoidHom.ker
      (fun g => (tameArithmeticProjection_apply_projection k κ c j x g.val).trans g.property)
    continuous_toFun := ((tameProjection c j x).continuous.comp
      continuous_subtype_val).subtype_mk _ }

/-- Every tame geometric element lifts to an original geometric element. -/
theorem tameArithmeticGeometricProjection_surjective :
    Function.Surjective (tameArithmeticGeometricProjection k κ c j x) := by
  intro g
  obtain ⟨h, hh⟩ := tameProjection_surjective c j x g.val
  have hgeo : π h = 1 :=
    (tameArithmeticProjection_apply_projection k κ c j x h).symm.trans
      ((congrArg πt hh).trans g.property)
  exact ⟨⟨h, hgeo⟩, Subtype.ext hh⟩

omit [IsAlgClosure k κ] [IsSepClosure k κ] in
/-- A continuous pro-ell character of a closed subgroup containing the tame
projection kernel kills that kernel when ell is invertible in the base field. -/
theorem tameProjection_closedSubgroup_character_eq_one
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (B : Subgroup (π₁ᵉᵗ(x))) (hB : IsClosed (B : Set (π₁ᵉᵗ(x))))
    (hNB : (tameProjection c j x).toMonoidHom.ker ≤ B)
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hH : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup ℓ) H)
    (χ : B →ₜ* H) (g : B) (ht : tameProjection c j x g.val = 1) : χ g = 1 := by
  rcases CharP.exists' k with hzero | ⟨r, hr, hchar⟩
  · let : CharZero k := hzero
    have hval : g.val = 1 := (tameProjection_bijective_of_charZero c j x).injective
      (ht.trans (map_one (tameProjection c j x)).symm)
    rw [show g = 1 from Subtype.ext hval]
    exact map_one χ
  · let : Fact r.Prime := hr
    let : CharP k r := hchar
    have hrℓ : r ≠ ℓ := fun heq => hℓ.ne_zero (heq ▸ CharP.cast_eq_zero k r)
    obtain ⟨t⟩ := nonempty_fiber_iso η x
    let e := continuousConjAut t
    let et := tameBasepointChange c j t
    let A := B.comap e.toMonoidHom
    let d := e.symm g.val
    have hdA : d ∈ A := by
      change e d ∈ B
      rw [show e d = g.val from e.apply_symm_apply g.val]
      exact g.property
    have hdwild : d ∈ boundaryWildKernel k F Ωη c j s := by
      rw [← tameProjection_ker c j]
      change tameProjection c j η d = 1
      apply et.injective
      rw [map_one]
      have hs := tameBasepointChange_projection c j t d
      change et (tameProjection c j η d) = tameProjection c j x (e d) at hs
      rw [show e d = g.val from e.apply_symm_apply g.val] at hs
      exact hs.trans ht
    have hNA : boundaryWildKernel k F Ωη c j s ≤ A := by
      rw [← tameProjection_ker c j]
      intro z hz
      apply hNB
      change tameProjection c j x (e z) = 1
      have h := tameBasepointChange_projection c j t z
      change et (tameProjection c j η z) = tameProjection c j x (e z) at h
      rw [show tameProjection c j η z = 1 from hz, map_one] at h
      exact h.symm
    let f := ContinuousMonoidHom.restrictPreimage (ContinuousMonoidHom.toContinuousMonoidHom e) B
    have hχ := boundaryWild_subgroup_character_eq_one k F Ωη c j s r ℓ hrℓ A
      (hB.preimage e.continuous) hNA hH (χ.comp f) ⟨d, hdA⟩ hdwild
    change χ (f ⟨d, hdA⟩) = 1 at hχ
    rwa [show f ⟨d, hdA⟩ = g from Subtype.ext (e.apply_symm_apply g.val)] at hχ

/-- The projection at a prime invertible in the base kills no further
abelian primary information in the actual arithmetic geometric kernel. -/
theorem tameArithmeticGeometricProjection_ker_le_abelianProP
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    (tameArithmeticGeometricProjection k κ c j x).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (π).toMonoidHom.ker := by
  intro g hg
  exact tameProjection_closedSubgroup_character_eq_one k c j x ℓ hℓ (π).toMonoidHom.ker
    (ContinuousMonoidHom.isClosed_ker π) (tameProjection_ker_le_arithmetic k κ c j x)
    (AbelianProPQuotient.hasOpenNormalBasisInClass ℓ (π).toMonoidHom.ker)
    (AbelianProPQuotient.mk ℓ (π).toMonoidHom.ker) g (congrArg Subtype.val hg)

/-- The two actual geometric kernels have canonically isomorphic abelian
pro-ell quotients at each invertible prime. -/
def tameArithmeticGeometricPrimaryEquiv
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) :
    AbelianProPQuotient ℓ (π).toMonoidHom.ker ≃ₜ*
      AbelianProPQuotient ℓ (πt).toMonoidHom.ker :=
  AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ
    (tameArithmeticGeometricProjection k κ c j x)
    (tameArithmeticGeometricProjection_surjective k κ c j x)
    (tameArithmeticGeometricProjection_ker_le_abelianProP k κ c j x ℓ hℓ)

/-- The primary comparison retains the actual image of each original
geometric representative. -/
theorem tameArithmeticGeometricPrimaryEquiv_apply_mk
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) (g : (π).toMonoidHom.ker) :
    tameArithmeticGeometricPrimaryEquiv k κ c j x ℓ hℓ (AbelianProPQuotient.mk ℓ _ g) =
      AbelianProPQuotient.mk ℓ _ (tameArithmeticGeometricProjection k κ c j x g) :=
  AbelianProPQuotient.equivOfSurjectiveKernelLe_apply_mk ℓ _ _ _ g

/-- The primary comparison intertwines conjugation by a chosen original
arithmetic lift with conjugation by its native tame image. -/
theorem tameArithmeticGeometricPrimaryEquiv_conjugation
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (g : π₁ᵉᵗ(x)) (a : AbelianProPQuotient ℓ (π).toMonoidHom.ker) :
    let E := tameArithmeticGeometricPrimaryEquiv k κ c j x ℓ hℓ
    let f := ContinuousMonoidHom.toContinuousMonoidHom
      (Subgroup.conjNormalContinuousMulEquiv (π).toMonoidHom.ker g)
    let ft := ContinuousMonoidHom.toContinuousMonoidHom
      (Subgroup.conjNormalContinuousMulEquiv (πt).toMonoidHom.ker (tameProjection c j x g))
    E (AbelianProPQuotient.map ℓ f a) = AbelianProPQuotient.map ℓ ft (E a) := by
  dsimp only
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk ℓ (π).toMonoidHom.ker a
  rw [AbelianProPQuotient.map_apply_mk, tameArithmeticGeometricPrimaryEquiv_apply_mk,
    tameArithmeticGeometricPrimaryEquiv_apply_mk, AbelianProPQuotient.map_apply_mk]
  apply congrArg (AbelianProPQuotient.mk ℓ (πt).toMonoidHom.ker)
  apply Subtype.ext
  change tameProjection c j x (g * d.val * g⁻¹) =
    tameProjection c j x g * tameProjection c j x d.val * (tameProjection c j x g)⁻¹
  rw [map_mul, map_mul, map_inv]

section ArithmeticCover

local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)
local notation "Dt" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)
local notation "qt" => tameArithmeticGeometricProjection k κ c j x

/-- Tame restriction retains the primary abelianization on the actual
geometric subgroup of an arithmetic cover. -/
def tameArithmeticCoverPrimaryEquiv
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (H : Subgroup Dt) (hH : IsClosed (H : Set Dt)) :
    AbelianProPQuotient ℓ (H.comap (ContinuousMonoidHom.toMonoidHom qt)) ≃ₜ*
      AbelianProPQuotient ℓ H := by
  let B := H.comap (ContinuousMonoidHom.toMonoidHom qt)
  let q := ContinuousMonoidHom.restrictPreimage qt H
  have hB : IsClosed (B : Set D) := hH.preimage (qt).continuous
  let : CompactSpace B := hB.isClosedEmbedding_subtypeVal.compactSpace
  let A := B.map (Subgroup.subtype D)
  have hA : IsClosed (A : Set (π₁ᵉᵗ(x))) :=
    (hB.isCompact.image continuous_subtype_val).isClosed
  have hAD : A ≤ D := Subgroup.map_subtype_le B
  have hNA : (tameProjection c j x).toMonoidHom.ker ≤ A := by
    intro g hg
    let d : D := ⟨g, tameProjection_ker_le_arithmetic k κ c j x hg⟩
    have hd : qt d = 1 := Subtype.ext (show tameProjection c j x g = 1 from hg)
    refine ⟨d, ?_, rfl⟩
    change qt d ∈ H
    rw [hd]
    exact H.one_mem
  let f : A →ₜ* B :=
    { toMonoidHom := (A.subtype.codRestrict D (fun a => hAD a.property)).codRestrict B
        (fun a => by
          obtain ⟨z, hz, heq⟩ := a.property
          have hz' : (⟨a.val, hAD a.property⟩ : D) = z := Subtype.ext heq.symm
          change (⟨a.val, hAD a.property⟩ : D) ∈ B
          exact hz'.symm ▸ hz)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  apply AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ q
    (ContinuousMonoidHom.restrictPreimage_surjective qt
      (tameArithmeticGeometricProjection_surjective k κ c j x) H)
  intro d hd
  let a : A := ⟨d.val.val, ⟨d.val, d.property, rfl⟩⟩
  have ht : tameProjection c j x a.val = 1 := congrArg (fun z : H => z.val.val) hd
  have hχ := tameProjection_closedSubgroup_character_eq_one k c j x ℓ hℓ A hA hNA
      (AbelianProPQuotient.hasOpenNormalBasisInClass ℓ B)
      ((AbelianProPQuotient.mk ℓ B).comp f) a ht
  exact hχ

/-- Tame restriction on a cover acts on the original geometric representatives. -/
theorem tameArithmeticCoverPrimaryEquiv_apply_mk
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (H : Subgroup Dt) (hH : IsClosed (H : Set Dt))
    (v : H.comap (ContinuousMonoidHom.toMonoidHom qt)) :
    tameArithmeticCoverPrimaryEquiv k κ c j x ℓ hℓ H hH (AbelianProPQuotient.mk ℓ _ v) =
      AbelianProPQuotient.mk ℓ H (ContinuousMonoidHom.restrictPreimage qt H v) := rfl

end ArithmeticCover

section GeometricCover

variable [CompactSpace U] [QuasiSeparatedSpace U]
  [ConnectedSpace ↑(Limits.pullback (Spec.algebraMap k κ) (j ≫ c))]
  (xi : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "x₀" => xi ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "π₀" => arithmeticFundamentalGroupHom k κ (j ≫ c) x₀
local notation "πt₀" => tameArithmeticProjection k κ c j x₀
local notation "e₀" => geometricFundamentalGroupKernelEquiv k κ U (j ≫ c) xi

/-- The original scheme-theoretic geometric group maps onto the geometric
kernel of the native tame arithmetic marking. -/
def geometricTameArithmeticProjection : π₁ᵉᵗ(xi) →ₜ* (πt₀).toMonoidHom.ker :=
  (tameArithmeticGeometricProjection k κ c j x₀).comp
    (ContinuousMonoidHom.toContinuousMonoidHom e₀)

local notation "q₀" => geometricTameArithmeticProjection k κ c j xi

/-- The geometric tame projection is the original fundamental-group map
followed by restriction to tame covers. -/
theorem geometricTameArithmeticProjection_apply (g : π₁ᵉᵗ(xi)) :
    (q₀ g).val = tameProjection c j x₀
      (fundamentalGroupHom (Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)) xi g) := rfl

theorem geometricTameArithmeticProjection_surjective : Function.Surjective q₀ :=
  (tameArithmeticGeometricProjection_surjective k κ c j x₀).comp (e₀).surjective

/-- A closed subgroup of the native tame arithmetic kernel and its full
inverse image in the geometric scheme group have the same primary abelian
quotient at each invertible prime. -/
theorem geometricTameArithmeticPreimage_ker_le_abelianProP
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (B : Subgroup (πt₀).toMonoidHom.ker) (hB : IsClosed (B : Set (πt₀).toMonoidHom.ker)) :
    (ContinuousMonoidHom.restrictPreimage q₀ B).toMonoidHom.ker ≤
      AbelianProPQuotient.kernel ℓ (B.comap (q₀).toMonoidHom) := by
  let S := B.comap (q₀).toMonoidHom
  have hS : IsClosed (S : Set (π₁ᵉᵗ(xi))) := hB.preimage (q₀).continuous
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let a := (ContinuousMonoidHom.subtype (π₀).toMonoidHom.ker).comp
    (ContinuousMonoidHom.toContinuousMonoidHom e₀)
  let A := S.map a.toMonoidHom
  have hA : IsClosed (A : Set (π₁ᵉᵗ(x₀))) := (hS.isCompact.image a.continuous).isClosed
  have hNA : (tameProjection c j x₀).toMonoidHom.ker ≤ A := by
    intro z hz
    let v : (π₀).toMonoidHom.ker := ⟨z, tameProjection_ker_le_arithmetic k κ c j x₀ hz⟩
    let y := (e₀).symm v
    have he : e₀ y = v := (e₀).apply_symm_apply v
    have hy : q₀ y = 1 := by
      apply Subtype.ext
      change tameProjection c j x₀ (e₀ y).val = 1
      rw [he]
      exact hz
    refine ⟨y, ?_, congrArg Subtype.val he⟩
    change q₀ y ∈ B
    rw [hy]
    exact B.one_mem
  have hAπ : A ≤ (π₀).toMonoidHom.ker := by
    rintro _ ⟨z, _, rfl⟩
    exact (e₀ z).property
  let g : A →ₜ* (π₀).toMonoidHom.ker :=
    { toMonoidHom := A.subtype.codRestrict (π₀).toMonoidHom.ker (fun z => hAπ z.property)
      continuous_toFun := continuous_subtype_val.subtype_mk (fun z : A => hAπ z.property) }
  let f₀ := (ContinuousMonoidHom.toContinuousMonoidHom (e₀).symm).comp g
  have hf₀ (z : A) : f₀ z ∈ S := by
    obtain ⟨v, hv, hvz⟩ := z.property
    have he : e₀ v = g z := Subtype.ext hvz
    have hf : f₀ z = v := (e₀).injective (((e₀).apply_symm_apply (g z)).trans he.symm)
    rwa [hf]
  let f : A →ₜ* S :=
    { toMonoidHom := f₀.toMonoidHom.codRestrict S hf₀
      continuous_toFun := f₀.continuous.subtype_mk hf₀ }
  intro z hz
  let v : A := ⟨a z.val, ⟨z.val, z.property, rfl⟩⟩
  have hv : tameProjection c j x₀ v.val = 1 :=
    congrArg (fun b : B => b.val.val) hz
  have hχ := tameProjection_closedSubgroup_character_eq_one k c j x₀ ℓ hℓ A hA hNA
      (AbelianProPQuotient.hasOpenNormalBasisInClass ℓ S)
      ((AbelianProPQuotient.mk ℓ S).comp f) v hv
  change AbelianProPQuotient.mk ℓ S (f v) = 1 at hχ
  have hf : f v = z := Subtype.ext ((e₀).symm_apply_apply z.val)
  rwa [hf] at hχ

/-- The coefficient comparison respects the original geometric covering
subgroups, including kernels of finite characters. -/
def geometricTameArithmeticPreimagePrimaryEquiv
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (B : Subgroup (πt₀).toMonoidHom.ker) (hB : IsClosed (B : Set (πt₀).toMonoidHom.ker)) :
    AbelianProPQuotient ℓ (B.comap (q₀).toMonoidHom) ≃ₜ* AbelianProPQuotient ℓ B := by
  have : CompactSpace (B.comap (q₀).toMonoidHom) :=
    isCompact_iff_compactSpace.mp (hB.preimage (q₀).continuous).isCompact
  exact AbelianProPQuotient.equivOfSurjectiveKernelLe ℓ
    (ContinuousMonoidHom.restrictPreimage q₀ B)
    (ContinuousMonoidHom.restrictPreimage_surjective q₀
      (geometricTameArithmeticProjection_surjective k κ c j xi) B)
    (geometricTameArithmeticPreimage_ker_le_abelianProP k κ c j xi ℓ hℓ B hB)

end GeometricCover

end EtaleFundamentalGroups.Tame
