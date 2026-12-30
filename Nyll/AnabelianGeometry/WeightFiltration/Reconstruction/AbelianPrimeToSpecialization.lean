/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimeToInertiaTriviality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimarySpecializationCoinvariantKernel
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GeometricPrimaryGaloisRepresentation
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativePathComposition
public import Nyll.ProCGroups.FiniteGroups.PrimeSigma
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion

/-! # Inertia coinvariants away from the specialization kernel prime -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u v

section

variable {A B : Type u} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace A] [CompactSpace B]
  [T2Space A] [T2Space B] [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B]

/-- A surjective abelian map with pro-p kernel is bijective on every other
primary quotient. -/
theorem primaryQuotientMap_bijective_of_surjective_proP_ker
    (f : A →ₜ* B) (hf : Function.Surjective f) (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hker : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker) :
    Function.Bijective (primaryQuotientMap q f) := by
  have hle : f.ker ≤ proCResidualCore (FiniteGroupClass.pGroup q) A := by
    rw [← FiniteGroupClass.sigmaGroup_singleton_eq_pGroup q]
    exact subgroup_le_sigmaResidualCore_of_proP p (by simpa only [Set.mem_singleton_iff] using hpq)
      f.ker hker
  constructor
  · apply (injective_iff_map_eq_one (primaryQuotientMap q f)).mpr
    intro a ha
    let b := primaryQuotientSection q A a
    have hb : f b = 1 := by
      change f (primaryQuotientSection q A a) = 1
      rw [primaryQuotientSection_naturality, ha, map_one]
    have hb' := (QuotientGroup.eq_one_iff (N := proCResidualCore (FiniteGroupClass.pGroup q) A)
      b).mpr (hle hb)
    exact (primaryQuotientSection_projection q A a).symm.trans hb'
  · intro b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective
      (proCResidualCore (FiniteGroupClass.pGroup q) B) b
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨_, primaryQuotientMap_apply_mk q f a⟩

end

section

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [IsSepClosure k L]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k L) f : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k L) f)

local notation "G" => π₁ᵉᵗ(x)
local notation "P" => π₁ᵉᵗ(x ≫ pullback.snd (Spec.algebraMap k L) f)
local notation "ι" => fundamentalGroupHom (pullback.snd (Spec.algebraMap k L) f) x

/-- Any geometric primary specialization that injects and factors through the
arithmetic group identifies the torsion-free inertia coinvariants. -/
theorem exists_primarySpecializationCoinvariantEquiv_of_arithmeticFactorization
    (q : ℕ) [Fact q.Prime] {I : Type v} [Monoid I] (σ : I →* Gal(L/k))
    {H : Type (u + 1)} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    [Module.IsTorsionFree ℤ_[q] (Additive (AbelianProPQuotient q H))]
    (r : P →ₜ* TopologicalAbelianization H)
    (s : TopologicalAbelianization G →ₜ* TopologicalAbelianization H)
    (hs : ∀ z, s (TopologicalAbelianization.mk G z) = r (ι z))
    (hSurj : Function.Surjective s) :
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
      totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator H)
        (Subgroup.isClosed_closedCommutator H)
    let Q := Additive (AbelianProPQuotient q G)
    let ρ : Representation ℤ_[q] I Q :=
      (geometricPrimaryGaloisRepresentation k L f x q (ContinuousMulEquiv.refl _)).comp σ
    Function.Injective (primaryQuotientMap q s) →
    ∃ e : (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[q] ρ.Coinvariants) ≃ₗ[ℤ_[q]]
      Additive (AbelianProPQuotient q H),
      ∀ z : G, e (inertiaTorsionFreeProjection q ρ
        (Additive.ofMul (AbelianProPQuotient.mk q G z))) =
        Additive.ofMul (primaryQuotientMap q s (AbelianProPQuotient.mk q G z)) := by
  intro hDisc Q ρ hInj
  let : TotallyDisconnectedSpace (TopologicalAbelianization H) := hDisc
  have hTrivial (i : I) (a : Q) : ρ i a = a := by
    obtain ⟨z, hz⟩ := AbelianProPQuotient.surjective_mk q G a.toMul
    have ha : a = Additive.ofMul (AbelianProPQuotient.mk q G z) :=
      (congrArg Additive.ofMul hz).symm
    rw [ha]
    apply Additive.toMul.injective
    rw [show ρ i = geometricPrimaryGaloisRepresentation k L f x q
      (ContinuousMulEquiv.refl _) (σ i) from rfl, geometricPrimaryGaloisRepresentation_toMul]
    change geometricPrimaryGaloisAut k L f x q (σ i) (AbelianProPQuotient.mk q G z) = _
    let π := arithmeticFundamentalGroupHom k L f (x ≫ pullback.snd (Spec.algebraMap k L) f)
    let T := geometricFundamentalGroupKernelEquiv k L X f x
    obtain ⟨c, hc⟩ := (arithmetic_exactSequence_of_isSepClosure k L X f x).2.1 (σ i)
    let g := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.toMonoidHom.ker c (T z)
    let b := T.symm g
    have hb : ι b = c * ι z * c⁻¹ := congrArg Subtype.val (T.apply_symm_apply g)
    have hAct := geometricPrimaryGaloisAut_mk_of_conjugate k L f x q c z b hb
    rw [hc] at hAct
    rw [hAct]
    apply hInj
    change primaryQuotientMap q s (QuotientGroup.mk' _ (TopologicalAbelianization.mk G b)) =
      primaryQuotientMap q s (QuotientGroup.mk' _ (TopologicalAbelianization.mk G z))
    rw [primaryQuotientMap_apply_mk, primaryQuotientMap_apply_mk, hs b, hs z]
    congr 1
    rw [hb, map_mul, map_mul, map_inv, mul_comm (r c) (r (ι z)), mul_assoc,
      mul_inv_cancel, mul_one]
  let s₀ := continuousHom_padicLinearMap q (AbelianProPQuotient.hasOpenNormalBasisInClass q G)
    (AbelianProPQuotient.hasOpenNormalBasisInClass q H) (primaryQuotientMap q s)
  have hInv (i : I) : s₀.comp (ρ i) = s₀ :=
    LinearMap.ext fun a => congrArg s₀ (hTrivial i a)
  have hBij : Function.Bijective s₀ := by
    refine ⟨hInj, ?_⟩
    intro b
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective
      (proCResidualCore (FiniteGroupClass.pGroup q) (TopologicalAbelianization H)) b.toMul
    obtain ⟨a, rfl⟩ := hSurj u
    refine ⟨Additive.ofMul (QuotientGroup.mk' _ a), ?_⟩
    change Additive.ofMul (primaryQuotientMap q s (QuotientGroup.mk' _ a)) = b
    rw [primaryQuotientMap_apply_mk, hu]
    rfl
  let d := inertiaTorsionFreeDescent q ρ s₀ hInv
  refine ⟨LinearEquiv.ofBijective d
    (inertiaTorsionFreeDescent_bijective_of_bijective_specialization q ρ s₀ hInv hBij), ?_⟩
  intro z
  exact inertiaTorsionFreeDescent_projection q ρ s₀ hInv
    (Additive.ofMul (AbelianProPQuotient.mk q G z))

end

/-- A relative abelian lift on the total family factors through the pointed
arithmetic group of any intermediate presentation of its generic fibre. -/
theorem exists_arithmeticFactorization_of_relativeAbelianLift
    {Y X S : Scheme.{u}} {Ω Λ : Type u} [Field Ω] [Field Λ]
    (a : Y ⟶ S) (j : Y ⟶ X) (b : X ⟶ S) (h : a = j ≫ b)
    (x : Spec (.of Ω) ⟶ Y) (y : Spec (.of Λ) ⟶ S)
    (t : fiber (x ≫ a) ≅ fiber y)
    {A : Type v} [CommGroup A] [TopologicalSpace A] (r : π₁ᵉᵗ(y) →ₜ* A) :
    ∃ r₀ : π₁ᵉᵗ(x ≫ j) →ₜ* A, ∀ z : π₁ᵉᵗ(x),
      r₀ (fundamentalGroupHom j x z) = r (continuousConjAut t (fundamentalGroupHom a x z)) := by
  let e : (x ≫ j) ≫ b = x ≫ a :=
    (Category.assoc x j b).trans (congrArg (x ≫ ·) h.symm)
  let t₀ := eqToIso (congrArg fiber e) ≪≫ t
  refine ⟨r.comp ((ContinuousMonoidHom.ofClass (continuousConjAut t₀)).comp
    (fundamentalGroupHom b (x ≫ j))), fun z => ?_⟩
  exact congrArg r (relativePath_apply_of_factorization a j b h x y t z)

end AnabelianGeometry.WeightFiltration
