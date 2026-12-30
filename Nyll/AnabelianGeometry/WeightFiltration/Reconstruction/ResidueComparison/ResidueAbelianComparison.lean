/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Abelian.FinitePowerActionOpenKernel
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.SigmaArithmeticGeometricKernel
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.Abelian.SigmaMixedSpecializationAbelianization
import Mathlib.Tactic.Group

/-! # Geometric abelian comparison modulo the specialization modulus -/

public section

noncomputable section

open ProCGroups.Generation

namespace ProCGroups.Abelian

/-- An arithmetic inner difference disappears on the geometric quotient
modulo the comparison modulus once the arithmetic action is trivial there. -/
theorem arithmeticFirstGeometricMap_modPowers_eq_of_conjugate
    {P B : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group B] [TopologicalSpace B] (π : P →ₜ* B) [CompactSpace π.toMonoidHom.ker]
    (N : ℕ) :
    let q := QuotientGroup.mk'
      (powMonoidHom (α := TopologicalAbelianization π.toMonoidHom.ker) N).range
    (∀ (g : P) (a : TopologicalAbelianization π.toMonoidHom.ker),
      q (conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g a) = q a) →
    ∀ (u v : π.toMonoidHom.ker) (c : ArithmeticFirstQuotient π.toMonoidHom.ker),
      (arithmeticFirstGeometricMap π u : ArithmeticFirstQuotient π.toMonoidHom.ker) =
        c * arithmeticFirstGeometricMap π v * c⁻¹ →
      q (TopologicalAbelianization.mk π.toMonoidHom.ker u) =
        q (TopologicalAbelianization.mk π.toMonoidHom.ker v) := by
  intro q hTrivial u v c h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel π.toMonoidHom.ker) c
  let d := arithmeticFirstGeometricEquiv π
  let x := TopologicalAbelianization.mk π.toMonoidHom.ker u
  let y := TopologicalAbelianization.mk π.toMonoidHom.ker v
  let k := conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g
  have hx : d x = MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker g) (d y) := by
    apply Subtype.ext
    exact h
  have hy : d (k y) = MulAut.conjNormal (arithmeticFirstMk π.toMonoidHom.ker g) (d y) :=
    arithmeticFirstGeometricEquiv_conjugation π g y
  have he : x = k y := d.injective (hx.trans hy.symm)
  exact (congrArg q he).trans (hTrivial g y)

/-- A surjective abelian specialization carries trivial action modulo the
comparison exponent from a generic automorphism to the residue automorphism. -/
theorem powerAction_trivial_of_surjective_intertwiner
    {A B : Type*} [CommGroup A] [CommGroup B] (N : ℕ)
    (sp : A →* B) (hs : Function.Surjective sp)
    (a : MulAut A) (b : MulAut B) (h : ∀ x, b (sp x) = sp (a x)) :
    let qA := QuotientGroup.mk' (powMonoidHom (α := A) N).range
    let qB := QuotientGroup.mk' (powMonoidHom (α := B) N).range
    (∀ x, qA (a x) = qA x) → ∀ y, qB (b y) = qB y := by
  intro qA qB ha y
  have hk : (powMonoidHom (α := A) N).range ≤
      ((powMonoidHom (α := B) N).range).comap sp := by
    rintro x ⟨v, hv⟩
    exact ⟨sp v, (map_pow sp v N).symm.trans (congrArg sp hv)⟩
  let F := QuotientGroup.map _ _ sp hk
  obtain ⟨x, rfl⟩ := hs y
  calc
    qB (b (sp x)) = qB (sp (a x)) := congrArg qB (h x)
    _ = F (qA (a x)) := rfl
    _ = F (qA x) := congrArg F (ha x)
    _ = qB (sp x) := rfl

/-- Trivial action of one lift of a topological generator gives trivial
arithmetic conjugation on the geometric abelianization modulo powers. -/
theorem arithmeticPowerAction_trivial_of_topologicallyGenerating_lift
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [T2Space Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (hπ : Function.Surjective π) (N : ℕ) (z : P)
    (hgen : TopologicallyGenerates ({π z} : Set Γ)) :
    let K := π.toMonoidHom.ker
    let A := TopologicalAbelianization K
    let q := QuotientGroup.mk' (powMonoidHom (α := A) N).range
    (∀ a : A, q (conjugationTopologicalAbelianizationContinuousAut K z a) = q a) →
    ∀ (g : P) (a : A), q (conjugationTopologicalAbelianizationContinuousAut K g a) = q a := by
  intro K A q hz
  let f := QuotientGroup.liftₜ K π le_rfl
  have hf : Function.Bijective f := by
    refine ⟨(QuotientGroup.injective_lift_iff K π.toMonoidHom le_rfl).mpr rfl, ?_⟩
    intro a
    obtain ⟨g, hg⟩ := hπ a
    exact ⟨QuotientGroup.mk' K g, hg⟩
  let e := ContinuousMulEquiv.ofBijectiveCompactToT2 f.toMonoidHom f.continuous hf
  have he : e (QuotientGroup.mk' K z) = π z := rfl
  have hZ : TopologicallyGenerates ({QuotientGroup.mk' K z} : Set (P ⧸ K)) := by
    have ht := topologicallyGenerates_continuousMulEquiv_image e.symm hgen
    simpa only [Set.image_singleton, ← he, e.symm_apply_apply] using ht
  let ρ := quotientConjugationTopologicalAbelianizationMap K
  have hAct (g : P) (a : A) :
      conjugationTopologicalAbelianizationContinuousAut K g a = ρ (QuotientGroup.mk' K g) a := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk K a
    exact conjugationTopologicalAbelianizationContinuousAut_toMulAut_apply_mk K g x
  have hOrbit (a : A) : Continuous (fun g : P ⧸ K => ρ g a) := by
    obtain ⟨x, rfl⟩ := TopologicalAbelianization.surjective_mk K a
    apply (isQuotientMap_quotient_mk'.continuous_iff).mpr
    change Continuous (fun g : P => ρ (QuotientGroup.mk' K g) (TopologicalAbelianization.mk K x))
    simp only [ρ, quotientConjugationTopologicalAbelianizationMap_mk_apply_mk]
    have hConj : Continuous (fun g : P => (MulAut.conjNormal (H := K) g x : K)) := by
      apply Continuous.subtype_mk
      change Continuous (fun g : P => g * (x : P) * g⁻¹)
      exact (continuous_id.mul continuous_const).mul continuous_inv
    exact (TopologicalAbelianization.mkₜ K).continuous.comp hConj
  have h := powerQuotientAction_trivial_of_topologicallyGenerates N ρ hOrbit
    (QuotientGroup.mk' K z) hZ
  intro g a
  rw [hAct]
  exact h (fun x => (congrArg q (hAct z x)).symm.trans (hz x)) (QuotientGroup.mk' K g) a

end ProCGroups.Abelian

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

/-- The comparison on the arithmetic first quotient determines the mod-power
geometric comparison for any path once the arithmetic action is trivial there. -/
theorem arithmeticFirst_modPower_eq_for_geometricComparisonPath
    {X Y : Scheme} (I : X ⟶ Y)
    {Ω Λ : Type} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
    (s t : fiber (x ≫ I) ≅ fiber y)
    {P B : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group B] [TopologicalSpace B]
    (π : P →ₜ* B) [CompactSpace π.toMonoidHom.ker]
    (q : π₁ᵉᵗ(y) →ₜ* P) (N : ℕ)
    (w : π₁ᵉᵗ(x)) (u v : π.toMonoidHom.ker)
    (hu : (u : P) = q (s.conjAut (fundamentalGroupHom I x w)))
    (c : ArithmeticFirstQuotient π.toMonoidHom.ker)
    (hv : arithmeticFirstMk π.toMonoidHom.ker (q (t.conjAut (fundamentalGroupHom I x w))) =
      c * arithmeticFirstGeometricMap π v * c⁻¹) :
    let a := QuotientGroup.mk'
      (powMonoidHom (α := TopologicalAbelianization π.toMonoidHom.ker) N).range
    (∀ (g : P) (z : TopologicalAbelianization π.toMonoidHom.ker),
      a (conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g z) = a z) →
    a (TopologicalAbelianization.mk π.toMonoidHom.ker u) =
      a (TopologicalAbelianization.mk π.toMonoidHom.ker v) := by
  intro a hTrivial
  let f := (arithmeticFirstMk π.toMonoidHom.ker).comp q
  let d : π₁ᵉᵗ(y) := Aut.of (t.symm ≪≫ s)
  have hpath : s.conjAut (fundamentalGroupHom I x w) =
      d * t.conjAut (fundamentalGroupHom I x w) * d⁻¹ := by
    have h := continuousConjAut_eq_conj t s (fundamentalGroupHom I x w)
    exact h
  have hv' : f (t.conjAut (fundamentalGroupHom I x w)) =
      c * arithmeticFirstGeometricMap π v * c⁻¹ := hv
  apply arithmeticFirstGeometricMap_modPowers_eq_of_conjugate π N hTrivial u v (f d * c)
  rw [arithmeticFirstGeometricMap_coe, hu]
  change f (s.conjAut (fundamentalGroupHom I x w)) = _
  rw [hpath, map_mul, map_mul, map_inv, hv']
  group

/-- Transfer a comparison on the original residue arithmetic first quotient
to the geometric fibre modulo powers along the actual coefficient square. -/
theorem residueArithmeticFirst_modPower_eq_of_coefficientSquare
    {U V X Y : Scheme}
    (p : U ⟶ X) (q : V ⟶ Y) (j : U ⟶ V) (i : X ⟶ Y) (hSquare : j ≫ q = p ≫ i)
    {Ω Λ : Type} [Field Ω] [Field Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (t : fiber (x ≫ j) ≅ fiber y) (s : fiber ((x ≫ p) ≫ i) ≅ fiber (y ≫ q))
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ] (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker]
    (a : π₁ᵉᵗ(y ≫ q) →ₜ* P) (δ : π₁ᵉᵗ(y) →ₜ* π.toMonoidHom.ker)
    (hδ : ∀ v, (δ v : P) = a (fundamentalGroupHom q y v))
    (N : ℕ) (z : π₁ᵉᵗ(x)) (v : π.toMonoidHom.ker)
    (c : ArithmeticFirstQuotient π.toMonoidHom.ker)
    (hv : arithmeticFirstMk π.toMonoidHom.ker
        (a (s.conjAut (fundamentalGroupHom i (x ≫ p) (fundamentalGroupHom p x z)))) =
      c * arithmeticFirstGeometricMap π v * c⁻¹) :
    let r := QuotientGroup.mk'
      (powMonoidHom (α := TopologicalAbelianization π.toMonoidHom.ker) N).range
    (∀ (g : P) (b : TopologicalAbelianization π.toMonoidHom.ker),
      r (conjugationTopologicalAbelianizationContinuousAut π.toMonoidHom.ker g b) = r b) →
    r (TopologicalAbelianization.mk π.toMonoidHom.ker
      (δ (t.conjAut (fundamentalGroupHom j x z)))) =
      r (TopologicalAbelianization.mk π.toMonoidHom.ker v) := by
  intro r hTrivial
  have hPoint : (x ≫ p) ≫ i = (x ≫ j) ≫ q := by
    simp only [Category.assoc, hSquare]
  let t' := eqToIso (congrArg fiber hPoint) ≪≫ fiberIsoPushAlong q (x ≫ j) y t
  let u := δ (t.conjAut (fundamentalGroupHom j x z))
  have hGeom : t'.conjAut (fundamentalGroupHom i (x ≫ p) (fundamentalGroupHom p x z)) =
      fundamentalGroupHom q y (t.conjAut (fundamentalGroupHom j x z)) := by
    dsimp only [t']
    rw [Iso.trans_conjAut,
      ArithmeticIsomorphisms.conjugation_fundamentalGroupHom_commuting_square p q j i hSquare x z]
    exact fundamentalGroupHom_conjAut q (x ≫ j) y t (fundamentalGroupHom j x z)
  have hu : (u : P) =
      a (t'.conjAut (fundamentalGroupHom i (x ≫ p) (fundamentalGroupHom p x z))) :=
    (hδ _).trans (congrArg a hGeom.symm)
  exact arithmeticFirst_modPower_eq_for_geometricComparisonPath i (x ≫ p) (y ≫ q) t' s
    π a N (fundamentalGroupHom p x z) u v hu c hv hTrivial

end AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.WeightFiltration

open ProCGroups.Abelian.MixedAbelianProSigma

universe u v

section

variable {P Q G H : Type u} {Γ : Type v}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) (ρ : Q →ₜ* Γ) [CompactSpace π.ker] [CompactSpace ρ.ker]
  (sigma : Set ℕ) (e : G ≃ₜ* π.ker) (f : H ≃ₜ* ρ.ker)
  (R : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma ρ.ker)
  (hR : ∀ g, arithmeticProjection sigma ρ (R g) = arithmeticProjection sigma π g)

local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

/-- The arithmetic first map of the residue comparison acts on the original
geometric representatives by the given full abelian specialization map. -/
theorem residueFirstEquiv_on_specializedGeometricAbelianization
    (V : M[G] ≃ₜ* M[H]) (A : Ab[G] ≃ₜ* Ab[H])
    (hA : ∀ z, TopologicalAbelianization.congr V (a[G] z) = a[H] (A z)) :
    let j := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
    let k := (MixedAbelianProSigma.congr sigma f).trans (arithmeticGeometricKernelEquiv sigma ρ)
    (∀ z, R (j z : ArithmeticQuotient sigma π.ker) = k (V z)) →
    ∀ z : Ab[G],
      firstEquivOfMarked sigma π ρ R hR
          (arithmeticFirstGeometricEquiv π (TopologicalAbelianization.congr e z) :
            ArithmeticFirstQuotient π.ker) =
        (arithmeticFirstGeometricEquiv ρ (TopologicalAbelianization.congr f (A z)) :
            ArithmeticFirstQuotient ρ.ker) := by
  intro j k h z
  obtain ⟨g, rfl⟩ := TopologicalAbelianization.surjective_mk G z
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (kernel sigma H)
    (V (MixedAbelianProSigma.mk sigma g))
  have hw' : MixedAbelianProSigma.mk sigma w = V (MixedAbelianProSigma.mk sigma g) := hw
  have hAw : TopologicalAbelianization.mk H w = A (TopologicalAbelianization.mk G g) := by
    apply (abelianizationMap_mixedQuotient_bijective sigma (G := H)).1
    have hh := congrArg (TopologicalAbelianization.mk M[H]) hw'
    exact hh.trans (hA (TopologicalAbelianization.mk G g))
  have hj : (j (MixedAbelianProSigma.mk sigma g) : ArithmeticQuotient sigma π.ker) =
      arithmeticMk sigma π.ker (e g : P) := by
    rw [ContinuousMulEquiv.trans_apply, MixedAbelianProSigma.congr_apply_mk]
    exact arithmeticGeometricKernelEquiv_apply_mk sigma π (e g)
  have hk : (k (MixedAbelianProSigma.mk sigma w) : ArithmeticQuotient sigma ρ.ker) =
      arithmeticMk sigma ρ.ker (f w : Q) := by
    rw [ContinuousMulEquiv.trans_apply, MixedAbelianProSigma.congr_apply_mk]
    exact arithmeticGeometricKernelEquiv_apply_mk sigma ρ (f w)
  have hRep := h (MixedAbelianProSigma.mk sigma g)
  rw [hj, ← hw', hk] at hRep
  rw [← hAw]
  change firstEquivOfMarked sigma π ρ R hR (arithmeticFirstMk π.ker (e g : P)) =
    arithmeticFirstMk ρ.ker (f w : Q)
  rw [← firstProjection_apply_mk π.ker sigma (e g : P),
    firstEquivOfMarked_firstProjection, hRep, firstProjection_apply_mk]

end

section

variable {G H P : Type u} {Γ : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [Group Γ] [TopologicalSpace Γ]
  (π : P →ₜ* Γ) [CompactSpace π.ker] (sigma : Set ℕ)

local notation "M[" T "]" => MixedAbelianProSigma.Quotient (G := T) sigma
local notation "Ab[" T "]" => TopologicalAbelianization T
local notation "a[" T "]" => TopologicalAbelianization.map (MixedAbelianProSigma.mk (G := T) sigma)

/-- The arithmetic conjugation which intertwines the mixed specialization
also intertwines the full abelian specialization to the residue geometric kernel. -/
theorem residueAbelianSpecialization_equivariant_of_mixed
    (s : M[G] →ₜ* M[H]) (f : Ab[G] →ₜ* Ab[H]) (e : H ≃ₜ* π.ker)
    (hAb : (TopologicalAbelianization.map s).comp (a[G]) = (a[H]).comp f)
    (d : G ≃ₜ* G) (z : P) :
    let j := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
    (∀ v, j (s (MixedAbelianProSigma.congr sigma d v)) =
      MulAut.conjNormal (H := (arithmeticProjection sigma π).ker)
        (arithmeticMk sigma π.ker z) (j (s v))) →
    ∀ a : Ab[G],
      TopologicalAbelianization.congr e (f (TopologicalAbelianization.congr d a)) =
        conjugationTopologicalAbelianizationContinuousAut π.ker z
          (TopologicalAbelianization.congr e (f a)) := by
  intro j h a
  let c := ProCGroups.Subgroup.conjNormalContinuousMulEquiv π.ker z
  let D := (e.trans c).trans e.symm
  have hJ (v : H) :
      (j (MixedAbelianProSigma.mk sigma v) : ArithmeticQuotient sigma π.ker) =
        arithmeticMk sigma π.ker (e v : P) := by
    rw [ContinuousMulEquiv.trans_apply, MixedAbelianProSigma.congr_apply_mk]
    exact arithmeticGeometricKernelEquiv_apply_mk sigma π (e v)
  have he (v : H) : e (D v) = c (e v) := e.apply_symm_apply _
  have hJConj (v : M[H]) :
      j (MixedAbelianProSigma.congr sigma D v) =
        MulAut.conjNormal (H := (arithmeticProjection sigma π).ker)
          (arithmeticMk sigma π.ker z) (j v) := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (kernel sigma H) v
    change j (MixedAbelianProSigma.congr sigma D (MixedAbelianProSigma.mk sigma w)) = _
    apply Subtype.ext
    rw [MixedAbelianProSigma.congr_apply_mk, hJ, he]
    change arithmeticMk sigma π.ker (z * (e w : P) * z⁻¹) =
      arithmeticMk sigma π.ker z * (j (MixedAbelianProSigma.mk sigma w) :
        ArithmeticQuotient sigma π.ker) * (arithmeticMk sigma π.ker z)⁻¹
    rw [hJ, map_mul, map_mul, map_inv]
  have hS (v : M[G]) :
      s (MixedAbelianProSigma.congr sigma d v) =
        MixedAbelianProSigma.congr sigma D (s v) := j.injective ((h v).trans (hJConj (s v)).symm)
  have hComm : f (TopologicalAbelianization.congr d a) =
      TopologicalAbelianization.congr D (f a) := by
    apply (abelianizationMap_mixedQuotient_bijective sigma (G := H)).1
    have hx (v : Ab[G]) : a[H] (f v) = TopologicalAbelianization.map s (a[G] v) :=
      (DFunLike.congr_fun hAb v).symm
    have hy (w : Ab[H]) : a[H] (TopologicalAbelianization.congr D w) =
        TopologicalAbelianization.congr (MixedAbelianProSigma.congr sigma D) (a[H] w) := by
      obtain ⟨u, rfl⟩ := TopologicalAbelianization.surjective_mk H w
      exact congrArg (TopologicalAbelianization.mk M[H])
        (MixedAbelianProSigma.congr_apply_mk sigma D u).symm
    change a[H] (f (TopologicalAbelianization.congr d a)) =
      a[H] (TopologicalAbelianization.congr D (f a))
    rw [hx, hy, hx]
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G a
    exact congrArg (TopologicalAbelianization.mk M[H])
      ((congrArg s (MixedAbelianProSigma.congr_apply_mk sigma d w).symm).trans (hS _))
  rw [hComm]
  obtain ⟨v, hv⟩ := TopologicalAbelianization.surjective_mk H (f a)
  rw [← hv]
  exact congrArg (TopologicalAbelianization.mk π.ker) (he v)

end


section

open ProCGroups.Generation ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

/-- The same mixed specialization transmits trivial action modulo the
comparison modulus from the generic Frobenius to all residue arithmetic elements. -/
theorem residueAbelianPowerAction_trivial_of_mixedFrobenius
    {G H P : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    (π : P →ₜ* Γ) [CompactSpace π.ker] (hπ : Function.Surjective π) (sigma : Set ℕ)
    (s : MixedAbelianProSigma.Quotient (G := G) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := H) sigma)
    (f : TopologicalAbelianization G →ₜ* TopologicalAbelianization H)
    (hf : Function.Surjective f) (e : H ≃ₜ* π.ker)
    (hAb : (TopologicalAbelianization.map s).comp
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f)
    (d : G ≃ₜ* G) (z : ArithmeticQuotient sigma π.ker) (N : ℕ)
    (hgen : TopologicallyGenerates ({arithmeticProjection sigma π z} : Set Γ)) :
    let j := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
    (∀ v, j (s (MixedAbelianProSigma.congr sigma d v)) = MulAut.conjNormal z (j (s v))) →
    let q₁ := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization G) N).range
    (∀ x, q₁ (TopologicalAbelianization.congr d x) = q₁ x) →
    let q₂ := QuotientGroup.mk' (powMonoidHom (α := TopologicalAbelianization π.ker) N).range
    ∀ (g : P) (y : TopologicalAbelianization π.ker),
      q₂ (conjugationTopologicalAbelianizationContinuousAut π.ker g y) = q₂ y := by
  intro j hAct q₁ hTriv q₂
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticKernel sigma π.ker) z
  let E := TopologicalAbelianization.congr e
  let F := (ContinuousMonoidHom.ofClass E).comp f
  let τ := conjugationTopologicalAbelianizationContinuousAut π.ker w
  have hComp (a : TopologicalAbelianization G) :
      τ (F a) = F (TopologicalAbelianization.congr d a) :=
    (residueAbelianSpecialization_equivariant_of_mixed π sigma s f e hAb d w hAct a).symm
  have hFix : ∀ b, q₂ (τ b) = q₂ b :=
    powerAction_trivial_of_surjective_intertwiner N F.toMonoidHom
      (E.surjective.comp hf) (TopologicalAbelianization.congr d).toMulEquiv τ.toMulEquiv hComp hTriv
  exact arithmeticPowerAction_trivial_of_topologicallyGenerating_lift π hπ N w hgen hFix


end

end AnabelianGeometry.WeightFiltration
