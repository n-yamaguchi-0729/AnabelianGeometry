/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCongr
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-!
# Original three-step cover labels at the native function-field point

A cover initially realized above an ambient geometric point is repointed at
its own function field's separable closure. The comparison on the cover is
whiskered through the actual covering morphism to construct the comparison
on the base. Consequently subgroup inclusions, original three-step labels
and finite-field arithmetic markings are all retained simultaneously.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] threeStepKernelCompact
  threeStepOpenSubgroupTopologicalGroup threeStepOpenSubgroupCompact

universe u

/-- A comparison of the cover's geometric fibers induces the corresponding
base comparison and identifies its literal covering subgroup. -/
theorem exists_cover_repointing_subgroup_equiv
    {S : Scheme.{u}} [ConnectedSpace S]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (A : FiniteEtale S) [IsConnected A]
    (y : (fiber xi).obj A) (N : Subgroup π₁ᵉᵗ(xi))
    (hy : MulAction.stabilizer π₁ᵉᵗ(xi) y = N)
    (x : Spec (.of Ω') ⟶ A.left) :
    ∃ s : fiber (x ≫ A.hom) ≅ fiber xi,
      ∃ e : π₁ᵉᵗ(x) ≃ₜ*
          N.comap (continuousConjAut s).toMulEquiv.toMonoidHom,
        ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(x ≫ A.hom)) =
          fundamentalGroupHom A.hom x g := by
  let : ConnectedSpace A.left := connectedSpace_left_of_isConnected A
  let p : Spec (.of Ω) ⟶ A.left := (fiberObjEquivHom xi A y).left
  have hp : p ≫ A.hom = xi := (fiberObjEquivHom xi A y).w
  have hlift : (fiberObjEquivHom xi A).symm (Over.homMk p hp) = y := by
    apply (fiberObjEquivHom xi A).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rfl
  have hstab : (hp ▸ MulAction.stabilizer π₁ᵉᵗ(p ≫ A.hom)
      (liftedFiberPointOverComposite A p)) = N := by
    rw [transported_stabilizer_liftedFiberPointOverComposite A p hp, hlift]
    exact hy
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : π₁ᵉᵗ(p) ≃ₜ* N,
      ∀ g, (e₀ g : π₁ᵉᵗ(xi)) = pointedFundamentalGroupHom A.hom p xi hp g := by
    rw [← hstab]
    refine ⟨fundamentalGroupEquivStabilizerOfLiftOfEq A p hp, ?_⟩
    intro g
    exact (fundamentalGroupEquivStabilizerOfLiftOfEq_coe A p hp g).trans
      (pointedFundamentalGroupHom_apply A.hom p xi hp g).symm
  obtain ⟨t⟩ := nonempty_fiber_iso x p
  let u : fiber (x ≫ A.hom) ≅ fiber (p ≫ A.hom) :=
    (pullbackFiberIso A.hom x).symm ≪≫
      Functor.isoWhiskerLeft (pullback A.hom) t ≪≫ pullbackFiberIso A.hom p
  let s : fiber (x ≫ A.hom) ≅ fiber xi := u ≪≫ eqToIso (congrArg fiber hp)
  let b : π₁ᵉᵗ(x ≫ A.hom) ≃ₜ* π₁ᵉᵗ(xi) := continuousConjAut s
  have hcast {z z' : Spec (.of Ω) ⟶ S} (h : z = z') (g : π₁ᵉᵗ(z)) :
      (eqToIso (congrArg fiber h)).conjAut g = h ▸ g := by
    cases h
    rfl
  have hnat (g : π₁ᵉᵗ(x)) : b (fundamentalGroupHom A.hom x g) =
      pointedFundamentalGroupHom A.hom p xi hp (continuousConjAut t g) := by
    change (u ≪≫ eqToIso (congrArg fiber hp)).conjAut
      (fundamentalGroupHom A.hom x g) = _
    rw [Iso.trans_conjAut]
    rw [show u.conjAut (fundamentalGroupHom A.hom x g) =
        fundamentalGroupHom A.hom p (t.conjAut g) from
      fundamentalGroupHom_conjAut A.hom x p t g]
    exact (hcast hp _).trans
      (pointedFundamentalGroupHom_apply A.hom p xi hp (continuousConjAut t g)).symm
  let Nn : Subgroup π₁ᵉᵗ(x ≫ A.hom) := N.comap b.toMulEquiv.toMonoidHom
  let r : Nn ≃ₜ* N := subgroupEquivOfMem b Nn N (fun _ => Iff.rfl)
  let en : π₁ᵉᵗ(x) ≃ₜ* Nn := ((continuousConjAut t).trans e₀).trans r.symm
  refine ⟨s, en, ?_⟩
  intro g
  apply b.injective
  change b (b.symm (e₀ (continuousConjAut t g)).val) = _
  rw [b.apply_symm_apply, he₀]
  exact (hnat g).symm

/-- The actual fiber comparison transports three-step labels and their
covering subgroup at any chosen geometric point of the cover. -/
private theorem exists_threeStep_cover_repointing_at_geometric_point
    (k κ : Type u) [Field k] [Finite k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ]
    {S : Scheme.{u}} [ConnectedSpace S]
    (c : S ⟶ Spec (.of k)) {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [IsSepClosed Ω] [IsSepClosed Ω']
    (xi : Spec (.of Ω) ⟶ S) (A : FiniteEtale S) [IsConnected A]
    (y : (fiber xi).obj A) (x : Spec (.of Ω') ⟶ A.left) :
    let π₀ : π₁ᵉᵗ(xi) →ₜ* Gal(κ/k) := arithmeticFundamentalGroupHom k κ c xi
    ∀ (H : OpenSubgroup (ArithmeticThreeStepQuotient π₀.toMonoidHom.ker))
      [H.toSubgroup.Normal]
      (_ : arithmeticFirstKernel (arithmeticThreeStepProjection
        (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀).toMonoidHom.ker ≤ H.toSubgroup)
      (_ : MulAction.stabilizer π₁ᵉᵗ(xi) y =
        (threeStepCoverPreimage (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀ H).toSubgroup),
    let πn : π₁ᵉᵗ(x ≫ A.hom) →ₜ* Gal(κ/k) :=
      arithmeticFundamentalGroupHom k κ c (x ≫ A.hom)
    ∃ s : fiber (x ≫ A.hom) ≅ fiber xi,
      (∀ g : π₁ᵉᵗ(x ≫ A.hom), π₀ (continuousConjAut s g) = πn g) ∧
      ∃ β : ArithmeticThreeStepQuotient πn.toMonoidHom.ker ≃ₜ*
          ArithmeticThreeStepQuotient π₀.toMonoidHom.ker,
        (∀ g : π₁ᵉᵗ(x ≫ A.hom), β (arithmeticThreeStepMk πn.toMonoidHom.ker g) =
          arithmeticThreeStepMk π₀.toMonoidHom.ker (continuousConjAut s g)) ∧
        (∀ g : ArithmeticThreeStepQuotient πn.toMonoidHom.ker,
          arithmeticThreeStepProjection (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀ (β g) =
            arithmeticThreeStepProjection (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn g) ∧
        let Hn := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom β) H
        Hn.toSubgroup.Normal ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn).toMonoidHom.ker ≤
          Hn.toSubgroup ∧
        ∃ e : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage
            (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn Hn,
          ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(x ≫ A.hom)) = fundamentalGroupHom A.hom x g := by
  intro π₀ H hNormal hfirst hy πn
  have : Algebra.IsSeparable k κ := IsSepClosure.separable
  have : Algebra.IsIntegral k κ := ⟨Algebra.IsSeparable.isIntegral k⟩
  have : T2Space Gal(κ/k) := krullTopology_t2 (K := k) (L := κ)
  let N : Subgroup π₁ᵉᵗ(xi) := (threeStepCoverPreimage π₀ H).toSubgroup
  obtain ⟨s, en, hen⟩ := exists_cover_repointing_subgroup_equiv xi A y N hy x
  let b : π₁ᵉᵗ(x ≫ A.hom) ≃ₜ* π₁ᵉᵗ(xi) := continuousConjAut s
  have hb (g : π₁ᵉᵗ(x ≫ A.hom)) : π₀ (b g) = πn g :=
    arithmeticFundamentalGroupHom_fiberIso_of_finite_base k κ c (x ≫ A.hom) xi s g
  let β : ArithmeticThreeStepQuotient πn.toMonoidHom.ker ≃ₜ*
      ArithmeticThreeStepQuotient π₀.toMonoidHom.ker := arithmeticThreeStepCongr πn π₀ b hb
  have hβ (g : ArithmeticThreeStepQuotient πn.toMonoidHom.ker) :
      arithmeticThreeStepProjection π₀ (β g) =
      arithmeticThreeStepProjection πn g := arithmeticThreeStepCongr_over_base πn π₀ b hb g
  let Hn := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom β) H
  have hfirstn : arithmeticFirstKernel (arithmeticThreeStepProjection πn).toMonoidHom.ker ≤
      Hn.toSubgroup := by
    have hβsymm (g : ArithmeticThreeStepQuotient π₀.toMonoidHom.ker) :
        arithmeticThreeStepProjection πn (β.symm g) =
        arithmeticThreeStepProjection π₀ g := by
      exact (hβ (β.symm g)).symm.trans
        (congrArg (arithmeticThreeStepProjection π₀) (β.apply_symm_apply g))
    exact transportThreeStepCover_first π₀ πn β.symm hβsymm H hfirst
  let Nn : Subgroup π₁ᵉᵗ(x ≫ A.hom) := N.comap b.toMulEquiv.toMonoidHom
  have hNn : (threeStepCoverPreimage πn Hn).toSubgroup = Nn :=
    threeStepCoverPreimage_arithmeticThreeStepCongr πn π₀ b hb H
  refine ⟨s, hb, β, arithmeticThreeStepCongr_apply_mk πn π₀ b hb,
    hβ, ?_, hfirstn, ?_⟩
  · exact (inferInstance : H.toSubgroup.Normal).comap β.toMulEquiv.toMonoidHom
  · change ∃ e : π₁ᵉᵗ(x) ≃ₜ* (threeStepCoverPreimage πn Hn).toSubgroup,
      ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(x ≫ A.hom)) = fundamentalGroupHom A.hom x g
    rw [hNn]
    exact ⟨en, hen⟩

/-- Repoint an actual three-step cover at its native separable closure.
The base comparison is induced from the cover comparison, so the resulting
cover inclusion is the literal fundamental-group map. Its quotient map
retains original representatives and arithmetic labels; no native pointing
comparison or arithmetic-compatibility hypothesis is supplied. -/
theorem exists_native_threeStep_cover_repointing
    (k κ : Type u) [Field k] [Finite k] [Field κ]
    [Algebra k κ] [IsSepClosure k κ]
    {S : Scheme.{u}} [IsIntegral S] [IsNormalIntegral S]
    (c : S ⟶ Spec (.of k)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ S) (A : FiniteEtale S) [IsConnected A]
    (y : (fiber xi).obj A) :
    let π₀ : π₁ᵉᵗ(xi) →ₜ* Gal(κ/k) := arithmeticFundamentalGroupHom k κ c xi
    ∀ (H : OpenSubgroup (ArithmeticThreeStepQuotient π₀.toMonoidHom.ker))
      [H.toSubgroup.Normal]
      (_ : arithmeticFirstKernel (arithmeticThreeStepProjection
        (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀).toMonoidHom.ker ≤ H.toSubgroup)
      (_ : MulAction.stabilizer π₁ᵉᵗ(xi) y =
        (threeStepCoverPreimage (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀ H).toSubgroup),
    let _ : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let x := A.left.genericExtensionMorphism (SeparableClosure A.left.functionField)
    let πn : π₁ᵉᵗ(x ≫ A.hom) →ₜ* Gal(κ/k) :=
      arithmeticFundamentalGroupHom k κ c (x ≫ A.hom)
    ∃ s : fiber (x ≫ A.hom) ≅ fiber xi,
      (∀ g : π₁ᵉᵗ(x ≫ A.hom), π₀ (continuousConjAut s g) = πn g) ∧
      ∃ β : ArithmeticThreeStepQuotient πn.toMonoidHom.ker ≃ₜ*
          ArithmeticThreeStepQuotient π₀.toMonoidHom.ker,
        (∀ g : π₁ᵉᵗ(x ≫ A.hom), β (arithmeticThreeStepMk πn.toMonoidHom.ker g) =
          arithmeticThreeStepMk π₀.toMonoidHom.ker (continuousConjAut s g)) ∧
        (∀ g : ArithmeticThreeStepQuotient πn.toMonoidHom.ker,
          arithmeticThreeStepProjection (P := π₁ᵉᵗ(xi)) (Γ := Gal(κ/k)) π₀ (β g) =
            arithmeticThreeStepProjection (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn g) ∧
        let Hn := preimageOpenSubgroup (ContinuousMonoidHom.toContinuousMonoidHom β) H
        Hn.toSubgroup.Normal ∧
        arithmeticFirstKernel (arithmeticThreeStepProjection
          (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn).toMonoidHom.ker ≤
          Hn.toSubgroup ∧
        ∃ e : π₁ᵉᵗ(x) ≃ₜ* threeStepCoverPreimage
            (P := π₁ᵉᵗ(x ≫ A.hom)) (Γ := Gal(κ/k)) πn Hn,
          ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(x ≫ A.hom)) = fundamentalGroupHom A.hom x g := by
  intro π₀ H hNormal hfirst hy hIntegral x πn
  exact exists_threeStep_cover_repointing_at_geometric_point k κ c xi A y x H hfirst hy

end AlgebraicGeometry.FiniteEtale
