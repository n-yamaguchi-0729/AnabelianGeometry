/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.GaloisFixedAffineTensor
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoefficientBaseChangeIso
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-! # Effective affine descent from absolute Galois equivariance -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped TensorProduct

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

section SpecModel

variable (k K A B : Type u) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B]

local notation "a" => Spec.algebraMap k K
local notation "f" => Spec.algebraMap k A
local notation "g" => Spec.algebraMap k B

private theorem coefficientBaseChangeIso_comp_pullbackSpecIso (σ : Gal(K/k)) :
    (coefficientBaseChangeIso k K f σ).hom ≫ (pullbackSpecIso k K A).hom =
      (pullbackSpecIso k K A).hom ≫ Spec.map
        (CommRingCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)).toRingHom) := by
  apply (cancel_mono (pullbackSpecIso k K A).inv).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
      pullbackSpecIso_inv_fst, coefficientBaseChangeIso_hom_fst, ← pullbackSpecIso_hom_fst]
    simp only [Category.assoc, ← Spec.map_comp]
    apply congrArg (fun r : CommRingCat.of K ⟶ CommRingCat.of (K ⊗[k] A) =>
      (pullbackSpecIso k K A).hom ≫ Spec.map r)
    apply CommRingCat.hom_ext
    ext x
    change σ x ⊗ₜ[k] (1 : A) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) (x ⊗ₜ[k] (1 : A))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  · rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
      pullbackSpecIso_inv_snd, coefficientBaseChangeIso_hom_snd, ← pullbackSpecIso_hom_snd]
    simp only [Category.assoc, ← Spec.map_comp]
    apply congrArg (fun r : CommRingCat.of A ⟶ CommRingCat.of (K ⊗[k] A) =>
      (pullbackSpecIso k K A).hom ≫ Spec.map r)
    apply CommRingCat.hom_ext
    ext x
    change (1 : K) ⊗ₜ[k] x =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) (1 ⊗ₜ[k] x)
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

/-- A geometric map of affine spectra that is linear over the larger field
and commutes with all its Galois automorphisms descends over the ground field.
The descended map agrees with the given map at the original projection. -/
theorem exists_specHom_of_geometricGalois_equivariant [IsGalois k K]
    (w : (pullback a f : Scheme) ⟶ (pullback a g : Scheme))
    (hw : w ≫ pullback.fst a g = pullback.fst a f)
    (he : ∀ σ : Gal(K/k), (coefficientBaseChangeIso k K f σ).hom ≫ w =
      w ≫ (coefficientBaseChangeIso k K g σ).hom) :
    ∃ v : Spec (.of A) ⟶ Spec (.of B),
      v ≫ g = f ∧ pullback.snd a f ≫ v = w ≫ pullback.snd a g := by
  let F := pullbackSpecIso k K A
  let G := pullbackSpecIso k K B
  let w₀ := F.inv ≫ w ≫ G.hom
  let R := Spec.preimage w₀
  have hR : Spec.map R = w₀ := Spec.map_preimage w₀
  have hK : w₀ ≫ Spec.algebraMap K (K ⊗[k] B) = Spec.algebraMap K (K ⊗[k] A) := by
    change (F.inv ≫ w ≫ G.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_fst', hw, pullbackSpecIso_inv_fst']
  have hK' : R.hom.comp (algebraMap K (K ⊗[k] B)) = algebraMap K (K ⊗[k] A) := by
    have hS : CommRingCat.ofHom (R.hom.comp (algebraMap K (K ⊗[k] B))) =
        CommRingCat.ofHom (algebraMap K (K ⊗[k] A)) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      change Spec.map R ≫ Spec.algebraMap K (K ⊗[k] B) = _
      rw [hR]
      exact hK
    exact congrArg CommRingCat.Hom.hom hS
  let rK : (K ⊗[k] B) →ₐ[K] (K ⊗[k] A) :=
    { R.hom with commutes' := fun z => DFunLike.congr_fun hK' z }
  let r := rK.restrictScalars k
  have hEquivariant (σ : Gal(K/k)) :
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)).comp r =
        r.comp (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B)) := by
    let S := CommRingCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)).toRingHom
    let T := CommRingCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B)).toRingHom
    have hS := coefficientBaseChangeIso_comp_pullbackSpecIso k K A σ
    have hT := coefficientBaseChangeIso_comp_pullbackSpecIso k K B σ
    have hF : Spec.map S ≫ F.inv = F.inv ≫ (coefficientBaseChangeIso k K f σ).hom := by
      apply (cancel_mono F.hom).mp
      rw [Category.assoc, F.inv_hom_id, Category.comp_id, Category.assoc, hS,
        F.inv_hom_id_assoc]
    have hIso : Spec.map S ≫ w₀ = w₀ ≫ Spec.map T := by
      change Spec.map S ≫ (F.inv ≫ w ≫ G.hom) = (F.inv ≫ w ≫ G.hom) ≫ Spec.map T
      rw [← Category.assoc, hF, Category.assoc,
        ← Category.assoc (coefficientBaseChangeIso k K f σ).hom w G.hom,
        he σ, Category.assoc w, hT]
      simp only [Category.assoc]
      rfl
    have heq : R ≫ S = T ≫ R := by
      apply Spec.map_injective
      simpa only [Spec.map_comp, hR] using hIso
    exact AlgHom.ext fun z => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) z
  have hFixed (z : B) (σ : Gal(K/k)) :
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)
          (r (Algebra.TensorProduct.includeRight z)) =
        r (Algebra.TensorProduct.includeRight z) := by
    have ht := DFunLike.congr_fun (hEquivariant σ)
      (Algebra.TensorProduct.includeRight (R := k) (A := K) z)
    change _ = r (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B) (1 ⊗ₜ[k] z)) at ht
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at ht
    exact ht
  obtain ⟨j, hj⟩ :=
    Algebra.TensorProduct.exists_algHom_of_galoisFixed_includeRight k K B A r hFixed
  let v := Spec.map (CommRingCat.ofHom j.toRingHom)
  refine ⟨v, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom j.toRingHom) ≫ Spec.algebraMap k B = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext j.commutes
  · let iA := CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom
    let iB := CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B).toRingHom
    have hQ : Spec.map iA ≫ v = w₀ ≫ Spec.map iB := by
      rw [← hR]
      change Spec.map iA ≫ Spec.map (CommRingCat.ofHom j.toRingHom) =
        Spec.map R ≫ Spec.map iB
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext hj
    have hNat : F.hom ≫ w₀ = w ≫ G.hom := F.hom_inv_id_assoc _
    have hIA : F.hom ≫ Spec.map iA = pullback.snd a f := pullbackSpecIso_hom_snd k K A
    have hIB : G.hom ≫ Spec.map iB = pullback.snd a g := pullbackSpecIso_hom_snd k K B
    calc
      pullback.snd a f ≫ v = F.hom ≫ (Spec.map iA ≫ v) := by
        rw [← Category.assoc, hIA]
      _ = F.hom ≫ (w₀ ≫ Spec.map iB) := congrArg (F.hom ≫ ·) hQ
      _ = w ≫ pullback.snd a g := by
        rw [← Category.assoc, hNat, Category.assoc, hIB]

end SpecModel


section Affine

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsGalois k K]

local notation "a" => Spec.algebraMap k K

omit [IsGalois k K] in
private theorem coefficientBaseChangeSchemeIso_commutes
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (I : X ≅ Y) (hI : I.hom ≫ g = f) (σ : Gal(K/k)) :
    (coefficientBaseChangeIso k K f σ).hom ≫ (coefficientBaseChangeSchemeIso a f g I hI).hom =
      (coefficientBaseChangeSchemeIso a f g I hI).hom ≫ (coefficientBaseChangeIso k K g σ).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientBaseChangeSchemeIso_fst,
      coefficientBaseChangeIso_hom_fst]
    rw [← Category.assoc, coefficientBaseChangeSchemeIso_fst]
  · simp only [Category.assoc, coefficientBaseChangeSchemeIso_snd,
      coefficientBaseChangeIso_hom_snd]
    rw [← Category.assoc, coefficientBaseChangeIso_hom_snd]

/-- Galois-equivariant maps of the literal geometric affine schemes descend
along the original projections, including for infinite Galois extensions. -/
theorem exists_affineHom_of_geometricGalois_equivariant
    {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (w : (pullback a f : Scheme) ⟶ (pullback a g : Scheme))
    (hw : w ≫ pullback.fst a g = pullback.fst a f)
    (he : ∀ σ : Gal(K/k), (coefficientBaseChangeIso k K f σ).hom ≫ w =
      w ≫ (coefficientBaseChangeIso k K g σ).hom) :
    ∃ v : X ⟶ Y, v ≫ g = f ∧ pullback.snd a f ≫ v = w ≫ pullback.snd a g := by
  let A := Γ(X, ⊤)
  let B := Γ(Y, ⊤)
  let X₀ := X.isoSpec
  let Y₀ := Y.isoSpec
  let : Algebra k A := (Spec.preimage (X₀.inv ≫ f)).hom.toAlgebra
  let : Algebra k B := (Spec.preimage (Y₀.inv ≫ g)).hom.toAlgebra
  let f₀ := Spec.algebraMap k A
  let g₀ := Spec.algebraMap k B
  have hF : f₀ = X₀.inv ≫ f := Spec.map_preimage _
  have hG : g₀ = Y₀.inv ≫ g := Spec.map_preimage _
  have hX : X₀.hom ≫ f₀ = f := by rw [hF, X₀.hom_inv_id_assoc]
  have hY : Y₀.hom ≫ g₀ = g := by rw [hG, Y₀.hom_inv_id_assoc]
  have hX' : X₀.inv ≫ f = f₀ := hF.symm
  let IX := coefficientBaseChangeSchemeIso a f₀ f X₀.symm hX'
  let IY := coefficientBaseChangeSchemeIso a g g₀ Y₀ hY
  let w₀ := IX.hom ≫ w ≫ IY.hom
  have hIXfst : IX.hom ≫ pullback.fst a f = pullback.fst a f₀ :=
    coefficientBaseChangeSchemeIso_fst a f₀ f X₀.symm hX'
  have hIYfst : IY.hom ≫ pullback.fst a g₀ = pullback.fst a g :=
    coefficientBaseChangeSchemeIso_fst a g g₀ Y₀ hY
  have hw₀ : w₀ ≫ pullback.fst a g₀ = pullback.fst a f₀ := by
    simp only [w₀, Category.assoc, hIYfst, hw, hIXfst]
  have he₀ (σ : Gal(K/k)) :
      (coefficientBaseChangeIso k K f₀ σ).hom ≫ w₀ =
        w₀ ≫ (coefficientBaseChangeIso k K g₀ σ).hom := by
    change (coefficientBaseChangeIso k K f₀ σ).hom ≫ IX.hom ≫ w ≫ IY.hom =
      (IX.hom ≫ w ≫ IY.hom) ≫ (coefficientBaseChangeIso k K g₀ σ).hom
    rw [← Category.assoc _ IX.hom, coefficientBaseChangeSchemeIso_commutes k K f₀ f
      X₀.symm hX' σ, Category.assoc, ← Category.assoc _ w, he σ, Category.assoc,
      coefficientBaseChangeSchemeIso_commutes k K g g₀ Y₀ hY σ]
    simp only [Category.assoc]
    rfl
  obtain ⟨v₀, hv₀, hProj⟩ := exists_specHom_of_geometricGalois_equivariant k K A B w₀ hw₀ he₀
  let v := X₀.hom ≫ v₀ ≫ Y₀.inv
  refine ⟨v, ?_, ?_⟩
  · change (X₀.hom ≫ v₀ ≫ Y₀.inv) ≫ g = f
    rw [Category.assoc, Category.assoc, ← hG]
    have hv : v₀ ≫ g₀ = f₀ := hv₀
    exact (congrArg (X₀.hom ≫ ·) hv).trans hX
  · have hIX : IX.hom ≫ pullback.snd a f = pullback.snd a f₀ ≫ X₀.inv :=
      coefficientBaseChangeSchemeIso_snd a f₀ f X₀.symm hX'
    have hIY : IY.hom ≫ pullback.snd a g₀ = pullback.snd a g ≫ Y₀.hom :=
      coefficientBaseChangeSchemeIso_snd a g g₀ Y₀ hY
    let p := pullback.snd a f
    let p₀ := pullback.snd a f₀
    let q := pullback.snd a g
    let q₀ := pullback.snd a g₀
    have hproj : p₀ ≫ v₀ = IX.hom ≫ w ≫ q ≫ Y₀.hom := by
      rw [hProj]
      change (IX.hom ≫ w ≫ IY.hom) ≫ q₀ = _
      rw [Category.assoc, Category.assoc, hIY]
    apply (cancel_epi IX.hom).mp
    change IX.hom ≫ p ≫ (X₀.hom ≫ v₀ ≫ Y₀.inv) = IX.hom ≫ w ≫ q
    rw [← Category.assoc IX.hom p, hIX, Category.assoc, X₀.inv_hom_id_assoc,
      ← Category.assoc p₀, hproj, Category.assoc, Category.assoc, Category.assoc,
      Y₀.hom_inv_id, Category.comp_id]

/-- An isomorphism of geometric affine schemes that commutes with the
Galois action is the actual base change of an isomorphism over the ground field. -/
theorem exists_affineIso_of_geometricGalois_equivariant
    {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (J : (pullback a f : Scheme) ≅ (pullback a g : Scheme))
    (hJ : J.hom ≫ pullback.fst a g = pullback.fst a f)
    (hEq : ∀ σ : Gal(K/k), (coefficientBaseChangeIso k K f σ).hom ≫ J.hom =
      J.hom ≫ (coefficientBaseChangeIso k K g σ).hom) :
    ∃ (I : X ≅ Y) (hI : I.hom ≫ g = f), coefficientBaseChangeSchemeIso a f g I hI = J := by
  have hInv : J.inv ≫ pullback.fst a f = pullback.fst a g := by
    rw [← hJ, J.inv_hom_id_assoc]
  have hInvEq (σ : Gal(K/k)) :
      (coefficientBaseChangeIso k K g σ).hom ≫ J.inv =
        J.inv ≫ (coefficientBaseChangeIso k K f σ).hom := by
    apply (cancel_mono J.hom).mp
    apply (cancel_epi J.hom).mp
    simp only [Category.assoc, J.inv_hom_id, J.hom_inv_id_assoc, Category.comp_id]
    exact (hEq σ).symm
  obtain ⟨u, hu, hProj⟩ := exists_affineHom_of_geometricGalois_equivariant k K f g J.hom hJ hEq
  obtain ⟨v, _, hProj'⟩ :=
    exists_affineHom_of_geometricGalois_equivariant k K g f J.inv hInv hInvEq
  let p := pullback.snd a f
  let q := pullback.snd a g
  let : Epi p := Flat.epi_of_flat_of_surjective p
  let : Epi q := Flat.epi_of_flat_of_surjective q
  have hPJ : p ≫ u = J.hom ≫ q := hProj
  have hQJ : q ≫ v = J.inv ≫ p := hProj'
  have hUV : u ≫ v = 𝟙 X := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hPJ, Category.assoc, hQJ, J.hom_inv_id_assoc, Category.comp_id]
  have hVU : v ≫ u = 𝟙 Y := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, hQJ, Category.assoc, hPJ, J.inv_hom_id_assoc, Category.comp_id]
  let I : X ≅ Y := ⟨u, v, hUV, hVU⟩
  have hI : I.hom ≫ g = f := hu
  refine ⟨I, hI, Iso.ext ?_⟩
  apply pullback.hom_ext
  · rw [coefficientBaseChangeSchemeIso_fst, hJ]
  · rw [coefficientBaseChangeSchemeIso_snd]
    exact hProj

end Affine

end AnabelianGeometry.ArithmeticIsomorphisms
