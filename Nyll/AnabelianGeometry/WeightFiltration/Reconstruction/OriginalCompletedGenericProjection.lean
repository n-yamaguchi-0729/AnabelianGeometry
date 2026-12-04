/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.RelativeCoefficientSpecialization

/-! # The projection to the original marked geometric generic fibre -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.WeightFiltration

/-- The actual marked generic fibres over the completed valuation and the
original field are related by the specified extension of geometric coefficients. -/
theorem exists_originalCompletedGenericFibreProjection
    {B S E D T X Q Y : Scheme} (f : X ⟶ B) (b : S ⟶ B) (s : E ⟶ B)
    (u : T ⟶ S) (t : D ⟶ E) (v : T ⟶ D) (h : u ≫ b = v ≫ t ≫ s)
    (d : Q ⟶ S) (a : Q ⟶ X) (hQ : IsPullback d a b f)
    (g : Y ⟶ E) (c : Y ⟶ X) (hY : IsPullback g c s f) :
    let U := pullback u d
    let V := pullback t g
    let dU := pullback.fst u d
    let cU := pullback.snd u d
    let dV := pullback.fst t g
    let cV := pullback.snd t g
    ∃ P : U ⟶ V, IsPullback dU P v dV ∧ P ≫ cV ≫ c = cU ≫ a ∧
      ∀ (α : T ≅ T) (γ : D ≅ D) (hγ : γ.hom ≫ t = t),
        α.hom ≫ v = v ≫ γ.hom →
        ∀ A : U ≅ U, A.hom ≫ dU = dU ≫ α.hom →
          A.hom ≫ cU ≫ a = cU ≫ a →
          A.hom ≫ P = P ≫ (relativeCoefficientIso t g γ hγ).hom := by
  intro U V dU cU dV cV
  have hU : IsPullback dU (cU ≫ a) (v ≫ t ≫ s) f :=
    h ▸ (IsPullback.of_hasPullback u d).paste_vert hQ
  have hV : IsPullback dV (cV ≫ c) (t ≫ s) f :=
    (IsPullback.of_hasPullback t g).paste_vert hY
  let P := hV.lift (dU ≫ v) (cU ≫ a) ((Category.assoc dU v (t ≫ s)).trans hU.w)
  have h₁ : P ≫ dV = dU ≫ v := hV.lift_fst _ _ _
  have h₂ : P ≫ cV ≫ c = cU ≫ a := hV.lift_snd _ _ _
  have hCart : IsPullback dU P v dV := by
    apply (IsPullback.paste_vert_iff hV h₁.symm).mp
    rw [h₂]
    exact hU
  refine ⟨P, hCart, h₂, ?_⟩
  intro α γ hγ hα A hA₁ hA₂
  let G := relativeCoefficientIso t g γ hγ
  change A.hom ≫ P = P ≫ G.hom
  apply hV.hom_ext
  · rw [Category.assoc A.hom, h₁, ← Category.assoc, hA₁, Category.assoc, hα,
      Category.assoc P, relativeCoefficientIso_hom_fst, ← Category.assoc P, h₁]
    exact (Category.assoc dU v γ.hom).symm
  · rw [Category.assoc A.hom, h₂, hA₂, Category.assoc P,
      relativeCoefficientIso_hom_snd_assoc, h₂]

end AnabelianGeometry.WeightFiltration
