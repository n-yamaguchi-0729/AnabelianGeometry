/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.KummerAuxiliaryProduct
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PointedQuotientTransport

/-! # One relative Kummer cover on the two geometric fibres -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.WeightFiltration

/-- Root label comparison along the actual fibre projection and the given
path of fibre functors, evaluated at the original geometric element. -/
theorem kummerCharacter_pullback_roots_labels_of_path
    {S T : Scheme} [ConnectedSpace S] [ConnectedSpace T] (f : S ⟶ T)
    {Ω L : Type} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (x : Spec (.of Ω) ⟶ S) (y : Spec (.of L) ⟶ T)
    (p : FiniteEtale.fiber (x ≫ f) ≅ FiniteEtale.fiber y)
    (C D : Type) [CommGroup C] [CommGroup D] [Finite C] [Finite D] (μ : C ≃* D) :
    let B := AddCommGrpCat.of (Additive C)
    let B' := AddCommGrpCat.of (Additive D)
    let α : B ⟶ B' := AddCommGrpCat.ofHom μ.toMonoidHom.toAdditive
    ∀ (a : Sheaf.H ((constantSheaf T.smallEtaleTopology AddCommGrpCat).obj B) 1)
      (g : Aut (FiniteEtale.fiber x)),
      μ (h1Character B y a (p.conjAut (FiniteEtale.fundamentalGroupHom f x g))) =
        h1Character B' x
          (Sheaf.H.map ((constantSheaf S.smallEtaleTopology AddCommGrpCat).map α) 1
            (constantCohomologyPullback f B 1 a)) g := by
  intro B B' α a g
  have h := DFunLike.congr_fun (h1Character_basePoint B (x ≫ f) y p a)
    (FiniteEtale.fundamentalGroupHom f x g)
  exact (congrArg μ h).trans (kummerCharacter_pullback_roots_labels f x C D μ a g)

/-- The same relative cover realizes all the prescribed geometric product characters.
The isomorphism on each fibre preserves the point transported from the original
point of the relative cover using the supplied fibre-functor path. -/
theorem exists_pointedKummerAuxiliary_of_compatibleProducts
    {B : Type} (b₀ : B) {T : Scheme} [ConnectedSpace T]
    {L : Type} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ T)
    (S : B → Scheme) [∀ b, ConnectedSpace (S b)] (f : ∀ b, S b ⟶ T)
    (Ω : B → Type) [∀ b, Field (Ω b)] [∀ b, IsSepClosed (Ω b)]
    (x : ∀ b, Spec (.of (Ω b)) ⟶ S b)
    (p : ∀ b, FiniteEtale.fiber (x b ≫ f b) ≅ FiniteEtale.fiber y)
    {I : Type} [Finite I] (C : Type) [Group C] [Finite C]
    [TopologicalSpace C] [DiscreteTopology C]
    (D : B → Type) [∀ b, Group (D b)] [∀ b, Finite (D b)]
    [∀ b, TopologicalSpace (D b)] [∀ b, DiscreteTopology (D b)]
    (μ : ∀ b, C ≃* D b) (χ : I → Aut (FiniteEtale.fiber y) →ₜ* C)
    (ψ : ∀ b, I → Aut (FiniteEtale.fiber (x b)) →ₜ* D b)
    (hSurj : ∀ b, Function.Surjective (kummerProductCharacter (ψ b)))
    (hCompare : ∀ b i g,
      μ b (χ i ((p b).conjAut (FiniteEtale.fundamentalGroupHom (f b) (x b) g))) = ψ b i g) :
    ∃ (V : FiniteEtale T) (hV : IsGalois V) (v : (FiniteEtale.fiber y).obj V)
      (eV : (Aut V)ᵐᵒᵖ ≃* (I → C)),
      eV.toMonoidHom.comp (finiteEtaleGaloisCoverQuotientMonoidHom y V hV v) =
        (kummerProductCharacter χ).toMonoidHom ∧
      ∀ b, ∃ (W : FiniteEtale (S b)) (hW : IsGalois W)
        (w : (FiniteEtale.fiber (x b)).obj W) (eW : (Aut W)ᵐᵒᵖ ≃* (I → D b)),
        eW.toMonoidHom.comp (finiteEtaleGaloisCoverQuotientMonoidHom (x b) W hW w) =
          (kummerProductCharacter (ψ b)).toMonoidHom ∧
        ∃ j : W ≅ (FiniteEtale.pullback (f b)).obj V,
          FiniteEtale.pointedPullbackFiberEquiv (f b) (x b) (x b ≫ f b) rfl V
            ((FiniteEtale.fiber (x b)).map j.hom w) = (p b).inv.app V v := by
  let : Fintype I := Fintype.ofFinite I
  let η := kummerProductCharacter χ
  let σ (b : B) := kummerProductCharacter (ψ b)
  let E (b : B) : (I → C) ≃* (I → D b) := MulEquiv.piCongrRight (fun _ ↦ μ b)
  let r (b : B) := FiniteEtale.fundamentalGroupHom (f b) (x b)
  have hc (b : B) (g : Aut (FiniteEtale.fiber (x b))) :
      E b (η ((p b).conjAut (r b g))) = σ b g := funext (fun i ↦ hCompare b i g)
  have hη : Function.Surjective η := by
    intro label
    obtain ⟨g, hg⟩ := hSurj b₀ (E b₀ label)
    exact ⟨(p b₀).conjAut (r b₀ g), (E b₀).injective ((hc b₀ g).trans hg)⟩
  obtain ⟨V, hV, v, eV, hlabelV⟩ :=
    FiniteEtale.exists_galoisCover_quotient_mulEquiv y (I → C) η hη
  refine ⟨V, hV, v, eV, hlabelV, fun b ↦ ?_⟩
  obtain ⟨W, hW, w, eW, hlabelW⟩ :=
    FiniteEtale.exists_galoisCover_quotient_mulEquiv (x b) (I → D b) (σ b) (hSurj b)
  let v' : (FiniteEtale.fiber (x b ≫ f b)).obj V := (p b).inv.app V v
  let d := eV.trans ((E b).trans eW.symm)
  let qV := finiteEtaleGaloisCoverQuotientMonoidHom y V hV v
  let qV' := finiteEtaleGaloisCoverQuotientMonoidHom (x b ≫ f b) V hV v'
  let qW := finiteEtaleGaloisCoverQuotientMonoidHom (x b) W hW w
  have hlabel : d.toMonoidHom.comp (qV'.comp (r b).toMonoidHom) = qW := by
    apply MonoidHom.ext
    intro g
    apply eW.injective
    have ht : qV' (r b g) = qV ((p b).conjAut (r b g)) :=
      finiteEtaleGaloisCoverQuotientMonoidHom_transport (x b ≫ f b) y (p b) V hV v (r b g)
    calc
      eW (d (qV' (r b g))) = E b (eV (qV' (r b g))) := eW.apply_symm_apply _
      _ = E b (eV (qV ((p b).conjAut (r b g)))) := congrArg (fun a ↦ E b (eV a)) ht
      _ = E b (η ((p b).conjAut (r b g))) :=
        congrArg (E b) (DFunLike.congr_fun hlabelV ((p b).conjAut (r b g)))
      _ = σ b g := hc b g
      _ = eW (qW g) := (DFunLike.congr_fun hlabelW g).symm
  exact ⟨W, hW, w, eW, hlabelW,
    FiniteEtale.exists_pointedPullbackCoverIso_of_quotientLabels
      (f b) (x b) W hW w V hV v' d hlabel⟩

end AnabelianGeometry.WeightFiltration
