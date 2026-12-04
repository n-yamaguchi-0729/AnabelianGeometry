/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiberQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.EtaleFundamentalGroups.GaloisCovers.CompactificationFibreConnected
public import Nyll.EtaleFundamentalGroups.Kummer.AdjoinRoot.StrictHenselianGaloisOpenCompactification

/-! # Specialization detects every deck label of a connected cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

universe u

/-- A connected pullback detects the entire original deck quotient under the
actual geometric fundamental-group homomorphism. -/
theorem finiteEtaleGaloisCoverQuotient_comp_fundamentalGroupHom_surjective
    {U X : Scheme.{u}} [ConnectedSpace U] [ConnectedSpace X]
    (j : X ⟶ U) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale U) [IsGalois W] [IsConnected ((FiniteEtale.pullback j).obj W)]
    (w : (FiniteEtale.fiber (x ≫ j)).obj W) :
    Function.Surjective ((finiteEtaleGaloisCoverQuotientMonoidHom (x ≫ j) W inferInstance w).comp
      (FiniteEtale.fundamentalGroupHom j x).toMonoidHom) := by
  let e := (FiniteEtale.pullbackFiberIso j x).app W
  let P := (FiniteEtale.pullback j).obj W
  let w' : (FiniteEtale.fiber x).obj P := e.inv w
  let E := evaluationEquivOfIsGalois (FiniteEtale.fiber (x ≫ j)) W w
  let q := finiteEtaleGaloisCoverQuotientMonoidHom (x ≫ j) W inferInstance w
  have he (a : (FiniteEtale.fiber (x ≫ j)).obj W) : e.hom (e.inv a) = a :=
    ConcreteCategory.congr_hom e.inv_hom_id a
  let : MulAction.IsPretransitive (Aut (FiniteEtale.fiber x)) ((FiniteEtale.fiber x).obj P) :=
    FiberFunctor.isPretransitive_of_isConnected (FiniteEtale.fiber x) P
  intro d
  let u' : (FiniteEtale.fiber x).obj P := e.inv (E d.unop)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut (FiniteEtale.fiber x)) w' u'
  refine ⟨g, MulOpposite.unop_injective (E.injective ?_)⟩
  change E ((q (FiniteEtale.fundamentalGroupHom j x g)).unop) = E d.unop
  have hEval := finiteEtaleGaloisCoverQuotientMonoidHom_evaluation (x ≫ j) W inferInstance w
    (FiniteEtale.fundamentalGroupHom j x g)
  change E ((q (FiniteEtale.fundamentalGroupHom j x g)).unop) =
    (FiniteEtale.fundamentalGroupHom j x g).asIso.hom.app W w at hEval
  have hCompare := FiniteEtale.pullbackFiberIso_hom_fundamentalGroupHom_apply j x g W w'
  change e.hom (g • w') =
    (FiniteEtale.fundamentalGroupHom j x g).asIso.hom.app W (e.hom w') at hCompare
  rw [show e.hom w' = w from he w] at hCompare
  exact hEval.trans (hCompare.symm.trans ((congrArg e.hom hg).trans (he _)))

/-- Every invertible-degree relative Galois cover has its full original
deck quotient on each nonempty, connected geometric fibre of the marked open. -/
theorem relativeGaloisCoverQuotient_geometricFibre_surjective
    (B : CommRingCat.{u}) [IsDomain B] [CharZero B] [IsRegularRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (X : Scheme.{u}) [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec B) [SmoothOfRelativeDimension 1 f] [IsProper f]
    (I : X.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ f)]
    (O : X.Opens) [Nonempty O] (hO : (O : Set X) = (I.support : Set X)ᶜ)
    (W : FiniteEtale (O : Scheme)) [IsGalois W]
    (hUnit : IsUnit ((Nat.card (Aut W) : ℕ) : B))
    {K Ω : Type u} [Field K] [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of K) ⟶ Spec B) [ConnectedSpace (pullback s (O.ι ≫ f) : Scheme)]
    (x : Spec (.of Ω) ⟶ pullback s (O.ι ≫ f)) :
    let b := pullback.snd s (O.ι ≫ f)
    let : ConnectedSpace (O : Scheme) := by
      let : IsIntegral (O : Scheme) := isIntegral_of_isOpenImmersion O.ι
      infer_instance
    ∀ w : (FiniteEtale.fiber (x ≫ b)).obj W,
      Function.Surjective ((finiteEtaleGaloisCoverQuotientMonoidHom (x ≫ b) W inferInstance w).comp
        (FiniteEtale.fundamentalGroupHom b x).toMonoidHom) := by
  intro b hConn w
  obtain ⟨Y, n, i, _, _, _, hSq, hOpen, _, hSmooth, _, hGeom, _⟩ :=
    Kummer.exists_smoothProper_compactification_of_galois_openCover B X f I O hO W hUnit
  let : IsOpenImmersion i := hOpen
  let : SmoothOfRelativeDimension 1 (n ≫ f) := hSmooth
  let : Smooth (n ≫ f) := SmoothOfRelativeDimension.smooth 1 (n ≫ f)
  let : GeometricallyConnected (n ≫ f) := hGeom
  let : IsConnected ((FiniteEtale.pullback b).obj W) :=
    FiniteEtale.isConnected_pullback_of_smoothCompactification f O.ι W n i hSq.w s
  exact finiteEtaleGaloisCoverQuotient_comp_fundamentalGroupHom_surjective b x W w

end EtaleFundamentalGroups
