/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.Translation
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Topology.Irreducible

/-!
# Etale group homomorphisms onto irreducible algebraic groups

Two nonempty open images, one translated by the prescribed point, meet in an irreducible
target. A rational point of their actual pullback gives two original preimages, whose
quotient maps to that prescribed point. This supplies point surjectivity without properness,
as needed for the vector-group route to finite-dimensional Frobenius-difference
surjectivity.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GroupSchemes

universe u

/-- An etale group homomorphism with irreducible target is surjective on
algebraically closed field points. The source need not be proper. -/
theorem pointMap_surjective_of_etale_of_preirreducible
    {K : Type u} [Field K] [IsAlgClosed K]
    (G H : CommGrp (Over (Spec (CommRingCat.of K))))
    [LocallyOfFiniteType G.X.hom] [PreirreducibleSpace H.X.left]
    (f : G ⟶ H) [Etale f.hom.hom.hom.left] :
    Function.Surjective (fun x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X =>
      x ≫ f.hom.hom.hom) := by
  let S := Spec (CommRingCat.of K)
  let T : Over S := Over.mk (𝟙 S)
  let e : ⊤_ (Over S) ≅ T := terminalIsoIsTerminal Over.mkIdTerminal
  let φ : G.X ⟶ H.X := f.hom.hom.hom
  have : Nonempty G.X.left := ⟨(1 : T ⟶ G.X).left (IsLocalRing.closedPoint K)⟩
  intro x
  let tr : H.X ≅ H.X := translation H (e.hom ≫ x)
  let ψ : G.X ⟶ H.X := φ ≫ tr.hom
  have : IsIso tr.hom.left := inferInstance
  have : Etale ψ.left := by
    change Etale (φ.left ≫ tr.hom.left)
    infer_instance
  obtain ⟨y, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ :=
    nonempty_preirreducible_inter φ.left.isOpenMap.isOpen_range
      ψ.left.isOpenMap.isOpen_range (Set.range_nonempty φ.left) (Set.range_nonempty ψ.left)
  have hab : φ.left a₀ = ψ.left b₀ := ha₀.trans hb₀.symm
  obtain ⟨z₀, _⟩ := Scheme.Pullback.exists_preimage_pullback a₀ b₀ hab
  let P := pullback φ.left ψ.left
  let c : P ⟶ S := pullback.fst φ.left ψ.left ≫ G.X.hom
  have : LocallyOfFiniteType c := inferInstance
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace c
  have hne : (Set.univ : Set P).Nonempty := ⟨z₀, trivial⟩
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints hne isOpen_univ.isLocallyClosed
  let t : S ⟶ P := pointOfClosedPoint c z hz
  have ht : t ≫ c = 𝟙 S := pointOfClosedPoint_comp c z hz
  have hbase : pullback.fst φ.left ψ.left ≫ G.X.hom =
      pullback.snd φ.left ψ.left ≫ G.X.hom := by
    calc
      _ = (pullback.fst φ.left ψ.left ≫ φ.left) ≫ H.X.hom := by
        rw [Category.assoc, φ.w]
      _ = (pullback.snd φ.left ψ.left ≫ ψ.left) ≫ H.X.hom :=
        congrArg (fun h => h ≫ H.X.hom) (pullback.condition (f := φ.left) (g := ψ.left))
      _ = _ := by rw [Category.assoc, ψ.w]
  let a : T ⟶ G.X := Over.homMk (t ≫ pullback.fst φ.left ψ.left) (by
    change (t ≫ pullback.fst φ.left ψ.left) ≫ G.X.hom = 𝟙 S
    rw [Category.assoc]
    exact ht)
  let b : T ⟶ G.X := Over.homMk (t ≫ pullback.snd φ.left ψ.left) (by
    change (t ≫ pullback.snd φ.left ψ.left) ≫ G.X.hom = 𝟙 S
    rw [Category.assoc, ← hbase]
    exact ht)
  have hab' : a ≫ φ = b ≫ ψ := by
    apply Over.OverMorphism.ext
    change (t ≫ pullback.fst φ.left ψ.left) ≫ φ.left =
      (t ≫ pullback.snd φ.left ψ.left) ≫ ψ.left
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hterminal : terminal.from T ≫ e.hom = 𝟙 T :=
    Over.mkIdTerminal.hom_ext _ _
  have htranslated : b ≫ ψ = (b ≫ φ) * x := by
    change b ≫ (φ ≫ (translation H (e.hom ≫ x)).hom) = _
    rw [← Category.assoc, translation_point, ← Category.assoc, hterminal, Category.id_comp]
  refine ⟨a * b⁻¹, ?_⟩
  change (a * b⁻¹) ≫ φ = x
  rw [MonObj.mul_comp, GrpObj.inv_comp, hab', htranslated,
    mul_comm (b ≫ φ) x, mul_assoc, mul_inv_cancel, mul_one]

end AlgebraicGeometry.GroupSchemes
