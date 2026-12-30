/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.KrullDimension
public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-! # Polarised families with full level structure -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace GoodReductionJacobian.RelativeGroupLaw

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (.of S)}
  (L : RelativeGroupLaw S f)

/-- Multiply in index order, so this also works without commutativity. -/
def finComb {T : Scheme.{u}} (t : T ⟶ Spec (.of S)) {m : ℕ}
    (x : Fin m → SchemeHomOver t f) (c : Fin m → ℕ) : SchemeHomOver t f :=
  letI := L.pointGroup t
  let term (i : Fin m) := x i ^ c i
  List.prod (List.ofFn term)

/-- Evaluate level coordinates after specialising the marked sections. -/
def levelValue {m n : ℕ} (P : Fin m → SchemeHomOver (𝟙 (Spec (.of S))) f)
    {k : Type u} [Field k] (sk : S →+* k) (c : Fin m → Fin n) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f :=
  let t := Spec.map (CommRingCat.ofHom sk)
  let special (i : Fin m) := GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) (P i)
  L.finComb t special (fun i => (c i).val)

end GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry

namespace Polarisation

/-- Compare two sheaves on the inverse images of neighbourhoods of each base point. -/
def LocIsoOnBase {S' : Type u} [CommRing S'] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of S')) (M M' : X.Modules) : Prop :=
  ∀ s : Spec (.of S'), ∃ U : (Spec (.of S')).Opens, s ∈ U ∧
    (let F := Scheme.Modules.pullback (g ⁻¹ᵁ U).ι
     Nonempty (F.obj M ≅ F.obj M'))

end Polarisation

/-- Compute the rank using the section module over the residue field. -/
def Scheme.Modules.geomFibreH0Finrank {S : Type u} [CommRing S] {A : Scheme.{u}}
    (f : A ⟶ Spec (.of S)) (M : A.Modules) (k : Type u) [Field k] (sk : S →+* k) : ℕ :=
  let t := Spec.map (CommRingCat.ofHom sk)
  let fibre := (Scheme.Modules.pullback (pullback.fst f t)).obj M
  Module.finrank k (Scheme.Modules.sectionModuleOverBase (pullback.snd f t) fibre ⊤)

/-- The marking identifies geometric torsion with the coordinate space of rank twice
the dimension. The polarisation is specified by a relatively very ample line bundle. -/
structure PolarisedAbelianScheme (g d n : ℕ) (S : Type u) [CommRing S] : Type (u + 1) where
  /-- Underlying scheme. -/
  A : Scheme.{u}
  /-- Structure map to the base. -/
  f : A ⟶ Spec (.of S)
  /-- Group law over the base. -/
  L : RelativeGroupLaw S f
  /-- Commutativity of the group law. -/
  comm : L.IsCommutative
  /-- Abelian scheme properties of the structure map. -/
  bundle : AbelianSchemePropertyBundle S f
  /-- Dimension of each fibre. -/
  dim_fibre : ∀ s : Spec (.of S), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g
  /-- Marked sections of the level structure. -/
  P : Fin (2 * g) → SchemeHomOver (𝟙 (Spec (.of S))) f
  /-- The marked sections are killed by the level. -/
  P_torsion : ∀ i, L.nsmul (𝟙 _) n (P i) = L.one (𝟙 _)
  /-- Uniqueness of coordinates on geometric torsion points. -/
  P_indep : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) (c c' : Fin (2 * g) → Fin n),
    L.levelValue P sk c = L.levelValue P sk c' → c = c'
  /-- The marked sections span the geometric torsion. -/
  P_span : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k)
    (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom sk)) f),
    L.nsmul _ n Q = L.one _ → ∃ c : Fin (2 * g) → Fin n, L.levelValue P sk c = Q
  /-- Module defining the polarisation. -/
  pol : A.Modules
  /-- Invertibility of the polarising module. -/
  pol_isInvertible : Scheme.Modules.IsInvertible pol
  /-- Sections of the polarisation define a closed immersion. -/
  pol_veryAmple : Scheme.Modules.ClosedImmersionBySections pol f
  /-- Dimension of global sections on each geometric fibre. -/
  pol_finrank : ∀ (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k),
    Scheme.Modules.geomFibreH0Finrank f pol k sk = d

namespace PolarisedAbelianScheme

variable {g d n : ℕ}

/-- Isomorphism of the polarised objects with level structure. -/
def Iso {S : Type u} [CommRing S] (u u' : PolarisedAbelianScheme g d n S) : Prop :=
  ∃ (e : u.A ≅ u'.A) (he : e.hom ≫ u'.f = u.f),
    (∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).val ≫ e.hom =
        (u'.L.mul t (mapPt e.hom he x) (mapPt e.hom he y)).val) ∧
    (∀ i, (u.P i).val ≫ e.hom = (u'.P i).val) ∧
    Polarisation.LocIsoOnBase u.f ((Scheme.Modules.pullback e.hom).obj u'.pol) u.pol

/-- Compatibility with extension of the base ring. -/
def IsPullback {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S') : Prop :=
  let b := Spec.map (CommRingCat.ofHom φ)
  ∃ (p : u'.A ⟶ u.A) (sq : CategoryTheory.IsPullback p u'.f u.f b),
    (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (.of S')) (x y : SchemeHomOver t' u'.f),
      let send (z : SchemeHomOver t' u'.f) : SchemeHomOver (t' ≫ b) u.f :=
        ⟨z.val ≫ p, by rw [Category.assoc, sq.w, ← Category.assoc, z.property]⟩
      (send (u'.L.mul t' x y)).val = (u.L.mul _ (send x) (send y)).val) ∧
    (∀ i, (u'.P i).val ≫ p = b ≫ (u.P i).val) ∧
    Nonempty ((Scheme.Modules.pullback p).obj u.pol ≅ u'.pol)

/-- Naturality and classification of isomorphism classes over affine test schemes. -/
structure IsFineModuli (g d n : ℕ) {B : Type} [CommRing B]
    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of B))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme g d n S → SchemeHomOver s πM) : Prop where
  /-- Isomorphic objects give the same point. -/
  pt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (u u' : PolarisedAbelianScheme g d n S), Iso u u' → pt S s u = pt S s u'
  /-- The assigned point commutes with base change. -/
  pt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
    (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec
      (CommRingCat.of B)),
    Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
    ∀ (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
    IsPullback φ u u' → (pt S' s' u').val = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s u).val
  /-- Every point comes from a polarised object. -/
  pt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of
    B)) (x : SchemeHomOver s πM),
    ∃ u : PolarisedAbelianScheme g d n S, pt S s u = x
  /-- Objects giving the same point are isomorphic. -/
  pt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (u u' : PolarisedAbelianScheme g d n S), pt S s u = pt S s u' → Iso u u'

end PolarisedAbelianScheme

end AlgebraicGeometry

end
